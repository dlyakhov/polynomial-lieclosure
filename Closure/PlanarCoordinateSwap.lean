module

public import Closure.PlanarTriangularRecognition
public import Mathlib.Algebra.Lie.Subalgebra

@[expose] public section

/-!
# Executable interchange of the two planar coordinates

Finite coefficient transposition computes `x ↔ y`. Conjugation by the same
polynomial algebra automorphism is a Lie equivalence of actual derivations.
All semantic properties therefore transport back to the original coordinates.
-/

namespace Closure.PlanarPolynomial

open Polynomial
open scoped Polynomial.Bivariate
open Closure.Generic

/-- An upper bound for the degree in `x` of every stored coefficient row. -/
def innerDegree : BivariateData → ℕ
  | [] => 0
  | f :: p => max f.natDegree (innerDegree p)

/-- Transpose the rectangular rational coefficient table. -/
def swapPolynomial (p : BivariateData) : BivariateData :=
  ofCoeff (innerDegree p + 1) (fun j =>
    ExecutablePolynomial.ofCoeff p.length (fun i => (coeff p i).coeff j))

/-- Push a field forward under `x ↔ y`, including interchange of its components. -/
def swapField (d : FieldData) : FieldData :=
  ⟨swapPolynomial d.q, swapPolynomial d.p⟩

noncomputable section

theorem coeff_natDegree_le_innerDegree (p : BivariateData) (i : ℕ) :
    (coeff p i).natDegree ≤ innerDegree p := by
  induction p generalizing i with
  | nil => simp [coeff, innerDegree]
  | cons f p ih =>
      cases i with
      | zero => simp [coeff, innerDegree]
      | succ i =>
          simpa only [coeff, List.getD_cons_succ, innerDegree] using
            (ih i).trans (le_max_right f.natDegree (innerDegree p))

/-- Every coefficient is transposed exactly, including zero padding. -/
theorem swapPolynomial_coeff (p : BivariateData) (i j : ℕ) :
    (coeff (swapPolynomial p) i).coeff j = (coeff p j).coeff i := by
  by_cases hi : i < innerDegree p + 1
  · by_cases hj : j < p.length
    · simp [swapPolynomial, hi, ExecutablePolynomial.coeff_ofCoeff, hj]
    · have hz := coeff_eq_zero_of_length_le p j (by omega)
      simp [swapPolynomial, hi, ExecutablePolynomial.coeff_ofCoeff, hj, hz]
  · have hz : (coeff p j).natDegree < i :=
      lt_of_le_of_lt (coeff_natDegree_le_innerDegree p j) (by omega)
    simp [swapPolynomial, hi, Polynomial.coeff_eq_zero_of_natDegree_lt hz]

/-- The standard bivariate automorphism transposes both coefficient indices. -/
theorem bivariate_swap_coeff (p : ℚ[X][Y]) (i j : ℕ) :
    ((Polynomial.Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n f =>
      induction f using Polynomial.induction_on' with
      | add f g hf hg => simp [hf, hg]
      | monomial m c =>
          simp [Polynomial.Bivariate.swap_monomial_monomial, Polynomial.coeff_monomial]
          split_ifs <;> simp_all [Polynomial.coeff_monomial]

@[simp] theorem decode_swapPolynomial (p : BivariateData) :
    decode (swapPolynomial p) = Polynomial.Bivariate.swap (decode p) := by
  ext i j
  rw [decode_coeff, swapPolynomial_coeff, bivariate_swap_coeff, decode_coeff]

/-- The polynomial substitution exchanging the two coordinate variables. -/
def swapHom : Generic.Poly ℚ →ₐ[ℚ] Generic.Poly ℚ :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then MvPolynomial.X 1 else MvPolynomial.X 0)

@[simp] theorem swapHom_X_zero : swapHom (MvPolynomial.X 0) = MvPolynomial.X 1 := by
  simp [swapHom]
@[simp] theorem swapHom_X_one : swapHom (MvPolynomial.X 1) = MvPolynomial.X 0 := by
  simp [swapHom]
@[simp] theorem swapHom_C (c : ℚ) : swapHom (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [swapHom]

theorem swapHom_comp : swapHom.comp swapHom = AlgHom.id ℚ (Generic.Poly ℚ) := by
  ext i
  fin_cases i <;> simp

@[simp] theorem swapHom_apply_apply (p : Generic.Poly ℚ) : swapHom (swapHom p) = p := by
  exact AlgHom.congr_fun swapHom_comp p

/-- Coefficient transpose and substitution agree under the faithful interpretation. -/
theorem equivMvPolynomial_swap (p : ℚ[X][Y]) :
    Polynomial.Bivariate.equivMvPolynomial ℚ (Polynomial.Bivariate.swap p) =
      swapHom (Polynomial.Bivariate.equivMvPolynomial ℚ p) := by
  have he : (Polynomial.Bivariate.equivMvPolynomial ℚ).toAlgHom.comp
        (Polynomial.Bivariate.swap (R := ℚ)).toAlgHom =
      swapHom.comp (Polynomial.Bivariate.equivMvPolynomial ℚ).toAlgHom := by
    ext <;> simp [Polynomial.Bivariate.swap_X, Polynomial.Bivariate.swap_Y]
  exact AlgHom.congr_fun he p

@[simp] theorem polynomialValue_swapPolynomial (p : BivariateData) :
    polynomialValue (swapPolynomial p) = swapHom (polynomialValue p) := by
  simp only [polynomialValue, decode_swapPolynomial, equivMvPolynomial_swap]

/-- Conjugation of an actual derivation by the coordinate exchange. -/
def swappedDerivation (D : Generic.PolyDer ℚ) : Generic.PolyDer ℚ where
  toFun f := swapHom (D (swapHom f))
  map_add' f g := by simp
  map_smul' c f := by simp
  map_one_eq_zero' := by simp
  leibniz' f g := by simp [Derivation.leibniz, smul_eq_mul]

@[simp] theorem swappedDerivation_apply (D : Generic.PolyDer ℚ) (f : Generic.Poly ℚ) :
    swappedDerivation D f = swapHom (D (swapHom f)) := rfl

@[simp] theorem swappedDerivation_apply_apply (D : Generic.PolyDer ℚ) :
    swappedDerivation (swappedDerivation D) = D := by
  apply Derivation.ext
  intro f
  simp

theorem swappedDerivation_lie (D E : Generic.PolyDer ℚ) :
    swappedDerivation ⁅D, E⁆ = ⁅swappedDerivation D, swappedDerivation E⁆ := by
  apply Derivation.ext
  intro f
  simp [Derivation.commutator_apply]

/-- Coordinate exchange is an actual Lie algebra equivalence. -/
def swapEquiv : Generic.PolyDer ℚ ≃ₗ⁅ℚ⁆ Generic.PolyDer ℚ where
  toFun := swappedDerivation
  invFun := swappedDerivation
  left_inv := swappedDerivation_apply_apply
  right_inv := swappedDerivation_apply_apply
  map_add' D E := by
    apply Derivation.ext
    intro f
    simp
  map_smul' c D := by
    apply Derivation.ext
    intro f
    simp
  map_lie' {D E} := swappedDerivation_lie D E

@[simp] theorem swapEquiv_apply (D : Generic.PolyDer ℚ) :
    swapEquiv D = swappedDerivation D := rfl

@[simp] theorem swapEquiv_apply_apply (D : Generic.PolyDer ℚ) : swapEquiv (swapEquiv D) = D :=
  swappedDerivation_apply_apply D

@[simp] theorem swapField_value (d : FieldData) : (swapField d).value = swapEquiv d.value := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i <;> simp [swapField]

@[simp] theorem swapField_swapField_value (d : FieldData) :
    (swapField (swapField d)).value = d.value := by simp

/-- Restrict the coordinate exchange to any generated or ambient Lie subalgebra. -/
def swappedAlgebraEquiv (A : LieSubalgebra ℚ (Generic.PolyDer ℚ)) :
    A ≃ₗ⁅ℚ⁆ A.map swapEquiv.toLieHom :=
  LieSubalgebra.equivMapOfInjective swapEquiv.toLieHom A swapEquiv.injective

theorem swappedAlgebra_finiteDimensional_iff (A : LieSubalgebra ℚ (Generic.PolyDer ℚ)) :
    FiniteDimensional ℚ (A.map swapEquiv.toLieHom) ↔ FiniteDimensional ℚ A := by
  constructor
  · intro h
    let := h
    exact (swappedAlgebraEquiv A).toLinearEquiv.symm.finiteDimensional
  · intro h
    let := h
    exact (swappedAlgebraEquiv A).toLinearEquiv.finiteDimensional

theorem swappedAlgebra_finrank (A : LieSubalgebra ℚ (Generic.PolyDer ℚ)) :
    Module.finrank ℚ (A.map swapEquiv.toLieHom) = Module.finrank ℚ A :=
  (swappedAlgebraEquiv A).toLinearEquiv.symm.finrank_eq

/-- The raw swapped list is exactly the image of the original semantic input. -/
theorem inputSet_swapField (ds : List FieldData) :
    {x | x ∈ (ds.map swapField).map FieldData.value} =
      swapEquiv '' {x | x ∈ ds.map FieldData.value} := by
  ext X
  simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image]
  constructor
  · rintro ⟨d, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨e.value, ⟨e, he, rfl⟩, (swapField_value e).symm⟩
  · rintro ⟨U, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨swapField d, ⟨d, hd, rfl⟩, swapField_value d⟩

/-- The whole generated algebra is transported, not only the supplied generators. -/
theorem lieSpan_swapField (ds : List FieldData) :
    LieSubalgebra.lieSpan ℚ (Generic.PolyDer ℚ)
        {x | x ∈ (ds.map swapField).map FieldData.value} =
      (LieSubalgebra.lieSpan ℚ (Generic.PolyDer ℚ)
        {x | x ∈ ds.map FieldData.value}).map swapEquiv.toLieHom := by
  rw [LieSubalgebra.map_lieSpan, inputSet_swapField]
  rfl

/-- Linear spans transport under the same faithful linear equivalence. -/
theorem listSpan_swapField (ds : List FieldData) :
    GreedyBasis.listSpan (k := ℚ) FieldData.value (ds.map swapField) =
      (GreedyBasis.listSpan (k := ℚ) FieldData.value ds).map swapEquiv.toLinearMap := by
  rw [GreedyBasis.listSpan_eq_span_map, GreedyBasis.listSpan_eq_span_map,
    Submodule.map_span, inputSet_swapField]
  rfl

/-- Coordinate exchange preserves linear independence of every stored family. -/
theorem linearIndependent_swapField_iff (ds : List FieldData) :
    LinearIndependent ℚ (fun i : Fin ds.length => (swapField ds[i.val]).value) ↔
      LinearIndependent ℚ (fun i : Fin ds.length => (ds[i.val]).value) := by
  simp only [swapField_value]
  simpa only [Function.comp_def, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom] using
    swapEquiv.toLinearMap.linearIndependent_iff
      (v := fun i : Fin ds.length => (ds[i.val]).value)
      (LinearMap.ker_eq_bot.mpr swapEquiv.injective)

/-- In particular, the whole input algebra has the same finite/infinite alternative. -/
theorem generated_swap_finiteDimensional_iff (ds : List FieldData) :
    FiniteDimensional ℚ (LieSubalgebra.lieSpan ℚ (Generic.PolyDer ℚ)
        {x | x ∈ (ds.map swapField).map FieldData.value}) ↔
      FiniteDimensional ℚ (LieSubalgebra.lieSpan ℚ (Generic.PolyDer ℚ)
        {x | x ∈ ds.map FieldData.value}) := by
  rw [lieSpan_swapField]
  exact swappedAlgebra_finiteDimensional_iff _

/-- The dimension is also preserved; finite-dimensionality is certified separately. -/
theorem generated_swap_finrank (ds : List FieldData) :
    Module.finrank ℚ (LieSubalgebra.lieSpan ℚ (Generic.PolyDer ℚ)
        {x | x ∈ (ds.map swapField).map FieldData.value}) =
      Module.finrank ℚ (LieSubalgebra.lieSpan ℚ (Generic.PolyDer ℚ)
        {x | x ∈ ds.map FieldData.value}) := by
  rw [lieSpan_swapField]
  exact swappedAlgebra_finrank _

/-- Membership in an exchanged algebra is tested by exchanging the field back. -/
theorem swappedAlgebra_mem (A : LieSubalgebra ℚ (Generic.PolyDer ℚ))
    (D : Generic.PolyDer ℚ) : D ∈ A.map swapEquiv.toLieHom ↔ swapEquiv D ∈ A := by
  constructor
  · rintro ⟨E, hE, hED⟩
    have he : swapEquiv E = D := hED
    rw [← he, swapEquiv_apply_apply]
    exact hE
  · intro hD
    exact ⟨swapEquiv D, hD, swapEquiv_apply_apply D⟩

/-- Inverse transport for membership in the entire generated input algebra. -/
theorem swap_membership (ds : List FieldData) (D : Generic.PolyDer ℚ) :
    D ∈ LieSubalgebra.lieSpan ℚ (Generic.PolyDer ℚ)
        {x | x ∈ (ds.map swapField).map FieldData.value} ↔
      swapEquiv D ∈ LieSubalgebra.lieSpan ℚ (Generic.PolyDer ℚ)
        {x | x ∈ ds.map FieldData.value} := by
  rw [lieSpan_swapField]
  exact swappedAlgebra_mem _ _

/-- Transport an exact full spanning list back to the original coordinates. -/
theorem swap_listSpan_eq_generated (ds bs : List FieldData)
    (h : GreedyBasis.listSpan (k := ℚ) FieldData.value bs =
      (LieSubalgebra.lieSpan ℚ (Generic.PolyDer ℚ)
        {x | x ∈ (ds.map swapField).map FieldData.value}).toSubmodule) :
    GreedyBasis.listSpan (k := ℚ) FieldData.value (bs.map swapField) =
      (LieSubalgebra.lieSpan ℚ (Generic.PolyDer ℚ)
        {x | x ∈ ds.map FieldData.value}).toSubmodule := by
  rw [listSpan_swapField, h]
  ext D
  constructor
  · rintro ⟨E, hE, hED⟩
    have he : swapEquiv E = D := hED
    rw [← he]
    exact (swap_membership ds E).mp hE
  · intro hD
    refine ⟨swapEquiv D, ?_, swapEquiv_apply_apply D⟩
    apply (swap_membership ds (swapEquiv D)).mpr
    change D ∈ LieSubalgebra.lieSpan ℚ (Generic.PolyDer ℚ)
      {x | x ∈ ds.map FieldData.value} at hD
    simpa only [swapEquiv_apply_apply] using hD

/-- Preserve independence with the list-family indexing used by the closure solver. -/
theorem linearIndependent_map_swapField_iff (ds : List FieldData) :
    LinearIndependent ℚ (GreedyBasis.family FieldData.value (ds.map swapField)) ↔
      LinearIndependent ℚ (GreedyBasis.family FieldData.value ds) := by
  let e : Fin (ds.map swapField).length ≃ Fin ds.length := finCongr (List.length_map ..)
  have he : (fun i : Fin ds.length => (swapField ds[i.val]).value) ∘ e =
      GreedyBasis.family FieldData.value (ds.map swapField) := by
    funext i
    simp [GreedyBasis.family, e]
  have hi := linearIndependent_equiv' (R := ℚ) e he
  exact hi.trans (linearIndependent_swapField_iff ds)

/-- Coordinate exchange commutes with every actual adjoint iterate. -/
theorem swap_iterate_lie (D E : Generic.PolyDer ℚ) (n : ℕ) :
    swapEquiv ((fun F : Generic.PolyDer ℚ => ⁅D, F⁆)^[n] E) =
      (fun F : Generic.PolyDer ℚ => ⁅swapEquiv D, F⁆)^[n] (swapEquiv E) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', LieEquiv.map_lie, ih, Function.iterate_succ_apply']

/-- An independent infinite orbit remains independent in the original coordinates. -/
theorem linearIndependent_swap_orbit_iff (D E : Generic.PolyDer ℚ) :
    LinearIndependent ℚ
        (fun n : ℕ => (fun F : Generic.PolyDer ℚ => ⁅swapEquiv D, F⁆)^[n] (swapEquiv E)) ↔
      LinearIndependent ℚ (fun n : ℕ => (fun F : Generic.PolyDer ℚ => ⁅D, F⁆)^[n] E) := by
  have hi := swapEquiv.toLinearMap.linearIndependent_iff
    (v := fun n : ℕ => (fun F : Generic.PolyDer ℚ => ⁅D, F⁆)^[n] E)
    (LinearMap.ker_eq_bot.mpr swapEquiv.injective)
  simpa only [Function.comp_def, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom,
    swap_iterate_lie] using hi

end
end Closure.PlanarPolynomial
