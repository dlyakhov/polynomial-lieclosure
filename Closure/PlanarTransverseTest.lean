module

public import Closure.PlanarTriangularRecognition
public import Closure.ExecutableLieClosure
public import Closure.TriangularFieldIndependence
public import Closure.LineDegreeBound

@[expose] public section

/-!
# An automatic transverse quotient obstruction

If every horizontal input coefficient depends only on `x`, restriction to
the polynomial line is a Lie algebra homomorphism on the generated algebra.
Four independent projected fields therefore contradict the dimension-three
bound for finite-dimensional Lie algebras on the line. The vertical
coefficients may be arbitrary bivariate polynomials.

The program returns actual bracket fields from two adjoint stages. Failure
to detect this obstruction is not a finite-dimensionality assertion.
-/

namespace Closure.PlanarTransverseTest

open Polynomial Closure.Generic
open Closure.PlanarPolynomial (FieldData)
open Closure.PlanarPolynomial

/-- The constant-in-y row of the horizontal polynomial. -/
def horizontalCoefficient (d : FieldData) : ℚ[X] := coeff d.p 0

/-- Store the projected coefficient using the previously certified faithful
vertical-field representation of univariate polynomials. -/
def coefficientField (d : FieldData) : TriangularPolynomialSolver.FieldData :=
  TriangularPolynomialSolver.verticalData (horizontalCoefficient d)

/-- Exact independence of the horizontal polynomial coefficients. -/
def horizontalIndependent (ds : List FieldData) : Bool :=
  TriangularFieldIndependence.independent (ds.map coefficientField)

/-- Every horizontal component is independent of the second coordinate. -/
def horizontalTest (ds : List FieldData) : Bool :=
  ds.all (fun d => zeroAbove 1 d.p)

/-- Two adjoint stages, keeping actual input fields and actual brackets.
Compression uses only their horizontal coefficients. -/
def witnesses (ds : List FieldData) : List FieldData :=
  ExecutableLieClosure.stage horizontalIndependent FieldData.bracket ds 2

/-- Return a finite transverse obstruction, or report that none was detected. -/
def detect (ds : List FieldData) : Option (List FieldData) :=
  if horizontalTest ds then
    let bs := witnesses ds
    if 3 < bs.length then some bs else none
  else none

theorem detect_eq_some_iff (ds bs : List FieldData) :
    detect ds = some bs ↔
      horizontalTest ds = true ∧ 3 < (witnesses ds).length ∧ witnesses ds = bs := by
  unfold detect
  split_ifs <;> simp_all

noncomputable section

/-- The linear projection to the first polynomial coordinate. -/
def project : PolyDer ℚ →ₗ[ℚ] ℚ[X] where
  toFun D := TriangularPolynomial.restrictX (D (MvPolynomial.X 0))
  map_add' D E := by simp
  map_smul' c D := by simp

@[simp] theorem restrictX_polynomialValue (p : BivariateData) :
    TriangularPolynomial.restrictX (polynomialValue p) = coeff p 0 := by
  cases p with
  | nil => simp [polynomialValue, decode, PlanarPolynomial.coeff]
  | cons f p =>
      simp only [polynomialValue, decode_cons, map_add, map_mul,
        PlanarPolynomial.equivMvPolynomial_C, Polynomial.Bivariate.equivMvPolynomial_X,
        TriangularPolynomial.restrictX_embedX]
      simp [TriangularPolynomial.restrictX, PlanarPolynomial.coeff]

@[simp] theorem project_value (d : FieldData) :
    project d.value = horizontalCoefficient d := by
  simp [project, horizontalCoefficient]

/-- A projectable field has horizontal coefficient in the first coordinate alone. -/
def Projectable (D : PolyDer ℚ) : Prop :=
  D (MvPolynomial.X 0) = TriangularPolynomial.embedX (project D)

theorem projectable_value (d : FieldData) (h : zeroAbove 1 d.p = true) :
    Projectable d.value := by
  unfold Projectable
  rw [FieldData.value_x, project_value]
  simp [polynomialValue, decode_eq_constant d.p h, horizontalCoefficient]

theorem projectable_apply_embedX (D : PolyDer ℚ) (hD : Projectable D) (f : ℚ[X]) :
    D (TriangularPolynomial.embedX f) =
      TriangularPolynomial.embedX (project D * f.derivative) := by
  simp only [TriangularPolynomial.embedX, Derivation.map_aeval, smul_eq_mul]
  rw [hD]
  simp only [TriangularPolynomial.embedX, map_mul]
  ring

theorem bracket_x (D E : PolyDer ℚ) (hD : Projectable D) (hE : Projectable E) :
    ⁅D, E⁆ (MvPolynomial.X 0) =
      TriangularPolynomial.embedX (Closure.lineBracket (project D) (project E)) := by
  rw [Derivation.commutator_apply, hD, hE,
    projectable_apply_embedX D hD, projectable_apply_embedX E hE]
  simp [Closure.lineBracket]

theorem project_bracket (D E : PolyDer ℚ) (hD : Projectable D) (hE : Projectable E) :
    project ⁅D, E⁆ = Closure.lineBracket (project D) (project E) := by
  change TriangularPolynomial.restrictX (⁅D, E⁆ (MvPolynomial.X 0)) = _
  rw [bracket_x D E hD hE, TriangularPolynomial.restrictX_embedX]

/-- All projectable fields form a genuine Lie subalgebra. -/
def projectableAlgebra : LieSubalgebra ℚ (PolyDer ℚ) where
  carrier := {D | Projectable D}
  zero_mem' := by simp [Projectable]
  add_mem' := by
    intro D E hD hE
    change Projectable (D + E)
    simp only [Projectable, Derivation.add_apply, map_add]
    rw [hD, hE]
  smul_mem' := by
    intro c D hD
    change Projectable (c • D)
    simp only [Projectable, Derivation.smul_apply, map_smul]
    rw [hD]
  lie_mem' := by
    intro D E hD hE
    change Projectable ⁅D, E⁆
    unfold Projectable
    rw [bracket_x D E hD hE, project_bracket D E hD hE]

theorem generated_le_projectable (ds : List FieldData) (h : horizontalTest ds = true) :
    ExecutableLieClosure.generated (k := ℚ) FieldData.value ds ≤ projectableAlgebra := by
  apply LieSubalgebra.lieSpan_le.mpr
  intro D hD
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hD
  exact projectable_value d ((List.all_eq_true.mp h) d hd)

/-- The projected image of any projectable Lie algebra is bracket closed. -/
theorem project_image_bracketClosed (A : LieSubalgebra ℚ (PolyDer ℚ))
    (hA : A ≤ projectableAlgebra) :
    Closure.LineBracketClosed (A.toSubmodule.map project) := by
  intro f hf g hg
  obtain ⟨D, hD, rfl⟩ := Submodule.mem_map.mp hf
  obtain ⟨E, hE, rfl⟩ := Submodule.mem_map.mp hg
  rw [← project_bracket D E (hA hD) (hA hE)]
  exact Submodule.mem_map_of_mem (A.lie_mem hD hE)

/-- Finite-dimensional input has a transverse image of dimension at most three. -/
theorem project_image_finrank_le_three (A : LieSubalgebra ℚ (PolyDer ℚ))
    (hA : A ≤ projectableAlgebra) [FiniteDimensional ℚ A] :
    Module.finrank ℚ (A.toSubmodule.map project) ≤ 3 := by
  let : FiniteDimensional ℚ (A.toSubmodule.map project) := Module.Finite.map _ _
  exact Closure.linePolynomial_finrank_le_three _ (project_image_bracketClosed A hA)

theorem horizontalIndependent_iff (ds : List FieldData) :
    horizontalIndependent ds = true ↔
      LinearIndependent ℚ (GreedyBasis.family horizontalCoefficient ds) := by
  rw [horizontalIndependent, TriangularFieldIndependence.independent_eq_true_iff]
  have hv := TriangularPolynomial.vertical.linearIndependent_iff
    (v := GreedyBasis.family horizontalCoefficient ds)
    (LinearMap.ker_eq_bot.mpr TriangularPolynomial.vertical_injective)
  let e : Fin (ds.map coefficientField).length ≃ Fin ds.length :=
    finCongr (List.length_map (f := coefficientField))
  refine (linearIndependent_equiv' e
    (f := TriangularPolynomial.vertical ∘ GreedyBasis.family horizontalCoefficient ds) ?_).trans hv
  funext i
  simp [e, Function.comp_def, coefficientField, GreedyBasis.family]

/-- The finite witness list has independent projected polynomial coefficients. -/
theorem witnesses_independent (ds : List FieldData) :
    LinearIndependent ℚ (GreedyBasis.family horizontalCoefficient (witnesses ds)) := by
  unfold witnesses
  rw [ExecutableLieClosure.stage]
  exact GreedyBasis.select_linearIndependent horizontalCoefficient horizontalIndependent
    horizontalIndependent_iff _

/-- Every selected field is still an actual element of the input algebra.
No preservation of the vertical kernel is needed for this negative certificate. -/
theorem stage_mem_generated (ds : List FieldData) (n : ℕ) (d : FieldData)
    (hd : d ∈ ExecutableLieClosure.stage horizontalIndependent FieldData.bracket ds n) :
    d.value ∈ ExecutableLieClosure.generated (k := ℚ) FieldData.value ds := by
  induction n generalizing d with
  | zero =>
      have hm := GreedyBasis.select_mem horizontalIndependent ds d hd
      exact LieSubalgebra.subset_lieSpan (List.mem_map.mpr ⟨d, hm, rfl⟩)
  | succ n ih =>
      have hm := GreedyBasis.select_mem horizontalIndependent _ d hd
      rcases List.mem_append.mp hm with hm | hm
      · exact ih d hm
      · obtain ⟨x, hx, hd⟩ := List.mem_flatMap.mp hm
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd
        rw [FieldData.bracket_value]
        exact (ExecutableLieClosure.generated (k := ℚ) FieldData.value ds).lie_mem
          (LieSubalgebra.subset_lieSpan (List.mem_map.mpr ⟨x, hx, rfl⟩)) (ih y hy)

theorem witnesses_mem_generated (ds : List FieldData) (d : FieldData)
    (hd : d ∈ witnesses ds) :
    d.value ∈ ExecutableLieClosure.generated (k := ℚ) FieldData.value ds :=
  stage_mem_generated ds 2 d hd

/-- A detected witness has more than three independent transverse classes,
and every displayed field belongs to the original algebra. -/
theorem detect_witness (ds bs : List FieldData) (h : detect ds = some bs) :
    3 < bs.length ∧
      LinearIndependent ℚ (GreedyBasis.family horizontalCoefficient bs) ∧
      (∀ d ∈ bs, d.value ∈ ExecutableLieClosure.generated (k := ℚ) FieldData.value ds) := by
  obtain ⟨_, hn, rfl⟩ := (detect_eq_some_iff ds bs).mp h
  exact ⟨hn, witnesses_independent ds, witnesses_mem_generated ds⟩

/-- Successful detection proves infinite dimensionality of the entire raw input algebra. -/
theorem detect_sound (ds bs : List FieldData) (h : detect ds = some bs) :
    ¬ FiniteDimensional ℚ (ExecutableLieClosure.generated (k := ℚ) FieldData.value ds) := by
  intro hfin
  let A := ExecutableLieClosure.generated (k := ℚ) FieldData.value ds
  let : FiniteDimensional ℚ A := hfin
  let W := A.toSubmodule.map project
  let : FiniteDimensional ℚ W := Module.Finite.map _ _
  have hA := generated_le_projectable ds ((detect_eq_some_iff ds bs).mp h).1
  have hbound : Module.finrank ℚ W ≤ 3 := project_image_finrank_le_three A hA
  obtain ⟨hlen, hli, hmem⟩ := detect_witness ds bs h
  have hm (i : Fin bs.length) : horizontalCoefficient (bs[i.val]) ∈ W := by
    rw [← project_value]
    exact Submodule.mem_map_of_mem (hmem _ (List.getElem_mem _))
  let v : Fin bs.length → W := fun i => ⟨horizontalCoefficient (bs[i.val]), hm i⟩
  have hi : LinearIndependent ℚ v := by
    apply LinearIndependent.of_comp W.subtype
    exact hli
  have hn := hi.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hn
  omega

end
end Closure.PlanarTransverseTest
