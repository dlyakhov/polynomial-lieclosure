module

public import Closure.PlanarTransversalOrbit
public import Closure.TangentDeterminantQuotient
public import Closure.RationalDifferentialOperator
public import Closure.PlanarTransversalUniqueness
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Tactic

@[expose] public section
/-! # Faithful restriction at a rational transverse line

A polynomial field parallel to and commuting with a fixed field is uniquely
recovered from its normal component on a transverse line. The proof expands
both variables in `(RatFunc ℚ)[X]`, proves formal uniqueness coefficient by
coefficient, and transports linear independence of complete adjoint orbits.
-/

namespace Closure.PlanarTransversalInjectivity
noncomputable section
local instance sliceRatFuncAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ
abbrev P2 := MvPolynomial (Fin 2) ℚ
abbrev RF := RatFunc ℚ
open Polynomial
open MvPolynomial (pderiv)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def expansion (i : Fin 2) (c : ℚ) : P2 →ₐ[ℚ] Polynomial RF :=
  MvPolynomial.aeval (fun j : Fin 2 => if j = i then
    X + C (algebraMap ℚ RF c) else C RatFunc.X)

@[simp] theorem expansion_X (i j : Fin 2) (c : ℚ) :
    expansion i c (MvPolynomial.X j) =
      if j = i then X + C (algebraMap ℚ RF c) else C RatFunc.X := by
  simp [expansion]

@[simp] theorem expansion_C (i : Fin 2) (c r : ℚ) :
    expansion i c (MvPolynomial.C r) = C (algebraMap ℚ RF r) := by
  simp [expansion]

def polyEmbedding : ℚ[X] →ₐ[ℚ] RF := IsScalarTower.toAlgHom ℚ ℚ[X] RF

theorem expansion_one_zero_injective : Function.Injective (expansion 1 0) := by
  have he : expansion 1 0 =
      (Polynomial.mapAlgHom polyEmbedding).comp
        (Polynomial.Bivariate.equivMvPolynomial ℚ).symm.toAlgHom := by
    ext j
    fin_cases j <;> simp [expansion, polyEmbedding]
  rw [he]
  exact (Polynomial.map_injective _ (RatFunc.algebraMap_injective ℚ)).comp
    (Polynomial.Bivariate.equivMvPolynomial ℚ).symm.injective

theorem expansion_zero_zero_injective : Function.Injective (expansion 0 0) := by
  have he : expansion 0 0 = (expansion 1 0).comp
      (MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).toAlgHom := by
    ext j
    fin_cases j <;> simp [expansion]
  rw [he]
  exact expansion_one_zero_injective.comp
    (MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).injective

theorem expansion_eq_comp (i : Fin 2) (c : ℚ) (p : P2) :
    expansion i c p = (expansion i 0 p).comp (X + C (algebraMap ℚ RF c)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg, Polynomial.add_comp]
  | mul_X f j hf =>
    simp only [map_mul, hf, Polynomial.mul_comp, expansion_X]
    by_cases h : j = i <;> simp [h]

theorem expansion_eq_zero_iff (i : Fin 2) (c : ℚ) (p : P2) :
    expansion i c p = 0 ↔ p = 0 := by
  rw [expansion_eq_comp, Polynomial.comp_X_add_C_eq_zero_iff]
  fin_cases i
  · exact (map_eq_zero_iff (expansion 0 0) expansion_zero_zero_injective)
  · exact (map_eq_zero_iff (expansion 1 0) expansion_one_zero_injective)

theorem expansion_normal_derivative (i : Fin 2) (c : ℚ) (p : P2) :
    expansion i c (pderiv i p) = (expansion i c p).derivative := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f j hf =>
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, Polynomial.derivative_mul, hf]
    fin_cases i <;> fin_cases j <;> simp [expansion]

abbrev other := PlanarTransversalOrbit.other

@[simp] theorem rf_derivative_ratCast (a : ℚ) :
    RationalDifferential.derivative ℚ (a : RF) = 0 := by
  simpa using (Derivation.map_algebraMap (RationalDifferential.derivative ℚ) a)

theorem expansion_tangent_coeff (i : Fin 2) (c : ℚ) (p : P2) (n : ℕ) :
    (expansion i c (pderiv (other i) p)).coeff n =
      RationalDifferential.derivative ℚ ((expansion i c p).coeff n) := by
  induction p using MvPolynomial.induction_on generalizing n with
  | C a =>
    by_cases h : n = 0 <;> simp [h, Polynomial.coeff_C, rf_derivative_ratCast]
  | add f g hf hg => simp [hf, hg]
  | mul_X f j hf =>
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, Polynomial.coeff_add]
    fin_cases i <;> fin_cases j <;> dsimp [other, PlanarTransversalOrbit.other] at hf <;> cases n <;>
      simp [other, PlanarTransversalOrbit.other, mul_add, hf, Derivation.leibniz, smul_eq_mul,
        Polynomial.coeff_C] <;> ring

theorem expansion_coeff_zero (i : Fin 2) (c : ℚ) (p : P2) :
    (expansion i c p).coeff 0 = PlanarTransversalOrbit.slice i c p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [PlanarTransversalOrbit.slice]
  | add f g hf hg => simp [hf, hg]
  | mul_X f j hf =>
    rw [map_mul, Polynomial.mul_coeff_zero, hf, map_mul]
    by_cases h : j = i <;> simp [h, PlanarTransversalOrbit.slice]

theorem exists_slice_ne_zero (i : Fin 2) (p : P2) (hp : p ≠ 0) :
    ∃ c : ℚ, PlanarTransversalOrbit.slice i c p ≠ 0 := by
  by_contra hn
  push Not at hn
  apply hp
  apply (expansion_eq_zero_iff i 0 p).mp
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hr : Set.Infinite (Set.range (fun c : ℚ => (c : RF))) :=
    Set.infinite_range_of_injective Rat.cast_injective
  apply hr.mono
  rintro a ⟨c, rfl⟩
  change (expansion i 0 p).eval (c : RF) = 0
  have h := hn c
  rw [← expansion_coeff_zero, expansion_eq_comp, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_comp] at h
  simpa using h

/-- Algebraic uniqueness for a two-variable first-order equation at a
noncharacteristic rational line. -/
theorem polynomial_zero_of_transverse_pde (i : Fin 2) (c : ℚ)
    (P Q C F : P2) (hP : PlanarTransversalOrbit.slice i c P ≠ 0)
    (hF : PlanarTransversalOrbit.slice i c F = 0)
    (he : P * pderiv i F = Q * pderiv (other i) F + C * F) : F = 0 := by
  apply (expansion_eq_zero_iff i c F).mp
  apply PlanarTransversalUniqueness.polynomial_zero_of_transverse_equation
    (expansion i c P) (expansion i c Q) (expansion i c C)
    (expansion i c F) (expansion i c (pderiv (other i) F))
  · simpa only [expansion_coeff_zero] using hP
  · exact (expansion_coeff_zero i c F).trans hF
  · intro n hn
    rw [expansion_tangent_coeff, hn, map_zero]
  · have h := congrArg (expansion i c) he
    simpa only [map_mul, map_add, expansion_normal_derivative] using h

open PlanarTransversalOrbit (D2 Parallel projection action_axes parallel_axes orbit_properties)
open MvPolynomial (X)

/-- A commuting field parallel to Z is determined by its normal component
on any rational line transverse to Z. -/
theorem projection_eq_zero (i : Fin 2) (c : ℚ) (Z W : D2)
    (hs : PlanarTransversalOrbit.slice i c (Z (MvPolynomial.X i)) ≠ 0)
    (hp : Parallel Z W) (hc : ⁅Z,W⁆ = 0) (hproj : projection i c W = 0) : W = 0 := by
  have hpar := parallel_axes i hp
  have hcom := congrArg (fun D : D2 => D (MvPolynomial.X i)) hc
  simp only [Derivation.commutator_apply, Derivation.zero_apply] at hcom
  rw [action_axes i Z (W (MvPolynomial.X i)), action_axes i W (Z (MvPolynomial.X i))] at hcom
  have he : Z (MvPolynomial.X i)^2 * pderiv i (W (MvPolynomial.X i)) =
      -(Z (MvPolynomial.X i) * Z (MvPolynomial.X (other i))) *
        pderiv (other i) (W (MvPolynomial.X i)) +
      Z (Z (MvPolynomial.X i)) * W (MvPolynomial.X i) := by
    rw [action_axes i Z (Z (MvPolynomial.X i))]
    linear_combination Z (MvPolynomial.X i) * hcom +
      pderiv (other i) (Z (MvPolynomial.X i)) * hpar
  have hF : W (MvPolynomial.X i) = 0 := by
    apply polynomial_zero_of_transverse_pde i c _ _ _ _ ?_ hproj he
    simpa only [map_pow] using pow_ne_zero 2 hs
  have hP : Z (MvPolynomial.X i) ≠ 0 := by
    intro h
    exact hs (by simp [h])
  have hG : W (MvPolynomial.X (other i)) = 0 := by
    rw [hF, mul_zero] at hpar
    exact (mul_eq_zero.mp hpar).resolve_left hP
  apply Derivation.ext
  intro f
  rw [action_axes i W f, hF, hG]
  simp

/-- Linear subspace on which transverse restriction is faithful. -/
def parallelCentralizer (Z : D2) : Submodule ℚ D2 :=
  (Closure.Tangent.determinantMap Z).ker ⊓ (LieAlgebra.ad ℚ D2 Z).ker

@[simp] theorem mem_parallelCentralizer (Z W : D2) :
    W ∈ parallelCentralizer Z ↔ Parallel Z W ∧ ⁅Z,W⁆ = 0 := Iff.rfl

theorem linearIndependent_projection_iff {ι : Type*}
    (i : Fin 2) (c : ℚ) (Z : D2)
    (hs : PlanarTransversalOrbit.slice i c (Z (MvPolynomial.X i)) ≠ 0)
    (v : ι → D2) (hp : ∀ j, Parallel Z (v j)) (hc : ∀ j, ⁅Z,v j⁆ = 0) :
    LinearIndependent ℚ (fun j => projection i c (v j)) ↔ LinearIndependent ℚ v := by
  apply (projection i c).linearIndependent_iff_of_disjoint
  rw [Submodule.disjoint_def]
  intro W hW hzero
  have hle : Submodule.span ℚ (Set.range v) ≤ parallelCentralizer Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨hp j,hc j⟩
  obtain ⟨hpar,hcomm⟩ := (mem_parallelCentralizer Z W).mp (hle hW)
  exact projection_eq_zero i c Z W hs hpar hcomm hzero

theorem linearIndependent_projection_orbit_iff
    (i : Fin 2) (c : ℚ) (D Z : D2)
    (hs : PlanarTransversalOrbit.slice i c (Z (MvPolynomial.X i)) ≠ 0)
    (hp : Parallel Z ⁅D,Z⁆) (hc : ⁅Z,⁅D,Z⁆⁆ = 0) :
    LinearIndependent ℚ (fun n : ℕ => projection i c ((fun W : D2 => ⁅D,W⁆)^[n] Z)) ↔
      LinearIndependent ℚ (fun n : ℕ => (fun W : D2 => ⁅D,W⁆)^[n] Z) := by
  have hz : Z (MvPolynomial.X i) ≠ 0 := by intro h; exact hs (by simp [h])
  exact linearIndependent_projection_iff i c Z hs _
    (fun n => (orbit_properties i D Z hz hp hc n).1)
    (fun n => (orbit_properties i D Z hz hp hc n).2)

/-- The restriction is injective on the entire parallel centralizer, not
only on one selected orbit. -/
theorem projection_restricted_injective (i : Fin 2) (c : ℚ) (Z : D2)
    (hs : PlanarTransversalOrbit.slice i c (Z (MvPolynomial.X i)) ≠ 0) :
    Function.Injective ((projection i c).comp (parallelCentralizer Z).subtype) := by
  intro U V he
  apply Subtype.ext
  have hmem : (U : D2) - (V : D2) ∈ parallelCentralizer Z :=
    (parallelCentralizer Z).sub_mem U.property V.property
  have hz : projection i c ((U : D2) - (V : D2)) = 0 := by
    change projection i c (U : D2) = projection i c (V : D2) at he
    rw [map_sub, he, sub_self]
  exact sub_eq_zero.mp
    (projection_eq_zero i c Z _ hs hmem.1 hmem.2 hz)

/-- Exact equivalence between the actual planar orbit and its rational
one-variable differential-operator orbit. -/
theorem linearIndependent_powers_iff (i : Fin 2) (c : ℚ) (D Z : D2)
    (hs : PlanarTransversalOrbit.slice i c (Z (MvPolynomial.X i)) ≠ 0)
    (hp : Parallel Z ⁅D,Z⁆) (hc : ⁅Z,⁅D,Z⁆⁆ = 0) :
    LinearIndependent ℚ (fun n : ℕ =>
      (RationalDifferential.differentialOperator ℚ
        (PlanarTransversalOrbit.lam i c D Z) (PlanarTransversalOrbit.alpha i c D Z)^n)
          (projection i c Z)) ↔
      LinearIndependent ℚ (fun n : ℕ => (fun W : D2 => ⁅D,W⁆)^[n] Z) := by
  simpa only [PlanarTransversalOrbit.projection_powers i c D Z hs hp hc] using
    linearIndependent_projection_orbit_iff i c D Z hs hp hc

end
end Closure.PlanarTransversalInjectivity
