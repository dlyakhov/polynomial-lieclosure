module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Algebraic.Integral

@[expose] public section

/-!
# A finite ground-field invariant spanning space gives a scalar annihilator

If a K-linear operator preserves a finite-dimensional k-subspace spanning
the entire K-space, the characteristic polynomial of its restriction over
k annihilates the original operator. No finite-dimensionality assumption
over K is needed.
-/

namespace Closure.FiniteInvariantSpan

noncomputable section

open Polynomial

variable {k K L : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup L] [Module K L] [Module k L] [IsScalarTower k K L]

def restrictedOperator (U : Submodule k L) (T : Module.End K L)
    (hT : ∀ u ∈ U, T u ∈ U) : Module.End k U :=
  (T.restrictScalars k).restrict hT

theorem restrictedOperator_pow_apply (U : Submodule k L) (T : Module.End K L)
    (hT : ∀ u ∈ U, T u ∈ U) (n : ℕ) (u : U) :
    (((restrictedOperator U T hT)^n) u : L) = (T^n) (u : L) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      change T (((restrictedOperator U T hT)^n) u : L) = _
      rw [ih]

theorem restrictedOperator_aeval_apply (U : Submodule k L) (T : Module.End K L)
    (hT : ∀ u ∈ U, T u ∈ U) (p : k[X]) (u : U) :
    ((aeval (restrictedOperator U T hT) p) u : L) = (aeval T p) (u : L) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq]
  | monomial n c =>
      simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
        Submodule.coe_smul, restrictedOperator_pow_apply]

/-- The characteristic polynomial of the ground-field restriction is a
monic annihilator of the original operator. -/
theorem aeval_restriction_charpoly_eq_zero
    (U : Submodule k L) [FiniteDimensional k U]
    (hspan : Submodule.span K (U : Set L) = ⊤)
    (T : Module.End K L) (hT : ∀ u ∈ U, T u ∈ U) :
    aeval T (restrictedOperator U T hT).charpoly = 0 := by
  let p := (restrictedOperator U T hT).charpoly
  have hU : (U : Set L) ⊆ LinearMap.ker (aeval T p) := by
    intro u hu
    change (aeval T p) u = 0
    rw [← restrictedOperator_aeval_apply U T hT p (⟨u,hu⟩ : U)]
    simp only [p, LinearMap.aeval_self_charpoly, LinearMap.zero_apply, Submodule.coe_zero]
  have hker : (⊤ : Submodule K L) ≤ LinearMap.ker (aeval T p) := by
    rw [← hspan]
    exact Submodule.span_le.mpr hU
  exact LinearMap.ker_eq_top.mp (top_le_iff.mp hker)

theorem isIntegral_of_invariant_span
    (U : Submodule k L) [FiniteDimensional k U]
    (hspan : Submodule.span K (U : Set L) = ⊤)
    (T : Module.End K L) (hT : ∀ u ∈ U, T u ∈ U) : IsIntegral k T :=
  ⟨(restrictedOperator U T hT).charpoly, LinearMap.charpoly_monic _,
    aeval_restriction_charpoly_eq_zero U hspan T hT⟩

theorem isAlgebraic_of_invariant_span
    (U : Submodule k L) [FiniteDimensional k U]
    (hspan : Submodule.span K (U : Set L) = ⊤)
    (T : Module.End K L) (hT : ∀ u ∈ U, T u ∈ U) : IsAlgebraic k T :=
  (isIntegral_of_invariant_span U hspan T hT).isAlgebraic

end
end Closure.FiniteInvariantSpan
