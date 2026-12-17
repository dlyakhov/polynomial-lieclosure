module

public import Closure.LineDegreeBound

@[expose] public section

/-!
# Polynomial degree bound translated to the Lie algebra of derivations

A derivation of `ℚ[X]` is uniquely of the form `f * (d/dX)`.
The commutator therefore has coefficient `f*g' - g*f'`.
The finite-dimensional bound ≤ 3 is transported by the linear equivalence.

STATUS: not yet compiled by Lean 4.35.0; the formulas are proof terms,
not axioms or placeholders.
-/
namespace Closure

open Polynomial

noncomputable section

abbrev LineDerivation := Derivation ℚ (Polynomial ℚ) (Polynomial ℚ)

/-- Coefficient `D X` of the derivation `D = (D X) d/dX`. -/
def lineCoefficientEquiv : LineDerivation ≃ₗ[ℚ] Polynomial ℚ :=
  (Polynomial.mkDerivationEquiv ℚ (A := Polynomial ℚ)).symm

@[simp] theorem lineCoefficientEquiv_apply (D : LineDerivation) :
    lineCoefficientEquiv D = D Polynomial.X := by
  simp [lineCoefficientEquiv]

/-- A derivation is differentiation followed by multiplication by its coefficient. -/
theorem lineDerivation_apply (D : LineDerivation) (f : Polynomial ℚ) :
    D f = derivative f * (lineCoefficientEquiv D) := by
  have hD : D = (Polynomial.mkDerivation ℚ) (D Polynomial.X) := by
    apply Polynomial.derivation_ext
    simp
  rw [hD, Polynomial.mkDerivation_apply]
  simp [lineCoefficientEquiv, smul_eq_mul]

/-- Coefficient of the commutator of two polynomial derivations. -/
theorem lineCoefficient_lie (D E : LineDerivation) :
    lineCoefficientEquiv ⁅D, E⁆ =
      lineBracket (lineCoefficientEquiv D) (lineCoefficientEquiv E) := by
  simp only [lineCoefficientEquiv_apply, lineBracket]
  rw [Derivation.commutator_apply]
  -- Rewrite only these two composite derivative applications.  An
  -- unqualified `rw [lineDerivation_apply]` may rewrite `D X` too.
  rw [lineDerivation_apply D (E Polynomial.X)]
  rw [lineDerivation_apply E (D Polynomial.X)]
  simp only [lineCoefficientEquiv_apply]
  ring

/-- Image of a Lie subalgebra of line derivations in polynomial coefficients. -/
def lineCoefficientSpace (H : LieSubalgebra ℚ LineDerivation) :
    Submodule ℚ (Polynomial ℚ) :=
  Submodule.map lineCoefficientEquiv.toLinearMap H.toSubmodule

private theorem lineCoefficientSpace_bracketClosed
    (H : LieSubalgebra ℚ LineDerivation) :
    LineBracketClosed (lineCoefficientSpace H) := by
  intro f hf g hg
  obtain ⟨D, hD, rfl⟩ := (Submodule.mem_map.mp hf)
  obtain ⟨E, hE, rfl⟩ := (Submodule.mem_map.mp hg)
  have hLie : lineCoefficientEquiv ⁅D, E⁆ ∈ lineCoefficientSpace H := by
    change lineCoefficientEquiv.toLinearMap ⁅D, E⁆ ∈
      Submodule.map lineCoefficientEquiv.toLinearMap H.toSubmodule
    exact Submodule.mem_map_of_mem
      (f := lineCoefficientEquiv.toLinearMap) (p := H.toSubmodule)
      (H.lie_mem hD hE)
  -- Avoid `simpa` here: after unpacking `mem_map`, the goal contains
  -- `lineCoefficientEquiv` coerced as a function, while the theorem writes
  -- the application without that elaborator-inserted coercion.
  change lineBracket (lineCoefficientEquiv D) (lineCoefficientEquiv E) ∈
    lineCoefficientSpace H
  rw [← lineCoefficient_lie D E]
  exact hLie

/-- Lie's bound on the line for polynomial vector fields over ℚ.
This is the missing necessary direction of the one-dimensional criterion. -/
theorem lineDerivation_finrank_le_three
    (H : LieSubalgebra ℚ LineDerivation)
    [FiniteDimensional ℚ H] :
    Module.finrank ℚ H ≤ 3 := by
  let W := lineCoefficientSpace H
  -- The carrier types of a Lie subalgebra and its underlying submodule
  -- are definitionally equal.
  haveI hH : FiniteDimensional ℚ H.toSubmodule := by
    change FiniteDimensional ℚ H
    infer_instance
  haveI hW : FiniteDimensional ℚ W := by
    change FiniteDimensional ℚ
      ↥(Submodule.map lineCoefficientEquiv.toLinearMap H.toSubmodule)
    exact FiniteDimensional.instSubtypeMemSubmoduleMap ℚ
      lineCoefficientEquiv.toLinearMap H.toSubmodule
  have hW : Module.finrank ℚ W ≤ 3 :=
    linePolynomial_finrank_le_three W (lineCoefficientSpace_bracketClosed H)
  have heq : Module.finrank ℚ W = Module.finrank ℚ H := by
    exact (LinearEquiv.finrank_map_eq lineCoefficientEquiv H.toSubmodule)
  omega

end
end Closure
