module

public import Closure.PolynomialTangentLine
public import Closure.AbelianScalarAction
public import Closure.CyclicOrbitRelations

@[expose] public section

/-!
# Actual polynomial witnesses from infinite scalar orbits

The scalar coordinate space is the image of an actual polynomial ideal.
Its inverse coordinate map therefore lifts every scalar vector to an
actual polynomial vector field. It intertwines operator powers and
polynomial adjoint iterates, preserving linear independence.
-/

namespace Closure.PolynomialScalar

noncomputable section

open Closure.Generic Closure.Tangent Closure.IdealWords Closure.AbelianScalar
open Closure.CyclicOperators

variable {k : Type*} [Field k]
variable {A : LieSubalgebra k (PolyDer k)} {J : LieIdeal k A}

/-- Inverse scalar coordinates followed by the actual inclusions
`J ⊆ A ⊆ PolyDer k`. -/
def coordinatesPolynomialLift (C : Coordinates (ambientHom A) J) :
    C.space →ₗ[k] PolyDer k :=
  A.toSubmodule.subtype.comp
    (J.toSubmodule.subtype.comp
      (C.coefficientEquiv (ambientHom_injective A)).symm.toLinearMap)

theorem coordinatesPolynomialLift_injective (C : Coordinates (ambientHom A) J) :
    Function.Injective (coordinatesPolynomialLift C) :=
  Subtype.val_injective.comp
    (Subtype.val_injective.comp (C.coefficientEquiv (ambientHom_injective A)).symm.injective)

theorem coordinatesPolynomialLift_mem (C : Coordinates (ambientHom A) J)
    (g : C.space) : coordinatesPolynomialLift C g ∈ A :=
  ((C.coefficientEquiv (ambientHom_injective A)).symm g).val.property

/-- Applying a scalar coordinate operator lifts to the bracket of actual
polynomial fields, not merely a bracket in a rational extension. -/
theorem coordinatesPolynomialLift_spaceAction
    (C : Coordinates (ambientHom A) J) (Q : A) (g : C.space) :
    coordinatesPolynomialLift C (C.spaceAction Q g) =
      ⁅(Q : PolyDer k), coordinatesPolynomialLift C g⁆ := by
  have h := C.coefficientEquiv_intertwines (ambientHom_injective A) Q
    ((C.coefficientEquiv (ambientHom_injective A)).symm g)
  rw [LinearEquiv.apply_symm_apply] at h
  have hinverse :
      (C.coefficientEquiv (ambientHom_injective A)).symm (C.spaceAction Q g) =
        idealAdjoint J Q ((C.coefficientEquiv (ambientHom_injective A)).symm g) := by
    apply (C.coefficientEquiv (ambientHom_injective A)).injective
    rw [LinearEquiv.apply_symm_apply, h]
  change (((C.coefficientEquiv (ambientHom_injective A)).symm
      (C.spaceAction Q g) : A) : PolyDer k) = _
  rw [hinverse]
  rfl

theorem coordinatesPolynomialLift_spaceAction_pow
    (C : Coordinates (ambientHom A) J) (Q : A) (g : C.space) (n : ℕ) :
    coordinatesPolynomialLift C ((C.spaceAction Q ^ n) g) =
      (fun D : PolyDer k => ⁅(Q : PolyDer k),D⁆)^[n]
        (coordinatesPolynomialLift C g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, coordinatesPolynomialLift_spaceAction,
        Function.iterate_succ_apply', ih]

/-- Linear independence in scalar coordinates gives independence of an
orbit consisting entirely of polynomial fields. -/
theorem polynomial_orbit_linearIndependent_of_scalar
    (C : Coordinates (ambientHom A) J) (Q : A) (g : C.space)
    (hli : LinearIndependent k (fun n : ℕ => (C.spaceAction Q ^ n) g)) :
    LinearIndependent k
      (fun n : ℕ => (fun D : PolyDer k => ⁅(Q : PolyDer k),D⁆)^[n]
        (coordinatesPolynomialLift C g)) := by
  have hm := hli.map' (coordinatesPolynomialLift C)
    (LinearMap.ker_eq_bot.mpr (coordinatesPolynomialLift_injective C))
  simpa only [Function.comp_def, coordinatesPolynomialLift_spaceAction_pow] using hm

/-- The seed can be chosen in the original polynomial ideal, with its
scalar coordinate exactly equal to the prescribed vector `g`. -/
theorem polynomial_ideal_witness_of_scalar_linearIndependent
    (C : Coordinates (ambientHom A) J) (Q : A) (g : C.space)
    (hli : LinearIndependent k (fun n : ℕ => (C.spaceAction Q ^ n) g)) :
    ∃ E : J, C.coefficientEquiv (ambientHom_injective A) E = g ∧
      ((E : A) : PolyDer k) ≠ 0 ∧
      LinearIndependent k
        (fun n : ℕ => (fun D : PolyDer k => ⁅(Q : PolyDer k),D⁆)^[n]
          ((E : A) : PolyDer k)) := by
  let E := (C.coefficientEquiv (ambientHom_injective A)).symm g
  have hpoly := polynomial_orbit_linearIndependent_of_scalar C Q g hli
  refine ⟨E, LinearEquiv.apply_symm_apply _ g, ?_, hpoly⟩
  change coordinatesPolynomialLift C g ≠ 0
  have hz := hpoly.ne_zero 0
  simpa only [Function.iterate_zero_apply] using hz

theorem polynomial_witness_of_scalar_linearIndependent
    (C : Coordinates (ambientHom A) J) (Q : A) (g : C.space)
    (hli : LinearIndependent k (fun n : ℕ => (C.spaceAction Q ^ n) g)) :
    ∃ E : PolyDer k, E ∈ A ∧ E ≠ 0 ∧
      LinearIndependent k
        (fun n : ℕ => (fun D : PolyDer k => ⁅(Q : PolyDer k),D⁆)^[n] E) := by
  obtain ⟨E,_,hE,hliE⟩ := polynomial_ideal_witness_of_scalar_linearIndependent C Q g hli
  exact ⟨((E : A) : PolyDer k), E.val.property, hE, hliE⟩

/-- A scalar independent orbit forces infinite dimension of the original
polynomial algebra. No finite-dimensional quotient assumption is needed. -/
theorem polynomial_algebra_not_finiteDimensional_of_scalar_linearIndependent
    (C : Coordinates (ambientHom A) J) (Q : A) (g : C.space)
    (hli : LinearIndependent k (fun n : ℕ => (C.spaceAction Q ^ n) g)) :
    ¬ FiniteDimensional k A := by
  intro hA
  let _ : FiniteDimensional k A := hA
  let _ : FiniteDimensional k J := inferInstance
  let _ : FiniteDimensional k C.space :=
    (C.finiteDimensional_iff (ambientHom_injective A)).mp inferInstance
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

/-- An infinite scalar cyclic space supplies a nonzero polynomial seed in
the original ideal whose complete adjoint orbit is linearly independent. -/
theorem polynomial_ideal_witness_of_infinite_scalar_cyclicSpan
    (C : Coordinates (ambientHom A) J) (Q : A) (g : C.space)
    (hinf : ¬ FiniteDimensional k (cyclicSpan (C.spaceAction Q) g)) :
    ∃ E : J, C.coefficientEquiv (ambientHom_injective A) E = g ∧
      ((E : A) : PolyDer k) ≠ 0 ∧
      LinearIndependent k
        (fun n : ℕ => (fun D : PolyDer k => ⁅(Q : PolyDer k),D⁆)^[n]
          ((E : A) : PolyDer k)) :=
  polynomial_ideal_witness_of_scalar_linearIndependent C Q g
    ((cyclicSpan_not_finiteDimensional_iff_linearIndependent (C.spaceAction Q) g).mp hinf)

theorem polynomial_algebra_not_finiteDimensional_of_infinite_scalar_cyclicSpan
    (C : Coordinates (ambientHom A) J) (Q : A) (g : C.space)
    (hinf : ¬ FiniteDimensional k (cyclicSpan (C.spaceAction Q) g)) :
    ¬ FiniteDimensional k A :=
  polynomial_algebra_not_finiteDimensional_of_scalar_linearIndependent C Q g
    ((cyclicSpan_not_finiteDimensional_iff_linearIndependent (C.spaceAction Q) g).mp hinf)

end
end Closure.PolynomialScalar
