module

public import Closure.PlaneHomogenization
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

/-!
# Translation to an arbitrary base point

Affine translation is an actual algebra automorphism of the polynomial ring.
Conjugation by this automorphism is a Lie equivalence of polynomial derivations.
Its coordinate coefficients are exactly the translated coefficient polynomials.
-/

namespace Closure.Plane

noncomputable section

open MvPolynomial

def pointShiftHom (p : Fin 2 → ℂ) : PlanePoly →ₐ[ℂ] PlanePoly :=
  aeval (fun i => X i + C (p i))

@[simp] theorem pointShiftHom_X (p : Fin 2 → ℂ) (i : Fin 2) :
    pointShiftHom p (X i) = X i + C (p i) := by simp [pointShiftHom]

@[simp] theorem pointShiftHom_C (p : Fin 2 → ℂ) (a : ℂ) :
    pointShiftHom p (C a) = C a := by simp [pointShiftHom]

theorem pointShiftHom_comp (p q : Fin 2 → ℂ) :
    (pointShiftHom p).comp (pointShiftHom q) = pointShiftHom (p + q) := by
  ext i
  simp [add_assoc]

@[simp] theorem pointShiftHom_zero : pointShiftHom 0 = AlgHom.id ℂ PlanePoly := by
  ext i
  simp

@[simp] theorem pointShiftHom_neg_apply (p : Fin 2 → ℂ) (f : PlanePoly) :
    pointShiftHom (-p) (pointShiftHom p f) = f := by
  have he := congrArg (fun h : PlanePoly →ₐ[ℂ] PlanePoly => h f)
    (pointShiftHom_comp (-p) p)
  simpa using he

@[simp] theorem pointShiftHom_apply_neg (p : Fin 2 → ℂ) (f : PlanePoly) :
    pointShiftHom p (pointShiftHom (-p) f) = f := by
  have he := congrArg (fun h : PlanePoly →ₐ[ℂ] PlanePoly => h f)
    (pointShiftHom_comp p (-p))
  simpa using he

/-- Substitution `x ↦ x + p`, with inverse `x ↦ x - p`. -/
def pointShift (p : Fin 2 → ℂ) : PlanePoly ≃ₐ[ℂ] PlanePoly where
  __ := pointShiftHom p
  invFun := pointShiftHom (-p)
  left_inv := pointShiftHom_neg_apply p
  right_inv := pointShiftHom_apply_neg p

/-- Transport of a polynomial vector field under affine translation. -/
def translatedDerivation (p : Fin 2 → ℂ) (D : PlaneDerivation) : PlaneDerivation where
  toFun f := pointShiftHom p (D (pointShiftHom (-p) f))
  map_add' f g := by simp
  map_smul' c f := by simp
  map_one_eq_zero' := by simp
  leibniz' f g := by simp [Derivation.leibniz, smul_eq_mul]

@[simp] theorem translatedDerivation_apply (p : Fin 2 → ℂ)
    (D : PlaneDerivation) (f : PlanePoly) :
    translatedDerivation p D f = pointShiftHom p (D (pointShiftHom (-p) f)) := rfl

@[simp] theorem translatedDerivation_X (p : Fin 2 → ℂ)
    (D : PlaneDerivation) (i : Fin 2) :
    translatedDerivation p D (X i) = pointShiftHom p (D (X i)) := by
  simp [MvPolynomial.derivation_C]

@[simp] theorem translatedDerivation_neg_apply (p : Fin 2 → ℂ) (D : PlaneDerivation) :
    translatedDerivation (-p) (translatedDerivation p D) = D := by
  apply Derivation.ext
  intro f
  simp

@[simp] theorem translatedDerivation_apply_neg (p : Fin 2 → ℂ) (D : PlaneDerivation) :
    translatedDerivation p (translatedDerivation (-p) D) = D := by
  apply Derivation.ext
  intro f
  simp

theorem translatedDerivation_lie (p : Fin 2 → ℂ) (D E : PlaneDerivation) :
    translatedDerivation p ⁅D, E⁆ =
      ⁅translatedDerivation p D, translatedDerivation p E⁆ := by
  apply Derivation.ext
  intro f
  simp [Derivation.commutator_apply]

/-- Affine translation preserves the entire Lie algebra structure. -/
def pointTranslate (p : Fin 2 → ℂ) : PlaneDerivation ≃ₗ⁅ℂ⁆ PlaneDerivation where
  toFun := translatedDerivation p
  invFun := translatedDerivation (-p)
  left_inv := translatedDerivation_neg_apply p
  right_inv := translatedDerivation_apply_neg p
  map_add' D E := by
    apply Derivation.ext
    intro f
    simp
  map_smul' c D := by
    apply Derivation.ext
    intro f
    simp
  map_lie' {D E} := translatedDerivation_lie p D E

theorem pointTranslate_apply (p : Fin 2 → ℂ) (D : PlaneDerivation) :
    pointTranslate p D = translatedDerivation p D := rfl

@[simp] theorem pointTranslate_X (p : Fin 2 → ℂ) (D : PlaneDerivation) (i : Fin 2) :
    pointTranslate p D (X i) = pointShiftHom p (D (X i)) :=
  translatedDerivation_X p D i

def translatedAlgebra (p : Fin 2 → ℂ) (A : LieSubalgebra ℂ PlaneDerivation) :
    LieSubalgebra ℂ PlaneDerivation := A.map (pointTranslate p).toLieHom

def translatedAlgebraEquiv (p : Fin 2 → ℂ) (A : LieSubalgebra ℂ PlaneDerivation) :
    A ≃ₗ⁅ℂ⁆ translatedAlgebra p A :=
  LieSubalgebra.equivMapOfInjective (pointTranslate p).toLieHom A
    (pointTranslate p).injective

theorem translatedAlgebra_finiteDimensional_iff (p : Fin 2 → ℂ)
    (A : LieSubalgebra ℂ PlaneDerivation) :
    FiniteDimensional ℂ (translatedAlgebra p A) ↔ FiniteDimensional ℂ A := by
  constructor
  · intro h
    let := h
    exact (translatedAlgebraEquiv p A).toLinearEquiv.symm.finiteDimensional
  · intro h
    let := h
    exact (translatedAlgebraEquiv p A).toLinearEquiv.finiteDimensional

theorem translatedAlgebra_finrank (p : Fin 2 → ℂ)
    (A : LieSubalgebra ℂ PlaneDerivation) :
    Module.finrank ℂ (translatedAlgebra p A) = Module.finrank ℂ A :=
  (translatedAlgebraEquiv p A).toLinearEquiv.symm.finrank_eq

end
end Closure.Plane
