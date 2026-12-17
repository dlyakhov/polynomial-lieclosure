module

public import Closure.GenericTaylor
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

/-!
# Translation to an arbitrary base point

Affine translation is an actual algebra automorphism of the polynomial ring.
Conjugation by this automorphism is a Lie equivalence of polynomial derivations.
Its coordinate coefficients are exactly the translated coefficient polynomials.
-/

namespace Closure.Generic

noncomputable section

variable {K : Type*} [Field K]

open MvPolynomial

def pointShiftHom (p : Fin 2 → K) : (Poly K) →ₐ[K] (Poly K) :=
  aeval (fun i => X i + C (p i))

@[simp] theorem pointShiftHom_X (p : Fin 2 → K) (i : Fin 2) :
    pointShiftHom p (X i) = X i + C (p i) := by simp [pointShiftHom]

@[simp] theorem pointShiftHom_C (p : Fin 2 → K) (a : K) :
    pointShiftHom p (C a) = C a := by simp [pointShiftHom]

theorem pointShiftHom_comp (p q : Fin 2 → K) :
    (pointShiftHom p).comp (pointShiftHom q) = pointShiftHom (p + q) := by
  ext i
  simp [add_assoc]

@[simp] theorem pointShiftHom_zero : pointShiftHom 0 = AlgHom.id K (Poly K) := by
  ext i
  simp

@[simp] theorem pointShiftHom_neg_apply (p : Fin 2 → K) (f : (Poly K)) :
    pointShiftHom (-p) (pointShiftHom p f) = f := by
  have he := congrArg (fun h : (Poly K) →ₐ[K] (Poly K) => h f)
    (pointShiftHom_comp (-p) p)
  simpa using he

@[simp] theorem pointShiftHom_apply_neg (p : Fin 2 → K) (f : (Poly K)) :
    pointShiftHom p (pointShiftHom (-p) f) = f := by
  have he := congrArg (fun h : (Poly K) →ₐ[K] (Poly K) => h f)
    (pointShiftHom_comp p (-p))
  simpa using he

/-- Substitution `x ↦ x + p`, with inverse `x ↦ x - p`. -/
def pointShift (p : Fin 2 → K) : (Poly K) ≃ₐ[K] (Poly K) where
  __ := pointShiftHom p
  invFun := pointShiftHom (-p)
  left_inv := pointShiftHom_neg_apply p
  right_inv := pointShiftHom_apply_neg p

/-- Transport of a polynomial vector field under affine translation. -/
def translatedDerivation (p : Fin 2 → K) (D : (PolyDer K)) : (PolyDer K) where
  toFun f := pointShiftHom p (D (pointShiftHom (-p) f))
  map_add' f g := by simp
  map_smul' c f := by simp
  map_one_eq_zero' := by simp
  leibniz' f g := by simp [Derivation.leibniz, smul_eq_mul]

@[simp] theorem translatedDerivation_apply (p : Fin 2 → K)
    (D : (PolyDer K)) (f : (Poly K)) :
    translatedDerivation p D f = pointShiftHom p (D (pointShiftHom (-p) f)) := rfl

@[simp] theorem translatedDerivation_X (p : Fin 2 → K)
    (D : (PolyDer K)) (i : Fin 2) :
    translatedDerivation p D (X i) = pointShiftHom p (D (X i)) := by
  simp [MvPolynomial.derivation_C]

@[simp] theorem translatedDerivation_neg_apply (p : Fin 2 → K) (D : (PolyDer K)) :
    translatedDerivation (-p) (translatedDerivation p D) = D := by
  apply Derivation.ext
  intro f
  simp

@[simp] theorem translatedDerivation_apply_neg (p : Fin 2 → K) (D : (PolyDer K)) :
    translatedDerivation p (translatedDerivation (-p) D) = D := by
  apply Derivation.ext
  intro f
  simp

theorem translatedDerivation_lie (p : Fin 2 → K) (D E : (PolyDer K)) :
    translatedDerivation p ⁅D, E⁆ =
      ⁅translatedDerivation p D, translatedDerivation p E⁆ := by
  apply Derivation.ext
  intro f
  simp [Derivation.commutator_apply]

/-- Affine translation preserves the entire Lie algebra structure. -/
def pointTranslate (p : Fin 2 → K) : (PolyDer K) ≃ₗ⁅K⁆ (PolyDer K) where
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

theorem pointTranslate_apply (p : Fin 2 → K) (D : (PolyDer K)) :
    pointTranslate p D = translatedDerivation p D := rfl

@[simp] theorem pointTranslate_X (p : Fin 2 → K) (D : (PolyDer K)) (i : Fin 2) :
    pointTranslate p D (X i) = pointShiftHom p (D (X i)) :=
  translatedDerivation_X p D i

def translatedAlgebra (p : Fin 2 → K) (A : LieSubalgebra K (PolyDer K)) :
    LieSubalgebra K (PolyDer K) := A.map (pointTranslate p).toLieHom

def translatedAlgebraEquiv (p : Fin 2 → K) (A : LieSubalgebra K (PolyDer K)) :
    A ≃ₗ⁅K⁆ translatedAlgebra p A :=
  LieSubalgebra.equivMapOfInjective (pointTranslate p).toLieHom A
    (pointTranslate p).injective

theorem translatedAlgebra_finiteDimensional_iff (p : Fin 2 → K)
    (A : LieSubalgebra K (PolyDer K)) :
    FiniteDimensional K (translatedAlgebra p A) ↔ FiniteDimensional K A := by
  constructor
  · intro h
    let := h
    exact (translatedAlgebraEquiv p A).toLinearEquiv.symm.finiteDimensional
  · intro h
    let := h
    exact (translatedAlgebraEquiv p A).toLinearEquiv.finiteDimensional

theorem translatedAlgebra_finrank (p : Fin 2 → K)
    (A : LieSubalgebra K (PolyDer K)) :
    Module.finrank K (translatedAlgebra p A) = Module.finrank K A :=
  (translatedAlgebraEquiv p A).toLinearEquiv.symm.finrank_eq

end
end Closure.Generic
