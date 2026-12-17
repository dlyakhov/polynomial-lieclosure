module

public import Closure.GenericTaylor
public import Mathlib.LinearAlgebra.Finsupp.Defs

@[expose] public section

/-!
# Differentiation of polynomial coefficients with respect to parameters

The displacement variables are fixed.  The coefficient derivative is built
from an actual derivation of the coefficient ring, not from a formal rule.
-/

namespace Closure.Generic

noncomputable section

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

open MvPolynomial

/-- Apply a parameter derivation to every coefficient, keeping the polynomial
variables fixed. -/
def coeffDeriv (δ : Derivation R K K) : Poly K →+ Poly K :=
  AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom δ.toLinearMap.toAddMonoidHom).comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)

@[simp] theorem coeff_coeffDeriv (δ : Derivation R K K)
    (f : Poly K) (m : Fin 2 →₀ ℕ) :
    (coeffDeriv δ f).coeff m = δ (f.coeff m) := rfl

theorem coeffDeriv_mul (δ : Derivation R K K) (f g : Poly K) :
    coeffDeriv δ (f * g) = f * coeffDeriv δ g + g * coeffDeriv δ f := by
  classical
  apply MvPolynomial.ext
  intro m
  simp only [coeff_coeffDeriv, MvPolynomial.coeff_mul, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  congr 1
  exact Finset.sum_equiv (Equiv.prodComm _ _)
    (by intro x; simp [Finset.mem_antidiagonal, add_comm]) (by intro x hx; rfl)

@[simp] theorem coeffDeriv_C (δ : Derivation R K K) (a : K) :
    coeffDeriv δ (C a) = C (δ a) := by
  classical
  apply MvPolynomial.ext
  intro m
  by_cases hm : 0 = m <;> simp [MvPolynomial.coeff_C, hm]

@[simp] theorem coeffDeriv_X (δ : Derivation R K K) (i : Fin 2) :
    coeffDeriv δ (X i) = 0 := by
  classical
  apply MvPolynomial.ext
  intro m
  simp [MvPolynomial.coeff_X, apply_ite]

theorem coeffDeriv_homogeneousComponent (δ : Derivation R K K) (n : ℕ) (f : Poly K) :
    coeffDeriv δ (homogeneousComponent n f) = homogeneousComponent n (coeffDeriv δ f) := by
  classical
  apply MvPolynomial.ext
  intro m
  by_cases hm : m.degree = n <;> simp [MvPolynomial.coeff_homogeneousComponent, hm]

theorem coeffDeriv_pderiv (δ : Derivation R K K) (i : Fin 2) (f : Poly K) :
    coeffDeriv δ (pderiv i f) = pderiv i (coeffDeriv δ f) := by
  apply MvPolynomial.ext
  intro m
  simp [MvPolynomial.coeff_pderiv, Derivation.leibniz, smul_eq_mul, mul_comm]

theorem PolyVanishesBelow.coeffDeriv {f : Poly K} {d : ℕ}
    (hf : PolyVanishesBelow f d) (δ : Derivation R K K) :
    PolyVanishesBelow (coeffDeriv δ f) d := by
  intro n hn
  rw [← coeffDeriv_homogeneousComponent, hf n hn, map_zero]

theorem coeffDeriv_isHomogeneous (δ : Derivation R K K) {f : Poly K} {d : ℕ}
    (hf : f.IsHomogeneous d) : (coeffDeriv δ f).IsHomogeneous d := by
  have he : homogeneousComponent d (coeffDeriv δ f) = coeffDeriv δ f := by
    rw [← coeffDeriv_homogeneousComponent, homogeneousComponent_eq_self hf]
  rw [← he]
  exact homogeneousComponent_isHomogeneous d _

end
end Closure.Generic
