module

public import Closure.RationalInfinityInput
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

/-!
# Executable finite places with proved monicity and irreducibility

A `Place` packages the polynomial together with the properties required by the
finite-place local theorem. The constructors below use concrete coefficient
lists, so their polynomial data execute without noncomputable operations.
-/

namespace Closure.RationalFiniteInput

open Polynomial
open Closure.RationalInfinityInput

/-- A finite place supplied as a monic irreducible polynomial with proofs. -/
structure Place where
  polynomial : ℚ[X]
  monic : polynomial.Monic
  irreducible : Irreducible polynomial

theorem Place.natDegree_pos (q : Place) : 0 < q.polynomial.natDegree :=
  q.irreducible.natDegree_pos

/-- Concrete coefficient data for `X-c` agree with the standard polynomial. -/
theorem polynomialOfList_linear (c : ℚ) :
    polynomialOfList [-c, 1] = Polynomial.X - Polynomial.C c := by
  ext i
  rcases i with _ | (_ | i) <;> simp [Polynomial.coeff_X, Polynomial.coeff_C]

/-- The rational finite point `c`, constructed from executable coefficient data. -/
def linearAt (c : ℚ) : Place where
  polynomial := polynomialOfList [-c, 1]
  monic := by rw [polynomialOfList_linear]; exact Polynomial.monic_X_sub_C c
  irreducible := by rw [polynomialOfList_linear]; exact Polynomial.irreducible_X_sub_C c

@[simp] theorem linearAt_polynomial (c : ℚ) :
    (linearAt c).polynomial = Polynomial.X - Polynomial.C c :=
  polynomialOfList_linear c

/-- Concrete coefficient data for `X²+c` agree with the standard polynomial. -/
theorem polynomialOfList_quadratic (c : ℚ) :
    polynomialOfList [c, 0, 1] = Polynomial.X ^ 2 + Polynomial.C c := by
  ext i
  rcases i with _ | (_ | (_ | i)) <;> simp [Polynomial.coeff_X_pow, Polynomial.coeff_C]

/-- The polynomial `X²+c` is irreducible over the rationals whenever `c>0`. -/
theorem irreducible_quadraticPositive (c : ℚ) (hc : 0 < c) :
    Irreducible ((Polynomial.X : ℚ[X]) ^ 2 + Polynomial.C c) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp only [Polynomial.natDegree_X_pow_add_C, Finset.mem_Icc]
    exact ⟨by decide, by decide⟩
  · intro x hx
    have heq : x ^ 2 + c = 0 := by simpa [Polynomial.IsRoot] using hx
    nlinarith [sq_nonneg x]

/-- A quadratic place, built from coefficient data and a positivity proof. -/
def quadraticPositive (c : ℚ) (hc : 0 < c) : Place where
  polynomial := polynomialOfList [c, 0, 1]
  monic := by
    rw [polynomialOfList_quadratic]
    exact Polynomial.monic_X_pow_add_C c (by decide : (2 : ℕ) ≠ 0)
  irreducible := by
    rw [polynomialOfList_quadratic]
    exact irreducible_quadraticPositive c hc

@[simp] theorem quadraticPositive_polynomial (c : ℚ) (hc : 0 < c) :
    (quadraticPositive c hc).polynomial = Polynomial.X ^ 2 + Polynomial.C c :=
  polynomialOfList_quadratic c

end Closure.RationalFiniteInput
