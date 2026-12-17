module

public import Closure.ExecutablePolynomial
public import Closure.CyclicOrbitRelations
public import Mathlib.Algebra.Polynomial.OfFn

@[expose] public section

/-!
# Explicit annihilating polynomials from finite orbit relations

A rational coefficient vector is stored in increasing order of exponent.
The executable constructor is exactly the existing list-based polynomial
constructor. Its coefficients, degree bound, and evaluation on an operator
are proved here, including the empty vector and the zero polynomial.
-/

namespace Closure.ExecutableOrbitPolynomial

open Polynomial
open scoped BigOperators

/-- Coefficients are ordered from the constant term to the highest position.
Trailing zeros are permitted. -/
def polynomialFromCoefficients {n : ℕ} (c : Vector ℚ n) : ℚ[X] :=
  RationalInfinityInput.polynomialOfList c.toList

/-- The coefficient list returned to a caller represents this exact polynomial. -/
theorem polynomial_eq_polynomialOfList {n : ℕ} (c : Vector ℚ n) :
    polynomialFromCoefficients c = RationalInfinityInput.polynomialOfList c.toList := rfl

@[simp] theorem coeff_polynomialFromCoefficients {n : ℕ} (c : Vector ℚ n) (j : ℕ) :
    (polynomialFromCoefficients c).coeff j = c.toList.getD j 0 :=
  RationalInfinityInput.polynomialOfList_coeff c.toList j

@[simp] theorem coeff_polynomialFromCoefficients_fin {n : ℕ}
    (c : Vector ℚ n) (i : Fin n) :
    (polynomialFromCoefficients c).coeff i.val = c[i.val] := by
  rw [coeff_polynomialFromCoefficients, List.getD_eq_getElem?_getD]
  simp [i.isLt]

theorem coeff_polynomialFromCoefficients_of_ge {n : ℕ}
    (c : Vector ℚ n) (j : ℕ) (hj : n ≤ j) :
    (polynomialFromCoefficients c).coeff j = 0 := by
  rw [coeff_polynomialFromCoefficients, List.getD_eq_getElem?_getD]
  simp [Nat.not_lt_of_ge hj]

/-- Comparison with Mathlib's finite coefficient linear map. -/
theorem polynomial_eq_ofFn {n : ℕ} (c : Vector ℚ n) :
    polynomialFromCoefficients c = Polynomial.ofFn n (fun i => c[i.val]) := by
  ext j
  by_cases hj : j < n
  · rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hj]
    exact coeff_polynomialFromCoefficients_fin c ⟨j, hj⟩
  · rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hj)]
    exact coeff_polynomialFromCoefficients_of_ge c j (Nat.le_of_not_gt hj)

theorem polynomial_eq_zero_iff {n : ℕ} (c : Vector ℚ n) :
    polynomialFromCoefficients c = 0 ↔ ∀ i : Fin n, c[i.val] = 0 := by
  constructor
  · intro hp i
    have h := congrArg (fun p : ℚ[X] => p.coeff i.val) hp
    simpa only [coeff_polynomialFromCoefficients_fin, Polynomial.coeff_zero] using h
  · intro hc
    apply Polynomial.ext
    intro j
    by_cases hj : j < n
    · rw [coeff_polynomialFromCoefficients_fin c ⟨j, hj⟩, hc, Polynomial.coeff_zero]
    · rw [coeff_polynomialFromCoefficients_of_ge c j (Nat.le_of_not_gt hj),
        Polynomial.coeff_zero]

/-- A nonzero kernel coefficient gives a genuinely nonzero polynomial. -/
theorem polynomial_ne_zero_iff {n : ℕ} (c : Vector ℚ n) :
    polynomialFromCoefficients c ≠ 0 ↔ ∃ i : Fin n, c[i.val] ≠ 0 := by
  classical
  rw [ne_eq, polynomial_eq_zero_iff, not_forall]

theorem polynomial_eq_zero_iff_vector {n : ℕ} (c : Vector ℚ n) :
    polynomialFromCoefficients c = 0 ↔ c = Vector.replicate n 0 := by
  rw [polynomial_eq_zero_iff]
  constructor
  · intro hc
    apply Vector.ext
    intro j hj
    simpa only [Vector.getElem_replicate] using hc ⟨j, hj⟩
  · intro hc i
    simp only [hc, Vector.getElem_replicate]

theorem polynomial_ne_zero_iff_vector {n : ℕ} (c : Vector ℚ n) :
    polynomialFromCoefficients c ≠ 0 ↔ c ≠ Vector.replicate n 0 :=
  not_congr (polynomial_eq_zero_iff_vector c)

/-- This degree bound uses `degree`, so it also includes the empty vector. -/
theorem degree_lt {n : ℕ} (c : Vector ℚ n) :
    (polynomialFromCoefficients c).degree < (n : WithBot ℕ) := by
  rw [polynomial_eq_ofFn]
  exact Polynomial.ofFn_degree_lt _

theorem natDegree_lt {n : ℕ} (c : Vector ℚ n) (hn : 0 < n) :
    (polynomialFromCoefficients c).natDegree < n := by
  rw [polynomial_eq_ofFn]
  exact Polynomial.ofFn_natDegree_lt hn _

/-- The finite polynomial sum that realizes the supplied coefficient vector. -/
theorem polynomial_eq_sum_monomial {n : ℕ} (c : Vector ℚ n) :
    polynomialFromCoefficients c = ∑ i : Fin n, Polynomial.monomial i.val c[i.val] := by
  rw [polynomial_eq_ofFn, Polynomial.ofFn_eq_sum_monomial]

section Operator

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- Evaluating the constructed polynomial in any rational linear operator
gives exactly the finite orbit relation with the supplied coefficients. -/
theorem aeval_apply (T : Module.End ℚ M) (v : M) {n : ℕ} (c : Vector ℚ n) :
    Polynomial.aeval T (polynomialFromCoefficients c) v =
      ∑ i : Fin n, c[i.val] • (T ^ i.val) v := by
  rw [polynomial_eq_sum_monomial]
  simp only [map_sum, Polynomial.aeval_monomial, LinearMap.sum_apply,
    Module.End.mul_apply, Module.algebraMap_end_apply]

theorem annihilates_of_relation (T : Module.End ℚ M) (v : M) {n : ℕ}
    (c : Vector ℚ n) (hc : ∑ i : Fin n, c[i.val] • (T ^ i.val) v = 0) :
    Polynomial.aeval T (polynomialFromCoefficients c) v = 0 := by
  rw [aeval_apply, hc]

/-- The explicit nonzero annihilating polynomial, without any coefficient
search or choice in the construction. -/
theorem nonzero_annihilator_of_relation (T : Module.End ℚ M) (v : M) {n : ℕ}
    (c : Vector ℚ n) (hnz : ∃ i : Fin n, c[i.val] ≠ 0)
    (hc : ∑ i : Fin n, c[i.val] • (T ^ i.val) v = 0) :
    polynomialFromCoefficients c ≠ 0 ∧
      Polynomial.aeval T (polynomialFromCoefficients c) v = 0 :=
  ⟨(polynomial_ne_zero_iff c).mpr hnz, annihilates_of_relation T v c hc⟩

/-- An actual nontrivial finite relation certifies the entire cyclic space. -/
theorem finiteDimensional_of_relation (T : Module.End ℚ M) (v : M) {n : ℕ}
    (c : Vector ℚ n) (hnz : ∃ i : Fin n, c[i.val] ≠ 0)
    (hc : ∑ i : Fin n, c[i.val] • (T ^ i.val) v = 0) :
    FiniteDimensional ℚ (CyclicOperators.cyclicSpan T v) :=
  CyclicOperators.cyclicSpan_finiteDimensional_of_aeval_eq_zero T v
    (polynomialFromCoefficients c) ((polynomial_ne_zero_iff c).mpr hnz)
    (annihilates_of_relation T v c hc)

end Operator
end Closure.ExecutableOrbitPolynomial
