module

public import Closure.RationalPrefixMatrix
public import Closure.ExecutableRationalLinearAlgebra

@[expose] public section

/-!
# Transport exact coefficient relations from matrices to rational functions

Stage 19 proved an equivalence of linear independence. Extraction of a concrete
annihilator needs the stronger statement that the same coefficient vector is
a relation on both sides. This module establishes that statement for every
finite family of valid rational fractions, without an orbit hypothesis.
-/

namespace Closure.RationalKernelTransport

open Polynomial
open scoped BigOperators Matrix
open Closure.RationalInfinityInput (FractionData)
open Closure.RationalPrefixMatrix
open Closure.ExecutableRationalLinearAlgebra

noncomputable section

local instance transportRatFuncRationalAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

/-- The data-valued coefficient table has exactly the old matrix semantics. -/
@[simp] theorem dataMatrix_coefficientMatrixData {n : ℕ} (f : Fin n → FractionData) :
    dataMatrix (coefficientMatrixData f) = coefficientMatrix f := by
  ext j i
  exact coefficientMatrixData_get f j i

/-- Every matrix kernel vector gives the same relation between cleared numerators. -/
theorem sum_cleared_eq_zero_of_mulVec_eq_zero {n : ℕ}
    (f : Fin n → FractionData) (c : Fin n → ℚ)
    (h : (coefficientMatrix f).mulVec c = 0) :
    ∑ i : Fin n, c i • clearedNumerator f i = 0 := by
  ext k
  by_cases hk : k < rowCount f
  · have hh := congrFun h (⟨k, hk⟩ : Fin (rowCount f))
    simpa [Matrix.mulVec, dotProduct, coefficientMatrix_apply,
      Polynomial.finsetSum_coeff, Polynomial.coeff_smul, mul_comm] using hh
  · have hc : ∀ i : Fin n, (clearedNumerator f i).coeff k = 0 := by
      intro i
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      exact lt_of_lt_of_le (clearedNumerator_natDegree_lt f i) (Nat.le_of_not_gt hk)
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, hc,
      smul_zero, Finset.sum_const_zero, Polynomial.coeff_zero]

/-- Conversely, a polynomial relation gives a kernel vector of the coefficient table. -/
theorem mulVec_eq_zero_of_sum_cleared_eq_zero {n : ℕ}
    (f : Fin n → FractionData) (c : Fin n → ℚ)
    (h : ∑ i : Fin n, c i • clearedNumerator f i = 0) :
    (coefficientMatrix f).mulVec c = 0 := by
  ext j
  have hh := congrArg (fun p : ℚ[X] => p.coeff j.val) h
  simpa [Matrix.mulVec, dotProduct, coefficientMatrix_apply,
    Polynomial.finsetSum_coeff, Polynomial.coeff_smul, mul_comm] using hh

/-- Clearing denominators preserves each individual finite relation. -/
theorem sum_cleared_eq_zero_iff {n : ℕ} (f : Fin n → FractionData)
    (hf : ∀ i, (f i).Valid) (c : Fin n → ℚ) :
    (∑ i : Fin n, c i • clearedNumerator f i = 0) ↔
      ∑ i : Fin n, c i • (f i).value = 0 := by
  have hi := RationalWindows.quotientLinearMap_injective
    (commonDenominator f) (commonDenominator_ne_zero f hf)
  have heq := hi.eq_iff (a := ∑ i : Fin n, c i • clearedNumerator f i) (b := 0)
  simpa only [map_sum, map_smul, quotient_clearedNumerator f hf, map_zero] using heq.symm

/-- Full coefficient-preserving semantic bridge for rational matrix kernels. -/
theorem mulVec_eq_zero_iff_relation {n : ℕ} (f : Fin n → FractionData)
    (hf : ∀ i, (f i).Valid) (c : Fin n → ℚ) :
    (coefficientMatrix f).mulVec c = 0 ↔
      ∑ i : Fin n, c i • (f i).value = 0 := by
  constructor
  · intro h
    exact (sum_cleared_eq_zero_iff f hf c).mp
      (sum_cleared_eq_zero_of_mulVec_eq_zero f c h)
  · intro h
    exact mulVec_eq_zero_of_sum_cleared_eq_zero f c
      ((sum_cleared_eq_zero_iff f hf c).mpr h)

/-- The same bridge for actual stored matrices and stored coefficient vectors. -/
theorem data_mulVec_eq_zero_iff_relation {n : ℕ} (f : Fin n → FractionData)
    (hf : ∀ i, (f i).Valid) (c : Vector ℚ n) :
    (dataMatrix (coefficientMatrixData f)).mulVec (fun i => c[i.val]) = 0 ↔
      ∑ i : Fin n, c[i.val] • (f i).value = 0 := by
  rw [dataMatrix_coefficientMatrixData]
  exact mulVec_eq_zero_iff_relation f hf _

end
end Closure.RationalKernelTransport
