module

public import Closure.RationalKernelExtraction
public import Closure.ExecutableOrbitPolynomial

@[expose] public section

/-!
# The first dependence returned by the kernel extractor

The executable extractor stops at the first dependent column family. It then
keeps that relation unchanged, extending it only by zero coefficients. Hence
the last nonzero coefficient is one, and all the preceding columns are
independent. These statements concern the actual returned vector.
-/

namespace Closure.RationalKernelMinimal

open Closure.ExecutableRationalLinearAlgebra
open Closure.RationalCramerRelation
open Closure.RationalKernelExtraction
open Closure.ExecutableOrbitPolynomial

/-- The first `d` columns of an already stored matrix. -/
def initialColumns {m n : ℕ} (A : MatrixData m n) (d : ℕ) (hd : d ≤ n) :
    Fin d → (Fin m → ℚ) :=
  fun i j => (dataMatrix A) j (Fin.castLE hd i)

@[simp] theorem initialColumns_apply {m n : ℕ} (A : MatrixData m n)
    (d : ℕ) (hd : d ≤ n) (i : Fin d) (j : Fin m) :
    initialColumns A d hd i j = A[j.val][i.val]'(lt_of_lt_of_le i.isLt hd) := rfl

/-- Dropping the last column does not change an earlier initial family. -/
theorem initialColumns_prefixColumns {m n d : ℕ} (A : MatrixData m (n + 1))
    (hd : d ≤ n) :
    initialColumns (prefixColumns A) d hd =
      initialColumns A d (hd.trans (Nat.le_succ n)) := by
  ext i j
  simp [initialColumns, dataMatrix, prefixColumns]

/-- The full previous matrix is the initial family of the enlarged matrix. -/
theorem initialColumns_eq_previous {m n : ℕ} (A : MatrixData m (n + 1)) :
    initialColumns A n (Nat.le_succ n) =
      (fun i : Fin n => fun j : Fin m => (prefixColumns A)[j.val][i.val]) := by
  ext i j
  simp [initialColumns, dataMatrix, prefixColumns]

/-- The algorithm returns a first relation: a coefficient one, zero
coefficients after it, and independent columns before it. -/
theorem kernel_eq_some_firstRelation {m n : ℕ}
    (A : MatrixData m n) (c : Vector ℚ n) (hk : kernel A = some c) :
    ∃ d : Fin n, c[d.val] = 1 ∧
      (∀ i : Fin n, d.val < i.val → c[i.val] = 0) ∧
      LinearIndependent ℚ (initialColumns A d.val (Nat.le_of_lt d.isLt)) := by
  induction n with
  | zero => simp only [kernel] at hk; cases hk
  | succ n ih =>
      cases hp : kernel (prefixColumns A) with
      | some b =>
          have heq : extendZero b = c := by
            simpa only [kernel, hp, Option.some.injEq] using hk
          subst c
          obtain ⟨d, hd, hz, hind⟩ := ih (prefixColumns A) b hp
          refine ⟨d.castSucc, ?_, ?_, ?_⟩
          · simpa only [extendZero_get_castSucc] using hd
          · intro i hi
            by_cases hin : i.val < n
            · have he : (⟨i.val, hin⟩ : Fin n).castSucc = i := Fin.ext rfl
              rw [← he, extendZero_get_castSucc]
              exact hz ⟨i.val, hin⟩ hi
            · have he : i = Fin.last n := Fin.ext (by change i.val = n; omega)
              rw [he, extendZero_get_last]
          · simpa only [Fin.val_castSucc, initialColumns_prefixColumns] using hind
      | none =>
          have hpre := (kernel_eq_none_iff (prefixColumns A)).mp hp
          by_cases hA : independentData A = true
          · simp only [kernel, hp, hA, ite_true] at hk
            cases hk
          · have hdep : independentData A = false := Bool.eq_false_iff.mpr hA
            have heq : dependentExtensionVector A = c := by
              simpa only [kernel, hp, hdep, Bool.false_eq_true, ite_false,
                Option.some.injEq] using hk
            subst c
            refine ⟨Fin.last n, dependentExtensionVector_last A, ?_, ?_⟩
            · intro i hi
              exact False.elim (by have := i.isLt; simp only [Fin.val_last] at hi; omega)
            · simpa only [Fin.val_last, initialColumns_eq_previous] using hpre

/-- Coefficients vanishing after position `d` give the corresponding degree
bound, regardless of any trailing zero entries in their stored vector. -/
theorem polynomial_natDegree_le_of_zero_above {n : ℕ} (c : Vector ℚ n)
    (d : Fin n) (hz : ∀ i : Fin n, d.val < i.val → c[i.val] = 0) :
    (polynomialFromCoefficients c).natDegree ≤ d.val := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases hjn : j < n
  · rw [coeff_polynomialFromCoefficients_fin c ⟨j, hjn⟩]
    exact hz ⟨j, hjn⟩ hj
  · exact coeff_polynomialFromCoefficients_of_ge c j (Nat.le_of_not_gt hjn)

/-- The distinguished coefficient one is the leading coefficient. -/
theorem polynomial_natDegree_eq_of_firstRelation {n : ℕ} (c : Vector ℚ n)
    (d : Fin n) (hd : c[d.val] = 1)
    (hz : ∀ i : Fin n, d.val < i.val → c[i.val] = 0) :
    (polynomialFromCoefficients c).natDegree = d.val := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (polynomial_natDegree_le_of_zero_above c d hz)
  rw [coeff_polynomialFromCoefficients_fin, hd]
  exact one_ne_zero

/-- The actual polynomial returned by kernel extraction is monic. -/
theorem kernel_eq_some_monic {m n : ℕ} (A : MatrixData m n)
    (c : Vector ℚ n) (hk : kernel A = some c) :
    (polynomialFromCoefficients c).Monic := by
  obtain ⟨d, hd, hz, _⟩ := kernel_eq_some_firstRelation A c hk
  apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one d.val
    (polynomial_natDegree_le_of_zero_above c d hz)
  rw [coeff_polynomialFromCoefficients_fin, hd]

/-- A returned relation has degree strictly below the number of input columns. -/
theorem kernel_eq_some_natDegree_lt {m n : ℕ} (A : MatrixData m n)
    (c : Vector ℚ n) (hk : kernel A = some c) :
    (polynomialFromCoefficients c).natDegree < n := by
  obtain ⟨d, hd, hz, _⟩ := kernel_eq_some_firstRelation A c hk
  rw [polynomial_natDegree_eq_of_firstRelation c d hd hz]
  exact d.isLt

/-- Every column before the degree of the returned polynomial is independent.
This is a theorem about the returned relation, not an extra solver premise. -/
theorem kernel_eq_some_initialColumns_independent {m n : ℕ} (A : MatrixData m n)
    (c : Vector ℚ n) (hk : kernel A = some c) :
    LinearIndependent ℚ (initialColumns A (polynomialFromCoefficients c).natDegree
      (Nat.le_of_lt (kernel_eq_some_natDegree_lt A c hk))) := by
  obtain ⟨⟨d, hdn⟩, hd, hz, hind⟩ := kernel_eq_some_firstRelation A c hk
  have he := polynomial_natDegree_eq_of_firstRelation c ⟨d, hdn⟩ hd hz
  change (polynomialFromCoefficients c).natDegree = d at he
  subst d
  exact hind

/-- A version which packages the bound needed to select the initial columns. -/
theorem kernel_eq_some_prefix_independent {m n : ℕ} (A : MatrixData m n)
    (c : Vector ℚ n) (hk : kernel A = some c) :
    ∃ hd : (polynomialFromCoefficients c).natDegree ≤ n,
      LinearIndependent ℚ (initialColumns A (polynomialFromCoefficients c).natDegree hd) :=
  ⟨Nat.le_of_lt (kernel_eq_some_natDegree_lt A c hk),
    kernel_eq_some_initialColumns_independent A c hk⟩

end Closure.RationalKernelMinimal
