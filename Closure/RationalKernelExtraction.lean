module

public import Closure.ExecutableRationalLinearAlgebra
public import Closure.RationalCramerRelation
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Executable nonzero kernel witnesses for rational coefficient matrices

The extraction procedure works on stored matrix data. It examines the columns
in their supplied order, preserving the first dependence found by appending
zero coefficients. When the previous columns are independent, a verified
Gram--Cramer relation supplies a dependence involving the last column.
-/

namespace Closure.RationalKernelExtraction

open scoped BigOperators Matrix
open Closure.ExecutableRationalLinearAlgebra
open Closure.RationalCramerRelation

/-- The indexed function represented by a stored coefficient vector. -/
def vectorFunction {n : ℕ} (c : Vector ℚ n) : Fin n → ℚ := fun i => c[i.val]

/-- A returned vector must be nonzero and annihilated by the input matrix. -/
def IsWitness {m n : ℕ} (A : MatrixData m n) (c : Vector ℚ n) : Prop :=
  vectorFunction c ≠ 0 ∧ (dataMatrix A).mulVec (vectorFunction c) = 0

/-- Preserve an earlier relation when one more column is appended. -/
def extendZero {n : ℕ} (c : Vector ℚ n) : Vector ℚ (n + 1) := c.push 0

@[simp] theorem extendZero_get_castSucc {n : ℕ} (c : Vector ℚ n) (i : Fin n) :
    (extendZero c)[i.castSucc.val] = c[i.val] := by
  simp only [extendZero, Fin.val_castSucc, Vector.getElem_push_lt i.isLt]

@[simp] theorem extendZero_get_last {n : ℕ} (c : Vector ℚ n) :
    (extendZero c)[(Fin.last n).val] = 0 := by
  simp only [extendZero, Fin.val_last, Vector.getElem_push_eq]

theorem vectorFunction_extendZero_ne_zero {n : ℕ} (c : Vector ℚ n)
    (hc : vectorFunction c ≠ 0) : vectorFunction (extendZero c) ≠ 0 := by
  intro hz
  apply hc
  funext i
  have h := congrFun hz i.castSucc
  simpa only [vectorFunction, extendZero_get_castSucc, Pi.zero_apply] using h

/-- Appending zero removes the last summand of every row product. -/
theorem mulVec_extendZero {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℚ)
    (c : Vector ℚ n) :
    A.mulVec (vectorFunction (extendZero c)) =
      (A.submatrix id Fin.castSucc).mulVec (vectorFunction c) := by
  funext j
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, vectorFunction,
    extendZero_get_castSucc, extendZero_get_last, mul_zero, add_zero, Matrix.submatrix,
    Matrix.of_apply, id_eq]

/-- A nonzero kernel vector rules out linear independence of the columns. -/
theorem IsWitness.not_linearIndependent {m n : ℕ} {A : MatrixData m n}
    {c : Vector ℚ n} (hc : IsWitness A c) :
    ¬ LinearIndependent ℚ (fun i : Fin n => fun j : Fin m => A[j.val][i.val]) := by
  intro hind
  have hinj : Function.Injective (dataMatrix A).mulVec :=
    Matrix.mulVec_injective_iff.mpr hind
  exact hc.1 (hinj (hc.2.trans (Matrix.mulVec_zero _).symm))

/-- A witness contains at least one explicitly nonzero coefficient. -/
theorem IsWitness.exists_nonzero_entry {m n : ℕ} {A : MatrixData m n}
    {c : Vector ℚ n} (hc : IsWitness A c) : ∃ i : Fin n, c[i.val] ≠ 0 :=
  Function.ne_iff.mp hc.1

/-- The kernel equation as a linear relation among the original columns. -/
theorem IsWitness.sum_columns_eq_zero {m n : ℕ} {A : MatrixData m n}
    {c : Vector ℚ n} (hc : IsWitness A c) :
    ∑ i : Fin n, c[i.val] • (fun j : Fin m => A[j.val][i.val]) = 0 := by
  funext j
  have h := congrFun hc.2 j
  simpa only [Matrix.mulVec, dotProduct, dataMatrix, vectorFunction,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_comm] using h

/-- Restricting an independent column family preserves independence. -/
theorem independentData_prefixColumns {m n : ℕ} (A : MatrixData m (n + 1))
    (hA : independentData A = true) : independentData (prefixColumns A) = true := by
  apply (independentData_eq_true_iff _).mpr
  have h := ((independentData_eq_true_iff A).mp hA).comp
    Fin.castSucc (Fin.castSucc_injective n)
  simpa only [Function.comp_def, prefixColumns_get] using h

/-- An earlier nonzero relation remains valid after appending a zero coefficient. -/
theorem IsWitness.extendZero {m n : ℕ} {A : MatrixData m (n + 1)}
    {c : Vector ℚ n} (hc : IsWitness (prefixColumns A) c) :
    IsWitness A (extendZero c) := by
  refine ⟨vectorFunction_extendZero_ne_zero c hc.1, ?_⟩
  rw [mulVec_extendZero, ← dataMatrix_prefixColumns]
  exact hc.2

/-- Extract a nonzero kernel vector, or return `none` for independent columns.
Every recursive call has one fewer column; all intermediate matrices and
coefficient vectors are stored data. -/
def kernel {m : ℕ} : {n : ℕ} → MatrixData m n → Option (Vector ℚ n)
  | 0, _ => none
  | _n + 1, A =>
      let previous := prefixColumns A
      match kernel previous with
      | some c => some (extendZero c)
      | none => if independentData A then none else some (dependentExtensionVector A)

/-- The recursive search returns no vector exactly on the already verified
independence branch. This theorem does not assume correctness of a candidate. -/
theorem kernel_eq_none_iff_independentData {m n : ℕ} (A : MatrixData m n) :
    kernel A = none ↔ independentData A = true := by
  induction n with
  | zero =>
      constructor
      · intro _
        exact (independentData_eq_true_iff A).mpr linearIndependent_empty_type
      · intro _
        rfl
  | succ n ih =>
      cases hp : kernel (prefixColumns A) with
      | none =>
          simp only [kernel, hp]
          cases ha : independentData A <;> simp
      | some c =>
          have hnpre : independentData (prefixColumns A) ≠ true := by
            intro hpre
            have hh := (ih (prefixColumns A)).mpr hpre
            rw [hp] at hh
            cases hh
          have hn : independentData A ≠ true :=
            fun hA => hnpre (independentData_prefixColumns A hA)
          simp only [kernel, hp]
          exact iff_of_false (by intro h; cases h) hn

/-- Exact completeness in mathematical terms. -/
theorem kernel_eq_none_iff {m n : ℕ} (A : MatrixData m n) :
    kernel A = none ↔
      LinearIndependent ℚ (fun i : Fin n => fun j : Fin m => A[j.val][i.val]) :=
  (kernel_eq_none_iff_independentData A).trans (independentData_eq_true_iff A)

theorem kernel_isSome_iff {m n : ℕ} (A : MatrixData m n) :
    (kernel A).isSome = true ↔
      ¬ LinearIndependent ℚ (fun i : Fin n => fun j : Fin m => A[j.val][i.val]) := by
  constructor
  · intro hs hind
    have hn := (kernel_eq_none_iff A).mpr hind
    simp only [hn, Option.isSome_none, Bool.false_eq_true] at hs
  · intro hind
    cases hk : kernel A with
    | none => exact False.elim (hind ((kernel_eq_none_iff A).mp hk))
    | some c => rfl

/-- Every actual returned coefficient vector is a genuine nonzero kernel
witness. The statement has no unverified rank or independence hypotheses. -/
theorem kernel_eq_some_sound {m n : ℕ} (A : MatrixData m n) (c : Vector ℚ n)
    (hk : kernel A = some c) : IsWitness A c := by
  induction n with
  | zero => simp only [kernel] at hk; cases hk
  | succ n ih =>
      cases hp : kernel (prefixColumns A) with
      | some d =>
          have heq : extendZero d = c := by
            simpa only [kernel, hp, Option.some.injEq] using hk
          subst c
          exact (ih (prefixColumns A) d hp).extendZero
      | none =>
          have hpre := (kernel_eq_none_iff_independentData (prefixColumns A)).mp hp
          by_cases hA : independentData A = true
          · simp only [kernel, hp, hA, ite_true] at hk
            cases hk
          · have hdep : independentData A = false := Bool.eq_false_iff.mpr hA
            have heq : dependentExtensionVector A = c := by
              simpa only [kernel, hp, hdep, Bool.false_eq_true, ite_false,
                Option.some.injEq] using hk
            subst c
            exact ⟨dependentExtensionVector_ne_zero A,
              dependentExtensionVector_mulVec_eq_zero A hpre hdep⟩

theorem kernel_eq_some_nonzero {m n : ℕ} (A : MatrixData m n) (c : Vector ℚ n)
    (hk : kernel A = some c) : vectorFunction c ≠ 0 :=
  (kernel_eq_some_sound A c hk).1

theorem kernel_eq_some_mulVec {m n : ℕ} (A : MatrixData m n) (c : Vector ℚ n)
    (hk : kernel A = some c) : (dataMatrix A).mulVec (vectorFunction c) = 0 :=
  (kernel_eq_some_sound A c hk).2

theorem kernel_eq_some_exists_nonzero_entry {m n : ℕ}
    (A : MatrixData m n) (c : Vector ℚ n) (hk : kernel A = some c) :
    ∃ i : Fin n, c[i.val] ≠ 0 :=
  (kernel_eq_some_sound A c hk).exists_nonzero_entry

theorem kernel_eq_some_sum_columns {m n : ℕ}
    (A : MatrixData m n) (c : Vector ℚ n) (hk : kernel A = some c) :
    ∑ i : Fin n, c[i.val] • (fun j : Fin m => A[j.val][i.val]) = 0 :=
  (kernel_eq_some_sound A c hk).sum_columns_eq_zero

/-- Completeness supplies a checked witness for every dependent finite family. -/
theorem exists_kernel_of_not_linearIndependent {m n : ℕ} (A : MatrixData m n)
    (hdep : ¬ LinearIndependent ℚ
      (fun i : Fin n => fun j : Fin m => A[j.val][i.val])) :
    ∃ c : Vector ℚ n, kernel A = some c ∧ IsWitness A c := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((kernel_isSome_iff A).mpr hdep)
  exact ⟨c, hc, kernel_eq_some_sound A c hc⟩

end Closure.RationalKernelExtraction
