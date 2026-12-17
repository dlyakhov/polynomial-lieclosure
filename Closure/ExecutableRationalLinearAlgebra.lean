module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Nonsingular

@[expose] public section

/-!
# Executable exact dependence tests for rational column vectors

The computational path stores matrices as nested vectors. In particular, a
cached matrix is data, not a function returning entries: this prevents function
eta-expansion from rebuilding the table on every coefficient lookup.

The Gram matrix is formed once over the ordered field of rational numbers.
Its determinant uses structural recursion on the size, with a short circuit
for zero first-row entries and data-valued minors. This is a terminating
reference implementation; no polynomial-time complexity claim is made.
-/

namespace Closure.ExecutableRationalLinearAlgebra

open scoped BigOperators Matrix

/-- Rows of an exact rational matrix, stored as array-backed vectors. -/
abbrev MatrixData (m n : ℕ) := Vector (Vector ℚ n) m

/-- The mathematical matrix represented by stored entries. -/
def dataMatrix {m n : ℕ} (A : MatrixData m n) : Matrix (Fin m) (Fin n) ℚ :=
  fun i j => A[i.val][j.val]

/-- Materialize a function-valued matrix as actual finite data. -/
@[noinline] def materializeData {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : MatrixData m n :=
  Vector.ofFn (fun i : Fin m => Vector.ofFn (fun j : Fin n => A i j))

@[simp] theorem dataMatrix_materializeData {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    dataMatrix (materializeData A) = A := by
  ext i j
  simp [dataMatrix, materializeData]

@[simp] theorem materializeData_dataMatrix {m n : ℕ} (A : MatrixData m n) :
    materializeData (dataMatrix A) = A := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp [materializeData, dataMatrix]

/-- A mathematical view of the materialized matrix. Runtime callers that keep
an explicit cache should retain `materializeData A` itself. -/
def materialize {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℚ :=
  dataMatrix (materializeData A)

@[simp] theorem materialize_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    materialize A = A := dataMatrix_materializeData A

/-- Compute and store the Gram matrix once from already stored input entries. -/
@[noinline] def gramData {m n : ℕ} (A : MatrixData m n) : MatrixData n n :=
  Vector.ofFn (fun i : Fin n => Vector.ofFn (fun j : Fin n =>
    ∑ k : Fin m, A[k.val][i.val] * A[k.val][j.val]))

@[simp] theorem dataMatrix_gramData {m n : ℕ} (A : MatrixData m n) :
    dataMatrix (gramData A) = (dataMatrix A).transpose * dataMatrix A := by
  ext i j
  simp [dataMatrix, gramData, Matrix.mul_apply]

/-- Mathematical view of the exact Gram matrix. The Boolean checker uses
`gramData` directly and does not repeatedly evaluate this view. -/
def gram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  dataMatrix (gramData (materializeData A))

@[simp] theorem gram_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    gram A = A.transpose * A := by
  exact (dataMatrix_gramData (materializeData A)).trans
    (congrArg (fun B : Matrix (Fin m) (Fin n) ℚ => B.transpose * B)
      (dataMatrix_materializeData A))

/-- Delete the first row and the specified column, retaining a data-valued minor. -/
@[noinline] def minorData {n : ℕ} (A : MatrixData (n + 1) (n + 1))
    (j : Fin (n + 1)) : MatrixData n n :=
  Vector.ofFn (fun i : Fin n => Vector.ofFn (fun k : Fin n =>
    A[i.succ.val][(j.succAbove k).val]))

@[simp] theorem dataMatrix_minorData {n : ℕ} (A : MatrixData (n + 1) (n + 1))
    (j : Fin (n + 1)) :
    dataMatrix (minorData A j) = (dataMatrix A).submatrix Fin.succ j.succAbove := by
  ext i k
  simp [dataMatrix, minorData, Matrix.submatrix]

/-- Finite Laplace expansion on stored matrices. Every recursive call has a
strictly smaller matrix size; entries are read directly from stored vectors. -/
def determinantData : {n : ℕ} → MatrixData n n → ℚ
  | 0, _ => 1
  | n + 1, A => ∑ j : Fin (n + 1),
      if A[0][j.val] = 0 then 0 else
        (-1) ^ (j : ℕ) * A[0][j.val] * determinantData (minorData A j)

@[simp] theorem determinantData_eq {n : ℕ} (A : MatrixData n n) :
    determinantData A = Matrix.det (dataMatrix A) := by
  induction n with
  | zero => simp [determinantData, Matrix.det_isEmpty]
  | succ n ih =>
      rw [determinantData, Matrix.det_succ_row_zero]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : A[0][j.val] = 0
      · simp [hj, dataMatrix]
      · simp only [hj, ite_false, ih, dataMatrix_minorData, dataMatrix, Fin.val_zero, Nat.cast_one]

/-- Determinant entry point for a function-valued matrix: materialize once,
then run the complete recursive calculation on data. -/
def determinant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : ℚ :=
  determinantData (materializeData A)

/-- The executable determinant agrees with the mathematical determinant. -/
@[simp] theorem determinant_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    determinant A = Matrix.det A := by
  simp only [determinant, determinantData_eq, dataMatrix_materializeData]

/-- Check independence from already materialized entries, storing the Gram
matrix once before the recursive determinant evaluation. -/
def independentData {m n : ℕ} (A : MatrixData m n) : Bool :=
  decide (determinantData (gramData A) ≠ 0)

/-- A Boolean independence test using exact rational arithmetic. -/
def independent {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : Bool :=
  independentData (materializeData A)

/-- Positivity over the rationals identifies the kernels of the Gram matrix
and the original matrix. -/
theorem transpose_mul_self_det_ne_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    (A.transpose * A).det ≠ 0 ↔ LinearIndependent ℚ (fun i => fun j => A j i) := by
  change (A.transpose * A).det ≠ 0 ↔ LinearIndependent ℚ A.col
  rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_col_iff,
    ← Matrix.mulVec_injective_iff, ← Matrix.mulVec_injective_iff]
  change Function.Injective ((A.transpose * A).mulVecLin) ↔ Function.Injective A.mulVecLin
  rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot,
    Matrix.ker_mulVecLin_transpose_mul_self]

theorem gram_det_ne_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    (gram A).det ≠ 0 ↔ LinearIndependent ℚ (fun i => fun j => A j i) := by
  rw [gram_eq]
  exact transpose_mul_self_det_ne_zero_iff A

/-- Correctness of the actual data-valued computational path. -/
theorem independentData_eq_true_iff {m n : ℕ} (A : MatrixData m n) :
    independentData A = true ↔
      LinearIndependent ℚ (fun i : Fin n => fun j : Fin m => A[j.val][i.val]) := by
  simp only [independentData, decide_eq_true_eq, determinantData_eq, dataMatrix_gramData]
  exact transpose_mul_self_det_ne_zero_iff (dataMatrix A)

theorem independentData_eq_false_iff {m n : ℕ} (A : MatrixData m n) :
    independentData A = false ↔
      ¬ LinearIndependent ℚ (fun i : Fin n => fun j : Fin m => A[j.val][i.val]) :=
  Bool.eq_false_iff.trans (not_congr (independentData_eq_true_iff A))

/-- Data-valued and function-valued input APIs return exactly the same result. -/
theorem independentData_eq_independent {m n : ℕ} (A : MatrixData m n) :
    independentData A = independent (dataMatrix A) := by
  simp only [independent, materializeData_dataMatrix]

/-- Complete correctness, including rectangular and empty matrices. -/
theorem independent_eq_true_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    independent A = true ↔ LinearIndependent ℚ (fun i => fun j => A j i) := by
  rw [independent, independentData_eq_true_iff]
  simp only [materializeData, Vector.getElem_ofFn]

/-- A false result proves dependence of the rational columns. -/
theorem independent_eq_false_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    independent A = false ↔ ¬ LinearIndependent ℚ (fun i => fun j => A j i) :=
  Bool.eq_false_iff.trans (not_congr (independent_eq_true_iff A))

end Closure.ExecutableRationalLinearAlgebra
