module

public import Closure.ExecutableRationalLinearAlgebra
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

/-!
# An explicit relation at the first dependent column

When the first n columns are independent and the next column is dependent,
the last column has unique coordinates in their span. We compute those
coordinates by Cramer's rule for the invertible rational Gram matrix, and
return their negatives followed by one. All runtime matrices are stored data.
-/

namespace Closure.RationalCramerRelation

open Closure.ExecutableRationalLinearAlgebra
open scoped BigOperators Matrix

/-- The first n columns, stored independently of the input table. -/
@[noinline] def prefixColumns {m n : ℕ} (A : MatrixData m (n + 1)) : MatrixData m n :=
  Vector.ofFn (fun j : Fin m => Vector.ofFn (fun i : Fin n => A[j.val][i.castSucc.val]))

/-- The last input column as finite stored data. -/
@[noinline] def lastColumn {m n : ℕ} (A : MatrixData m (n + 1)) : Vector ℚ m :=
  Vector.ofFn (fun j : Fin m => A[j.val][n])

@[simp] theorem prefixColumns_get {m n : ℕ} (A : MatrixData m (n + 1))
    (j : Fin m) (i : Fin n) :
    (prefixColumns A)[j.val][i.val] = A[j.val][i.castSucc.val] := by
  simp [prefixColumns]

@[simp] theorem lastColumn_get {m n : ℕ} (A : MatrixData m (n + 1)) (j : Fin m) :
    (lastColumn A)[j.val] = A[j.val][n] := by
  simp [lastColumn]

@[simp] theorem dataMatrix_prefixColumns {m n : ℕ} (A : MatrixData m (n + 1)) :
    dataMatrix (prefixColumns A) = (dataMatrix A).submatrix id Fin.castSucc := by
  ext j i
  simp [dataMatrix, prefixColumns, Matrix.submatrix]

theorem prefixColumns_col {m n : ℕ} (A : MatrixData m (n + 1)) :
    (dataMatrix (prefixColumns A)).col = Fin.init (dataMatrix A).col := by
  ext i j
  simp [dataMatrix, prefixColumns, Matrix.col, Fin.init]

theorem lastColumn_eq {m n : ℕ} (A : MatrixData m (n + 1)) :
    (fun j : Fin m => (lastColumn A)[j.val]) = (dataMatrix A).col (Fin.last n) := by
  ext j
  simp [dataMatrix, lastColumn, Matrix.col]

/-- Replace a column of a stored square matrix, keeping all entries materialized. -/
@[noinline] def replaceColumn {n : ℕ} (G : MatrixData n n) (i : Fin n)
    (b : Vector ℚ n) : MatrixData n n :=
  Vector.ofFn (fun j : Fin n => Vector.ofFn (fun k : Fin n =>
    if k = i then b[j.val] else G[j.val][k.val]))

/-- Right-hand side Bᵀw of the normal equations. -/
@[noinline] def gramRightSide {m n : ℕ} (B : MatrixData m n) (w : Vector ℚ m) : Vector ℚ n :=
  Vector.ofFn (fun i : Fin n => ∑ j : Fin m, B[j.val][i.val] * w[j.val])

/-- Cramer's formula. The table, right-hand side, and common denominator are
computed once, before the vector of coordinates is constructed. -/
@[noinline] def gramCoordinates {m n : ℕ} (B : MatrixData m n) (w : Vector ℚ m) : Vector ℚ n :=
  let G := gramData B
  let b := gramRightSide B w
  let d := determinantData G
  Vector.ofFn (fun i : Fin n => determinantData (replaceColumn G i b) / d)

/-- A normalized candidate relation: the last coefficient is one. -/
@[noinline] def dependentExtensionVector {m n : ℕ} (A : MatrixData m (n + 1)) : Vector ℚ (n + 1) :=
  let c := gramCoordinates (prefixColumns A) (lastColumn A)
  (c.map (fun x => -x)).push 1

@[simp] theorem dependentExtensionVector_castSucc {m n : ℕ}
    (A : MatrixData m (n + 1)) (i : Fin n) :
    (dependentExtensionVector A)[i.castSucc.val] =
      -(gramCoordinates (prefixColumns A) (lastColumn A))[i.val] := by
  simp [dependentExtensionVector, i.isLt]

@[simp] theorem dependentExtensionVector_last {m n : ℕ} (A : MatrixData m (n + 1)) :
    (dependentExtensionVector A)[n] = 1 := by
  simp [dependentExtensionVector]

/-- The normalized candidate is nonzero even before its correctness hypotheses
are checked; the hypotheses are needed for the kernel equation. -/
theorem dependentExtensionVector_ne_zero {m n : ℕ} (A : MatrixData m (n + 1)) :
    (fun i : Fin (n + 1) => (dependentExtensionVector A)[i.val]) ≠ 0 := by
  intro h
  have hl := congrFun h (Fin.last n)
  simp at hl

@[simp] theorem dataMatrix_replaceColumn {n : ℕ} (G : MatrixData n n)
    (i : Fin n) (b : Vector ℚ n) :
    dataMatrix (replaceColumn G i b) =
      (dataMatrix G).updateCol i (fun j => b[j.val]) := by
  ext j k
  simp [dataMatrix, replaceColumn, Matrix.updateCol_apply]

theorem gramRightSide_eq {m n : ℕ} (B : MatrixData m n) (w : Vector ℚ m) :
    (fun i : Fin n => (gramRightSide B w)[i.val]) =
      (dataMatrix B).transpose *ᵥ (fun j => w[j.val]) := by
  ext i
  simp [gramRightSide, dataMatrix, Matrix.mulVec, dotProduct]

theorem gramCoordinates_get {m n : ℕ} (B : MatrixData m n) (w : Vector ℚ m) (i : Fin n) :
    (gramCoordinates B w)[i.val] =
      Matrix.cramer ((dataMatrix B).transpose * dataMatrix B)
        ((dataMatrix B).transpose *ᵥ (fun j => w[j.val])) i /
      ((dataMatrix B).transpose * dataMatrix B).det := by
  simp only [gramCoordinates, Vector.getElem_ofFn, determinantData_eq,
    dataMatrix_replaceColumn, dataMatrix_gramData, gramRightSide_eq, Matrix.cramer_apply]

/-- Cramer's determinant ratios recover any solution when the square matrix has nonzero determinant. -/
theorem squareCramer_solution {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (b c : Fin n → ℚ) (hG : G.det ≠ 0) (hc : G *ᵥ c = b) (i : Fin n) :
    Matrix.cramer G b i / G.det = c i := by
  have hc' : Matrix.cramer G b = G.det • c := by
    rw [← hc, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [congrFun hc' i]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_div_cancel_left₀ (c i) hG

/-- Independent columns make the Gram matrix invertible; the computed coordinates recover any exact representation of w. -/
theorem gramCoordinates_eq_solution {m n : ℕ} (B : MatrixData m n) (w : Vector ℚ m)
    (c : Fin n → ℚ)
    (hind : LinearIndependent ℚ (dataMatrix B).col)
    (hc : (dataMatrix B) *ᵥ c = (fun j => w[j.val])) :
    (fun i : Fin n => (gramCoordinates B w)[i.val]) = c := by
  have hG : ((dataMatrix B).transpose * dataMatrix B).det ≠ 0 :=
    (transpose_mul_self_det_ne_zero_iff (dataMatrix B)).mpr hind
  have heq : ((dataMatrix B).transpose * dataMatrix B) *ᵥ c =
      (dataMatrix B).transpose *ᵥ (fun j => w[j.val]) := by
    rw [← Matrix.mulVec_mulVec, hc]
  ext i
  rw [gramCoordinates_get]
  exact squareCramer_solution _ _ c hG heq i

/-- If w lies in the column span, the computed coordinates solve Bc=w exactly. -/
theorem gramCoordinates_mulVec_of_mem_span {m n : ℕ}
    (B : MatrixData m n) (w : Vector ℚ m)
    (hind : LinearIndependent ℚ (dataMatrix B).col)
    (hw : (fun j : Fin m => w[j.val]) ∈
      Submodule.span ℚ (Set.range (dataMatrix B).col)) :
    (dataMatrix B) *ᵥ (fun i : Fin n => (gramCoordinates B w)[i.val]) =
      (fun j : Fin m => w[j.val]) := by
  rw [← Matrix.range_mulVecLin] at hw
  obtain ⟨c, hc⟩ := hw
  have hc' : (dataMatrix B) *ᵥ c = (fun j => w[j.val]) := hc
  rw [gramCoordinates_eq_solution B w c hind hc']
  exact hc'

/-- Failure of independence at the next column forces that column into the span of the independent prefix. -/
theorem lastColumn_mem_span {m n : ℕ} (A : MatrixData m (n + 1))
    (hpre : LinearIndependent ℚ (dataMatrix (prefixColumns A)).col)
    (hdep : ¬ LinearIndependent ℚ (dataMatrix A).col) :
    (fun j : Fin m => (lastColumn A)[j.val]) ∈
      Submodule.span ℚ (Set.range (dataMatrix (prefixColumns A)).col) := by
  rw [lastColumn_eq, prefixColumns_col]
  by_contra hnot
  apply hdep
  apply linearIndependent_finSucc'.mpr
  exact ⟨by simpa only [prefixColumns_col] using hpre, hnot⟩

/-- The normalized computed vector is a relation under the mathematical independence and dependence assumptions. -/
theorem dependentExtensionVector_mulVec_of_dependent {m n : ℕ}
    (A : MatrixData m (n + 1))
    (hpre : LinearIndependent ℚ (dataMatrix (prefixColumns A)).col)
    (hdep : ¬ LinearIndependent ℚ (dataMatrix A).col) :
    (dataMatrix A) *ᵥ (fun i : Fin (n + 1) => (dependentExtensionVector A)[i.val]) = 0 := by
  have hc := gramCoordinates_mulVec_of_mem_span (prefixColumns A) (lastColumn A)
    hpre (lastColumn_mem_span A hpre hdep)
  ext j
  have hj := congrFun hc j
  change (∑ i : Fin n, (prefixColumns A)[j.val][i.val] *
    (gramCoordinates (prefixColumns A) (lastColumn A))[i.val]) = (lastColumn A)[j.val] at hj
  simp only [prefixColumns_get, lastColumn_get] at hj
  change (∑ i : Fin (n + 1), A[j.val][i.val] * (dependentExtensionVector A)[i.val]) = 0
  rw [Fin.sum_univ_castSucc]
  simp only [dependentExtensionVector_castSucc, Fin.val_last,
    dependentExtensionVector_last, mul_one, mul_neg, Finset.sum_neg_distrib]
  rw [hj]
  exact neg_add_cancel _

/-- Executable Boolean hypotheses suffice for the exact kernel equation. -/
theorem dependentExtensionVector_mulVec_eq_zero {m n : ℕ}
    (A : MatrixData m (n + 1))
    (hpre : independentData (prefixColumns A) = true)
    (hdep : independentData A = false) :
    (dataMatrix A) *ᵥ (fun i : Fin (n + 1) => (dependentExtensionVector A)[i.val]) = 0 := by
  apply dependentExtensionVector_mulVec_of_dependent A
  · exact (independentData_eq_true_iff _).mp hpre
  · exact (independentData_eq_false_iff _).mp hdep

end Closure.RationalCramerRelation
