module

public import Closure.ExecutablePolynomial
public import Closure.RationalOrbitWindows
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# An executable coefficient matrix for a finite rational family

The denominator is formed from the actual input fractions. No finite-orbit
hypothesis or previously constructed rational window is used. Each numerator
is multiplied by all other denominators, and all its coefficients are retained
below a computed common degree bound. The matrix columns are linearly
independent exactly when the original rational functions are.

All data-producing functions are executable. The data-valued builder stores
the matrix in nested vectors; the functional interface expresses its semantics.
The empty family and zero numerators are allowed; only the denominators must
be nonzero for the semantic equivalence.
-/

namespace Closure.RationalPrefixMatrix

open Polynomial
open Closure.RationalInfinityInput (FractionData)

/-- Multiply a finite polynomial list using executable coefficient arithmetic. -/
def polynomialProduct : List ℚ[X] → ℚ[X]
  | [] => ExecutablePolynomial.one
  | p :: ps => ExecutablePolynomial.mul p (polynomialProduct ps)

/-- A common denominator from all raw input denominators, without reduction. -/
def commonDenominator {n : ℕ} (f : Fin n → FractionData) : ℚ[X] :=
  polynomialProduct (List.ofFn (fun i => (f i).denominator))

/-- Product of all denominators except the denominator at position `i`. -/
def denominatorExcept {n : ℕ} (f : Fin n → FractionData) (i : Fin n) : ℚ[X] :=
  polynomialProduct (List.ofFn
    (fun j => if j = i then ExecutablePolynomial.one else (f j).denominator))

/-- Numerator of the `i`-th fraction after passing to the common denominator. -/
def clearedNumerator {n : ℕ} (f : Fin n → FractionData) (i : Fin n) : ℚ[X] :=
  ExecutablePolynomial.mul (f i).numerator (denominatorExcept f i)

/-- Materialize all cleared numerators in their original column order. -/
def clearedNumerators {n : ℕ} (f : Fin n → FractionData) : List ℚ[X] :=
  List.ofFn (clearedNumerator f)

/-- Maximum natural degree, with value zero for the empty list. -/
def maximumDegree : List ℚ[X] → ℕ
  | [] => 0
  | p :: ps => max p.natDegree (maximumDegree ps)

/-- Enough coefficient rows for every cleared numerator, including constants. -/
def rowCount {n : ℕ} (f : Fin n → FractionData) : ℕ :=
  maximumDegree (clearedNumerators f) + 1

/-- A functional coefficient-matrix interface. For execution, use the explicit
data returned by `coefficientMatrixData` below: a compiled function view alone
need not retain intermediate computations between entry lookups. -/
def coefficientMatrix {n : ℕ} (f : Fin n → FractionData) :
    Matrix (Fin (rowCount f)) (Fin n) ℚ :=
  let ps := clearedNumerators f
  let rows := (List.range (maximumDegree ps + 1)).map
    (fun j => ps.map (fun p => p.coeff j))
  fun j i => (rows.getD j.val []).getD i.val 0

/-- Build an actual array-backed matrix value. Cleared numerators are computed
once inside this data-producing call, and all matrix entries are stored before
the result is returned. A caller can bind this value once and read its entries
without rebuilding the polynomial family. -/
def coefficientMatrixData {n : ℕ} (f : Fin n → FractionData) :
    Vector (Vector ℚ n) (rowCount f) :=
  let ps := clearedNumerators f
  Vector.ofFn (fun j : Fin (maximumDegree ps + 1) =>
    Vector.ofFn (fun i : Fin n =>
      (ps.getD i.val ExecutablePolynomial.zero).coeff j.val))

@[simp] theorem polynomialProduct_eq (ps : List ℚ[X]) :
    polynomialProduct ps = ps.prod := by
  induction ps with
  | nil => simp [polynomialProduct]
  | cons p ps ih => simp [polynomialProduct, ih]

theorem commonDenominator_eq {n : ℕ} (f : Fin n → FractionData) :
    commonDenominator f = ∏ i, (f i).denominator := by
  simp only [commonDenominator, polynomialProduct_eq, List.prod_ofFn]

theorem denominatorExcept_eq {n : ℕ} (f : Fin n → FractionData) (i : Fin n) :
    denominatorExcept f i = ∏ j : Fin n, if j = i then 1 else (f j).denominator := by
  simp only [denominatorExcept, polynomialProduct_eq, List.prod_ofFn,
    ExecutablePolynomial.one_eq]

/-- The common denominator factors exactly at each input position. -/
theorem commonDenominator_factorization {n : ℕ} (f : Fin n → FractionData)
    (i : Fin n) :
    commonDenominator f = (f i).denominator * denominatorExcept f i := by
  rw [commonDenominator_eq, denominatorExcept_eq]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (f j).denominator)
    (Finset.mem_univ i)]
  congr 1
  rw [← Finset.prod_erase Finset.univ
    (f := fun j : Fin n => if j = i then (1 : ℚ[X]) else (f j).denominator)
    (a := i) (ite_eq_left rfl)]
  apply Finset.prod_congr rfl
  intro j hj
  simp only [ite_eq_right (Finset.mem_erase.mp hj).1]

theorem commonDenominator_ne_zero {n : ℕ} (f : Fin n → FractionData)
    (hf : ∀ i, (f i).Valid) : commonDenominator f ≠ 0 := by
  rw [commonDenominator_eq]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hf i)

theorem denominatorExcept_ne_zero {n : ℕ} (f : Fin n → FractionData)
    (hf : ∀ i, (f i).Valid) (i : Fin n) : denominatorExcept f i ≠ 0 := by
  have h := commonDenominator_ne_zero f hf
  rw [commonDenominator_factorization f i] at h
  exact (mul_ne_zero_iff.mp h).2

@[simp] theorem clearedNumerator_eq {n : ℕ} (f : Fin n → FractionData) (i : Fin n) :
    clearedNumerator f i = (f i).numerator * denominatorExcept f i :=
  ExecutablePolynomial.mul_eq _ _

theorem natDegree_le_maximumDegree (ps : List ℚ[X]) (p : ℚ[X]) (hp : p ∈ ps) :
    p.natDegree ≤ maximumDegree ps := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
      rcases List.mem_cons.mp hp with hp | hp
      · subst p
        exact le_max_left _ _
      · exact (ih hp).trans (le_max_right _ _)

theorem clearedNumerator_natDegree_lt {n : ℕ} (f : Fin n → FractionData) (i : Fin n) :
    (clearedNumerator f i).natDegree < rowCount f := by
  apply Nat.lt_succ_of_le
  exact natDegree_le_maximumDegree _ _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

theorem rowCount_pos {n : ℕ} (f : Fin n → FractionData) : 0 < rowCount f :=
  Nat.zero_lt_succ _

@[simp] theorem coefficientMatrix_apply {n : ℕ} (f : Fin n → FractionData)
    (j : Fin (rowCount f)) (i : Fin n) :
    coefficientMatrix f j i = (clearedNumerator f i).coeff j.val := by
  have hj : j.val < maximumDegree (clearedNumerators f) + 1 := j.isLt
  simp only [coefficientMatrix, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
  simp only [clearedNumerators, List.getElem?_ofFn, i.isLt, dite_eq_left,
    Option.map_some, Option.getD_some]

/-- Every stored entry is exactly the corresponding mathematical coefficient. -/
@[simp] theorem coefficientMatrixData_get {n : ℕ} (f : Fin n → FractionData)
    (j : Fin (rowCount f)) (i : Fin n) :
    (coefficientMatrixData f)[j.val][i.val] = coefficientMatrix f j i := by
  rw [coefficientMatrix_apply]
  change (Vector.ofFn (fun k : Fin (rowCount f) => Vector.ofFn (fun l : Fin n =>
      ((clearedNumerators f).getD l.val ExecutablePolynomial.zero).coeff k.val)))[j.val][i.val] = _
  rw [Vector.getElem_ofFn j.isLt, Vector.getElem_ofFn i.isLt]
  simp only [clearedNumerators, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, i.isLt, dite_eq_left, Option.getD_some]

noncomputable section

local instance ratFuncRationalAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

/-- Clearing the actual denominators preserves the represented rational value. -/
theorem quotient_clearedNumerator {n : ℕ} (f : Fin n → FractionData)
    (hf : ∀ i, (f i).Valid) (i : Fin n) :
    RationalWindows.quotientLinearMap (commonDenominator f) (clearedNumerator f i) =
      (f i).value := by
  rw [RationalWindows.quotientLinearMap_apply, clearedNumerator_eq,
    commonDenominator_factorization f i, map_mul, map_mul]
  exact mul_div_mul_right _ _
    (RatFunc.algebraMap_ne_zero (denominatorExcept_ne_zero f hf i))

/-- The embedded cleared numerator is the original fraction times one common
nonzero multiplier. -/
theorem embed_clearedNumerator {n : ℕ} (f : Fin n → FractionData)
    (hf : ∀ i, (f i).Valid) (i : Fin n) :
    algebraMap ℚ[X] (RatFunc ℚ) (clearedNumerator f i) =
      algebraMap ℚ[X] (RatFunc ℚ) (commonDenominator f) * (f i).value := by
  have h := quotient_clearedNumerator f hf i
  rw [RationalWindows.quotientLinearMap_apply] at h
  simpa only [mul_comm] using
    (div_eq_iff (RatFunc.algebraMap_ne_zero (commonDenominator_ne_zero f hf))).mp h

theorem clearedNumerator_linearIndependent_iff {n : ℕ} (f : Fin n → FractionData)
    (hf : ∀ i, (f i).Valid) :
    LinearIndependent ℚ (clearedNumerator f) ↔
      LinearIndependent ℚ (fun i => (f i).value) := by
  have h := (RationalWindows.quotientLinearMap (commonDenominator f)).linearIndependent_iff
    (v := clearedNumerator f)
    (LinearMap.ker_eq_bot.mpr (RationalWindows.quotientLinearMap_injective _
      (commonDenominator_ne_zero f hf)))
  simpa only [Function.comp_def, quotient_clearedNumerator f hf] using h.symm

/-- Truncation above a proved degree bound preserves all linear relations. -/
theorem coefficientFamily_linearIndependent_iff {ι : Type*}
    (p : ι → ℚ[X]) (N : ℕ) (hp : ∀ i, (p i).natDegree < N) :
    LinearIndependent ℚ (fun i => fun j : Fin N => (p i).coeff j.val) ↔
      LinearIndependent ℚ p := by
  let v : ι → Polynomial.degreeLT ℚ N := fun i =>
    ⟨p i, Polynomial.mem_degreeLT.mpr
      (lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr (hp i)))⟩
  have hc := (Polynomial.degreeLTEquiv ℚ N).toLinearMap.linearIndependent_iff
    (v := v) (LinearMap.ker_eq_bot.mpr (Polynomial.degreeLTEquiv ℚ N).injective)
  have hs := (Polynomial.degreeLT ℚ N).subtype.linearIndependent_iff
    (v := v) (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  exact hc.trans hs.symm

/-- Exact semantic bridge from the executable finite matrix to the original
rational functions; no orbit or global-window hypothesis is present. -/
theorem matrix_linearIndependent_iff {n : ℕ} (f : Fin n → FractionData)
    (hf : ∀ i, (f i).Valid) :
    LinearIndependent ℚ (fun i => fun j => coefficientMatrix f j i) ↔
      LinearIndependent ℚ (fun i => (f i).value) := by
  simp only [coefficientMatrix_apply]
  exact (coefficientFamily_linearIndependent_iff (clearedNumerator f) (rowCount f)
    (clearedNumerator_natDegree_lt f)).trans (clearedNumerator_linearIndependent_iff f hf)

end
end Closure.RationalPrefixMatrix
