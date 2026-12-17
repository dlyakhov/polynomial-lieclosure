module

public import Closure.TriangularPolynomialSolver
public import Closure.ExecutableRationalLinearAlgebra
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Exact executable independence of triangular polynomial fields

All three polynomial components `(p,a,b)` are stored as rational coefficient
columns. An automatically computed degree bound makes these columns faithful:
an injective linear reconstruction maps them to the actual planar derivations.
The executable decision uses the previously verified rational Gram determinant.
-/

namespace Closure.TriangularFieldIndependence

open Polynomial
open Closure.Generic Closure.TriangularPolynomial
open Closure.TriangularPolynomialSolver (FieldData)
open Closure.ExecutableRationalLinearAlgebra

/-- The three polynomial components in their fixed order `p,a,b`. -/
def components (d : FieldData) : Fin 3 → ℚ[X] := ![d.p, d.a, d.b]

/-- A degree bound for all components of one field. -/
def fieldDegree (d : FieldData) : ℕ :=
  max d.p.natDegree (max d.a.natDegree d.b.natDegree)

/-- Maximum component degree, allowing the empty list. -/
def maximumDegree : List FieldData → ℕ
  | [] => 0
  | d :: ds => max (fieldDegree d) (maximumDegree ds)

/-- Number of coefficients retained for each of the three components. -/
def width (ds : List FieldData) : ℕ := maximumDegree ds + 1

/-- One field as a rational coefficient column of length `3*N`. -/
def column (N : ℕ) (d : FieldData) : Fin (3 * N) → ℚ := fun j =>
  let ij := finProdFinEquiv.symm j
  (components d ij.1).coeff ij.2.val

/-- Materialized coefficients of all the supplied fields. -/
def coefficientMatrixData (ds : List FieldData) : MatrixData (3 * width ds) ds.length :=
  Vector.ofFn (fun i => Vector.ofFn (fun j => column (width ds) ds[j.val] i))

/-- Exact rational arithmetic decides independence of the entire field list. -/
def independent (ds : List FieldData) : Bool := independentData (coefficientMatrixData ds)

@[simp] theorem coefficientMatrixData_get (ds : List FieldData)
    (i : Fin (3 * width ds)) (j : Fin ds.length) :
    (coefficientMatrixData ds)[i.val][j.val] = column (width ds) ds[j.val] i := by
  simp [coefficientMatrixData]

@[simp] theorem column_pair (N : ℕ) (d : FieldData) (i : Fin 3) (j : Fin N) :
    column N d (finProdFinEquiv (i, j)) = (components d i).coeff j.val := by
  simp [column]

theorem component_natDegree_le (d : FieldData) (i : Fin 3) :
    (components d i).natDegree ≤ fieldDegree d := by
  fin_cases i <;> simp [components, fieldDegree]

theorem fieldDegree_le_maximumDegree (ds : List FieldData) (d : FieldData)
    (hd : d ∈ ds) : fieldDegree d ≤ maximumDegree ds := by
  induction ds with
  | nil => simp at hd
  | cons e ds ih =>
      rcases List.mem_cons.mp hd with rfl | hd
      · exact le_max_left _ _
      · exact (ih hd).trans (le_max_right _ _)

theorem component_natDegree_lt_width (ds : List FieldData) (d : FieldData)
    (hd : d ∈ ds) (i : Fin 3) : (components d i).natDegree < width ds := by
  have h := (component_natDegree_le d i).trans (fieldDegree_le_maximumDegree ds d hd)
  exact Nat.lt_succ_of_le h

noncomputable section

/-- Three univariate polynomials determine an actual planar field linearly. -/
def fieldMap : (Fin 3 → ℚ[X]) →ₗ[ℚ] PolyDer ℚ where
  toFun q := field (q 0) (q 1) (q 2)
  map_add' q r := by
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i <;> simp [add_mul]
    ring
  map_smul' c q := by
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i <;> simp [Derivation.smul_apply, Algebra.smul_def]
    ring

@[simp] theorem fieldMap_components (d : FieldData) : fieldMap (components d) = d.value := rfl

/-- Coefficient triples are uniquely determined by their actual derivations. -/
theorem fieldMap_injective : Function.Injective fieldMap := by
  intro q r h
  have hx := congrArg (fun D : PolyDer ℚ => D (MvPolynomial.X (0 : Fin 2))) h
  have hy := congrArg (fun D : PolyDer ℚ => D (MvPolynomial.X (1 : Fin 2))) h
  simp only [fieldMap, LinearMap.coe_mk, AddHom.coe_mk, field_x, field_y] at hx hy
  have ha := congrArg (vertical (1 : ℚ[X])) hy
  have hb := congrArg restrictX hy
  have h0 : q 0 = r 0 := embedX_injective hx
  have h1 : q 1 = r 1 := by
    apply embedX_injective
    simpa [Derivation.leibniz] using ha
  have h2 : q 2 = r 2 := by
    have hy0 : restrictX (MvPolynomial.X (1 : Fin 2)) = 0 := by simp [restrictX]
    simpa only [map_add, map_mul, restrictX_embedX, hy0, mul_zero, zero_add] using hb
  funext i
  fin_cases i <;> assumption

/-- Reconstruct the polynomial represented by a finite coefficient vector. -/
def vectorPolynomial (N : ℕ) : (Fin N → ℚ) →ₗ[ℚ] ℚ[X] :=
  (Polynomial.degreeLT ℚ N).subtype.comp (Polynomial.degreeLTEquiv ℚ N).symm.toLinearMap

theorem vectorPolynomial_injective (N : ℕ) : Function.Injective (vectorPolynomial N) :=
  Subtype.val_injective.comp (Polynomial.degreeLTEquiv ℚ N).symm.injective

theorem vectorPolynomial_coefficients (N : ℕ) (f : ℚ[X]) (hf : f.natDegree < N) :
    vectorPolynomial N (fun j : Fin N => f.coeff j.val) = f := by
  let f' : Polynomial.degreeLT ℚ N := ⟨f, Polynomial.mem_degreeLT.mpr
    (lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hf))⟩
  change ((Polynomial.degreeLTEquiv ℚ N).symm
    ((Polynomial.degreeLTEquiv ℚ N) f') : ℚ[X]) = f
  rw [LinearEquiv.symm_apply_apply]

/-- Recover all three polynomial components from a flattened column. -/
def columnPolynomials (N : ℕ) : (Fin (3 * N) → ℚ) →ₗ[ℚ] (Fin 3 → ℚ[X]) where
  toFun v i := vectorPolynomial N (fun j => v (finProdFinEquiv (i, j)))
  map_add' v w := by
    funext i
    exact map_add (vectorPolynomial N) _ _
  map_smul' c v := by
    funext i
    exact map_smul (vectorPolynomial N) c _

theorem columnPolynomials_injective (N : ℕ) : Function.Injective (columnPolynomials N) := by
  intro v w h
  funext j
  obtain ⟨⟨i, t⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hi := congrFun h i
  exact congrFun (vectorPolynomial_injective N hi) t

theorem columnPolynomials_column (N : ℕ) (d : FieldData)
    (hd : ∀ i, (components d i).natDegree < N) :
    columnPolynomials N (column N d) = components d := by
  funext i
  change vectorPolynomial N (fun j => column N d (finProdFinEquiv (i, j))) = _
  simp only [column_pair]
  exact vectorPolynomial_coefficients N _ (hd i)

/-- The faithful semantic reconstruction used only in the correctness proof. -/
def reconstruct (N : ℕ) : (Fin (3 * N) → ℚ) →ₗ[ℚ] PolyDer ℚ :=
  fieldMap.comp (columnPolynomials N)

theorem reconstruct_injective (N : ℕ) : Function.Injective (reconstruct N) :=
  fieldMap_injective.comp (columnPolynomials_injective N)

theorem reconstruct_column (ds : List FieldData) (d : FieldData) (hd : d ∈ ds) :
    reconstruct (width ds) (column (width ds) d) = d.value := by
  simp only [reconstruct, LinearMap.comp_apply,
    columnPolynomials_column (width ds) d (component_natDegree_lt_width ds d hd),
    fieldMap_components]

/-- Complete correctness for all field lists, including zero and dependent data. -/
theorem independent_eq_true_iff (ds : List FieldData) : independent ds = true ↔
    LinearIndependent ℚ (fun i : Fin ds.length => (ds[i.val]).value) := by
  rw [independent, independentData_eq_true_iff]
  simp only [coefficientMatrixData_get]
  have hi := (reconstruct (width ds)).linearIndependent_iff
    (v := fun i : Fin ds.length => column (width ds) ds[i.val])
    (LinearMap.ker_eq_bot.mpr (reconstruct_injective (width ds)))
  simpa only [Function.comp_def,
    reconstruct_column ds _ (List.getElem_mem _)] using hi.symm

theorem independent_eq_false_iff (ds : List FieldData) : independent ds = false ↔
    ¬ LinearIndependent ℚ (fun i : Fin ds.length => (ds[i.val]).value) :=
  Bool.eq_false_iff.trans (not_congr (independent_eq_true_iff ds))

end
end Closure.TriangularFieldIndependence
