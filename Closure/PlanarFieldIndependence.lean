module

public import Closure.TriangularFieldIndependence
public import Closure.PlanarPolynomialData

@[expose] public section

/-!
# Faithful finite coefficient columns for arbitrary planar polynomial fields

Both coordinate polynomials are retained in full. Rectangular coefficient
bounds come from the actual stored lists, including noncanonical zero tails.
The Boolean test uses exact rational arithmetic and is proved equivalent to
linear independence of the actual polynomial derivations.
-/

namespace Closure.PlanarFieldIndependence

open Polynomial
open Closure.PlanarPolynomial (BivariateData FieldData)
open Closure.ExecutableRationalLinearAlgebra

/-- Stored polynomial coefficient rows of the two coordinate components. -/
def dataComponents (d : FieldData) : Fin 2 → BivariateData := ![d.p, d.q]

/-- Maximum inner degree among all stored coefficient rows. -/
def rowDegree : BivariateData → ℕ
  | [] => 0
  | f :: fs => max f.natDegree (rowDegree fs)

def fieldXDegree (d : FieldData) : ℕ := max (rowDegree d.p) (rowDegree d.q)
def fieldRows (d : FieldData) : ℕ := max d.p.length d.q.length

def maximumXDegree : List FieldData → ℕ
  | [] => 0
  | d :: ds => max (fieldXDegree d) (maximumXDegree ds)

def maximumRows : List FieldData → ℕ
  | [] => 0
  | d :: ds => max (fieldRows d) (maximumRows ds)

def widthX (ds : List FieldData) : ℕ := maximumXDegree ds + 1
def widthY (ds : List FieldData) : ℕ := maximumRows ds + 1

/-- All coefficients of both coordinate polynomials in one rectangular column. -/
def column (Ny Nx : ℕ) (d : FieldData) : Fin (2 * (Ny * Nx)) → ℚ := fun z =>
  let cj := finProdFinEquiv.symm z
  let ji := finProdFinEquiv.symm cj.2
  (PlanarPolynomial.coeff (dataComponents d cj.1) ji.1.val).coeff ji.2.val

def coefficientMatrixData (ds : List FieldData) :
    MatrixData (2 * (widthY ds * widthX ds)) ds.length :=
  Vector.ofFn (fun i => Vector.ofFn (fun j => column (widthY ds) (widthX ds) ds[j.val] i))

/-- Exact rational test for arbitrary planar polynomial coefficient data. -/
def independent (ds : List FieldData) : Bool := independentData (coefficientMatrixData ds)

@[simp] theorem coefficientMatrixData_get (ds : List FieldData)
    (i : Fin (2 * (widthY ds * widthX ds))) (j : Fin ds.length) :
    (coefficientMatrixData ds)[i.val][j.val] = column (widthY ds) (widthX ds) ds[j.val] i := by
  simp [coefficientMatrixData]

theorem coeff_natDegree_le_rowDegree (p : BivariateData) (j : ℕ) :
    (PlanarPolynomial.coeff p j).natDegree ≤ rowDegree p := by
  induction p generalizing j with
  | nil => simp [PlanarPolynomial.coeff, rowDegree]
  | cons f fs ih =>
      cases j with
      | zero => simp [PlanarPolynomial.coeff, rowDegree]
      | succ j =>
          simpa only [PlanarPolynomial.coeff, List.getD_cons_succ, rowDegree] using
            (ih j).trans (le_max_right f.natDegree (rowDegree fs))

theorem component_rowDegree_le (d : FieldData) (c : Fin 2) :
    rowDegree (dataComponents d c) ≤ fieldXDegree d := by
  fin_cases c <;> simp [dataComponents, fieldXDegree]

theorem component_length_le (d : FieldData) (c : Fin 2) :
    (dataComponents d c).length ≤ fieldRows d := by
  fin_cases c <;> simp [dataComponents, fieldRows]

theorem fieldXDegree_le_maximum (ds : List FieldData) (d : FieldData)
    (hd : d ∈ ds) : fieldXDegree d ≤ maximumXDegree ds := by
  induction ds with
  | nil => simp at hd
  | cons e ds ih =>
      rcases List.mem_cons.mp hd with rfl | hd
      · exact le_max_left _ _
      · exact (ih hd).trans (le_max_right _ _)

theorem fieldRows_le_maximum (ds : List FieldData) (d : FieldData)
    (hd : d ∈ ds) : fieldRows d ≤ maximumRows ds := by
  induction ds with
  | nil => simp at hd
  | cons e ds ih =>
      rcases List.mem_cons.mp hd with rfl | hd
      · exact le_max_left _ _
      · exact (ih hd).trans (le_max_right _ _)

theorem component_coeff_degree_lt_widthX (ds : List FieldData) (d : FieldData)
    (hd : d ∈ ds) (c : Fin 2) (j : ℕ) :
    (PlanarPolynomial.coeff (dataComponents d c) j).natDegree < widthX ds :=
  Nat.lt_succ_of_le ((coeff_natDegree_le_rowDegree _ j).trans
    ((component_rowDegree_le d c).trans (fieldXDegree_le_maximum ds d hd)))

theorem component_coeff_zero_of_widthY_le (ds : List FieldData) (d : FieldData)
    (hd : d ∈ ds) (c : Fin 2) (j : ℕ) (hj : widthY ds ≤ j) :
    PlanarPolynomial.coeff (dataComponents d c) j = 0 := by
  apply PlanarPolynomial.coeff_eq_zero_of_length_le
  exact ((component_length_le d c).trans (fieldRows_le_maximum ds d hd)).trans
    ((Nat.le_succ _).trans hj)

noncomputable section

/-- Reconstruct a polynomial in the outer variable from polynomial coefficients. -/
def outerPolynomial (N : ℕ) : (Fin N → ℚ[X]) →ₗ[ℚ] Polynomial ℚ[X] :=
  ((Polynomial.degreeLT ℚ[X] N).subtype.comp
    (Polynomial.degreeLTEquiv ℚ[X] N).symm.toLinearMap).restrictScalars ℚ

theorem outerPolynomial_injective (N : ℕ) : Function.Injective (outerPolynomial N) :=
  Subtype.val_injective.comp (Polynomial.degreeLTEquiv ℚ[X] N).symm.injective

theorem outerPolynomial_coefficients (N : ℕ) (f : Polynomial ℚ[X])
    (hf : ∀ j : ℕ, N ≤ j → f.coeff j = 0) :
    outerPolynomial N (fun j : Fin N => f.coeff j.val) = f := by
  let f' : Polynomial.degreeLT ℚ[X] N :=
    ⟨f, Polynomial.mem_degreeLT.mpr ((Polynomial.degree_lt_iff_coeff_zero f N).mpr hf)⟩
  change ((Polynomial.degreeLTEquiv ℚ[X] N).symm
    ((Polynomial.degreeLTEquiv ℚ[X] N) f') : Polynomial ℚ[X]) = f
  rw [LinearEquiv.symm_apply_apply]

/-- Reconstruct the inner polynomials row by row. -/
def coefficientRows (Ny Nx : ℕ) : (Fin (Ny * Nx) → ℚ) →ₗ[ℚ] (Fin Ny → ℚ[X]) where
  toFun v j := TriangularFieldIndependence.vectorPolynomial Nx
    (fun i => v (finProdFinEquiv (j, i)))
  map_add' v w := by
    funext j
    exact map_add (TriangularFieldIndependence.vectorPolynomial Nx) _ _
  map_smul' c v := by
    funext j
    exact map_smul (TriangularFieldIndependence.vectorPolynomial Nx) c _

theorem coefficientRows_injective (Ny Nx : ℕ) :
    Function.Injective (coefficientRows Ny Nx) := by
  intro v w h
  funext z
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective z
  have hj := congrFun h j
  exact congrFun (TriangularFieldIndependence.vectorPolynomial_injective Nx hj) i

/-- Faithful reconstruction from a rectangular table of rational coefficients. -/
def vectorBivariate (Ny Nx : ℕ) : (Fin (Ny * Nx) → ℚ) →ₗ[ℚ] Polynomial ℚ[X] :=
  (outerPolynomial Ny).comp (coefficientRows Ny Nx)

theorem vectorBivariate_injective (Ny Nx : ℕ) :
    Function.Injective (vectorBivariate Ny Nx) :=
  (outerPolynomial_injective Ny).comp (coefficientRows_injective Ny Nx)

theorem vectorBivariate_coefficients (Ny Nx : ℕ) (f : Polynomial ℚ[X])
    (hy : ∀ j : ℕ, Ny ≤ j → f.coeff j = 0)
    (hx : ∀ j : Fin Ny, (f.coeff j.val).natDegree < Nx) :
    vectorBivariate Ny Nx (fun z =>
      let ji := finProdFinEquiv.symm z
      (f.coeff ji.1.val).coeff ji.2.val) = f := by
  have hrows : coefficientRows Ny Nx (fun z =>
      let ji := finProdFinEquiv.symm z
      (f.coeff ji.1.val).coeff ji.2.val) = fun j : Fin Ny => f.coeff j.val := by
    funext j
    simp only [coefficientRows, LinearMap.coe_mk, AddHom.coe_mk,
      Equiv.symm_apply_apply]
    exact TriangularFieldIndependence.vectorPolynomial_coefficients Nx _ (hx j)
  rw [vectorBivariate, LinearMap.comp_apply, hrows]
  exact outerPolynomial_coefficients Ny f hy

/-- Recover both semantic coordinate polynomials from the flattened column. -/
def columnPolynomials (Ny Nx : ℕ) :
    (Fin (2 * (Ny * Nx)) → ℚ) →ₗ[ℚ] (Fin 2 → Polynomial ℚ[X]) where
  toFun v c := vectorBivariate Ny Nx (fun z => v (finProdFinEquiv (c, z)))
  map_add' v w := by
    funext c
    exact map_add (vectorBivariate Ny Nx) _ _
  map_smul' a v := by
    funext c
    exact map_smul (vectorBivariate Ny Nx) a _

theorem columnPolynomials_injective (Ny Nx : ℕ) :
    Function.Injective (columnPolynomials Ny Nx) := by
  intro v w h
  funext z
  obtain ⟨⟨c, ji⟩, rfl⟩ := finProdFinEquiv.surjective z
  exact congrFun (vectorBivariate_injective Ny Nx (congrFun h c)) ji

theorem columnPolynomials_column (ds : List FieldData) (d : FieldData) (hd : d ∈ ds) :
    columnPolynomials (widthY ds) (widthX ds) (column (widthY ds) (widthX ds) d) =
      PlanarPolynomial.components d := by
  funext c
  have hc : PlanarPolynomial.components d c = PlanarPolynomial.decode (dataComponents d c) := by
    fin_cases c <;> rfl
  rw [hc]
  change vectorBivariate (widthY ds) (widthX ds) _ = _
  simp only [column, Equiv.symm_apply_apply]
  have h := vectorBivariate_coefficients (widthY ds) (widthX ds)
    (PlanarPolynomial.decode (dataComponents d c))
    (by simpa only [PlanarPolynomial.decode_coeff] using component_coeff_zero_of_widthY_le ds d hd c)
    (by intro j; simpa only [PlanarPolynomial.decode_coeff] using
      component_coeff_degree_lt_widthX ds d hd c j.val)
  simpa only [PlanarPolynomial.decode_coeff] using h

/-- Injective semantic reconstruction into actual polynomial derivations. -/
def reconstruct (Ny Nx : ℕ) : (Fin (2 * (Ny * Nx)) → ℚ) →ₗ[ℚ] Generic.PolyDer ℚ :=
  PlanarPolynomial.fieldMap.comp (columnPolynomials Ny Nx)

theorem reconstruct_injective (Ny Nx : ℕ) : Function.Injective (reconstruct Ny Nx) :=
  PlanarPolynomial.fieldMap_injective.comp (columnPolynomials_injective Ny Nx)

theorem reconstruct_column (ds : List FieldData) (d : FieldData) (hd : d ∈ ds) :
    reconstruct (widthY ds) (widthX ds) (column (widthY ds) (widthX ds) d) = d.value := by
  simp only [reconstruct, LinearMap.comp_apply, columnPolynomials_column ds d hd,
    PlanarPolynomial.fieldMap_components]

/-- Independence of the complete coefficient table is independence of the fields. -/
theorem independent_eq_true_iff (ds : List FieldData) : independent ds = true ↔
    LinearIndependent ℚ (fun i : Fin ds.length => (ds[i.val]).value) := by
  rw [independent, independentData_eq_true_iff]
  simp only [coefficientMatrixData_get]
  have hi := (reconstruct (widthY ds) (widthX ds)).linearIndependent_iff
    (v := fun i : Fin ds.length => column (widthY ds) (widthX ds) ds[i.val])
    (LinearMap.ker_eq_bot.mpr (reconstruct_injective (widthY ds) (widthX ds)))
  simpa only [Function.comp_def, reconstruct_column ds _ (List.getElem_mem _)] using hi.symm

theorem independent_eq_false_iff (ds : List FieldData) : independent ds = false ↔
    ¬ LinearIndependent ℚ (fun i : Fin ds.length => (ds[i.val]).value) :=
  Bool.eq_false_iff.trans (not_congr (independent_eq_true_iff ds))

end
end Closure.PlanarFieldIndependence
