module

public import Closure.PlanarPolynomialCoordinatesData
public import Closure.RationalCramerRelation
public import Closure.PlanarDirectionTests

@[expose] public section

/-!
# Executable exact coordinates in finite bivariate polynomial spans

All coefficient rows of the basis and target are retained in one common
rectangle. Cramer's rule for the rational Gram matrix computes a candidate
coordinate vector. The public solver verifies both independence and exact
polynomial reconstruction, so targets outside the span cannot be accepted.
The implementation is structurally terminating, including for the empty basis.
-/

namespace Closure.PlanarPolynomialCoordinates

open Closure.PlanarPolynomial (BivariateData FieldData polynomialValue)
open Closure.ExecutableRationalLinearAlgebra
open scoped BigOperators Matrix

/-- Coefficient bounds include the target, so higher-degree target terms are never discarded. -/
def coordinateFields (bs : List BivariateData) (p : BivariateData) : List FieldData :=
  (p :: bs).map horizontal

abbrev widthX (bs : List BivariateData) (p : BivariateData) : ℕ :=
  PlanarFieldIndependence.widthX (coordinateFields bs p)

abbrev widthY (bs : List BivariateData) (p : BivariateData) : ℕ :=
  PlanarFieldIndependence.widthY (coordinateFields bs p)

abbrev rowCount (bs : List BivariateData) (p : BivariateData) : ℕ :=
  2 * (widthY bs p * widthX bs p)

/-- Store the exact coefficient columns of the entire basis once. -/
@[noinline] def basisMatrixData (bs : List BivariateData) (p : BivariateData) :
    MatrixData (rowCount bs p) bs.length :=
  Vector.ofFn (fun j => Vector.ofFn (fun i =>
    PlanarFieldIndependence.column (widthY bs p) (widthX bs p) (horizontal (bs.get i)) j))

/-- Store the target's complete coefficient column in the same rectangle. -/
@[noinline] def targetColumnData (bs : List BivariateData) (p : BivariateData) :
    Vector ℚ (rowCount bs p) :=
  Vector.ofFn (PlanarFieldIndependence.column (widthY bs p) (widthX bs p) (horizontal p))

/-- Exact rational Cramer coefficients; meaningful as coordinates under independence and membership. -/
def coefficients (bs : List BivariateData) (p : BivariateData) : Vector ℚ bs.length :=
  RationalCramerRelation.gramCoordinates (basisMatrixData bs p) (targetColumnData bs p)

/-- Compute and verify coordinates; dependence or a target outside the span returns `none`. -/
def coordinates (bs : List BivariateData) (p : BivariateData) : Option (Vector ℚ bs.length) :=
  if independent bs then
    let c := coefficients bs p
    if PlanarDirectionTests.polynomialZero (PlanarPolynomial.sub (linearCombination bs c) p)
      then some c else none
  else none

@[simp] theorem basisMatrixData_get (bs : List BivariateData) (p : BivariateData)
    (j : Fin (rowCount bs p)) (i : Fin bs.length) :
    (basisMatrixData bs p)[j.val][i.val] =
      PlanarFieldIndependence.column (widthY bs p) (widthX bs p) (horizontal (bs.get i)) j := by
  simp [basisMatrixData]

@[simp] theorem targetColumnData_get (bs : List BivariateData) (p : BivariateData)
    (j : Fin (rowCount bs p)) :
    (targetColumnData bs p)[j.val] =
      PlanarFieldIndependence.column (widthY bs p) (widthX bs p) (horizontal p) j := by
  simp [targetColumnData]

noncomputable section

/-- Every coefficient basis column reconstructs the full corresponding polynomial field. -/
theorem reconstruct_basisColumn (bs : List BivariateData) (p : BivariateData) (i : Fin bs.length) :
    PlanarFieldIndependence.reconstruct (widthY bs p) (widthX bs p)
      ((dataMatrix (basisMatrixData bs p)).col i) = (horizontal (bs.get i)).value := by
  have hm : horizontal (bs.get i) ∈ coordinateFields bs p := by
    change horizontal (bs.get i) ∈ (p :: bs).map horizontal
    exact List.mem_map.mpr ⟨bs.get i,List.mem_cons_of_mem p (List.get_mem bs i),rfl⟩
  have he : (dataMatrix (basisMatrixData bs p)).col i =
      PlanarFieldIndependence.column (widthY bs p) (widthX bs p) (horizontal (bs.get i)) := by
    funext j
    exact basisMatrixData_get bs p j i
  rw [he]
  exact PlanarFieldIndependence.reconstruct_column (coordinateFields bs p) (horizontal (bs.get i)) hm

/-- The common rectangle also reconstructs every coefficient of the target. -/
theorem reconstruct_targetColumn (bs : List BivariateData) (p : BivariateData) :
    PlanarFieldIndependence.reconstruct (widthY bs p) (widthX bs p)
      (fun j => (targetColumnData bs p)[j.val]) = (horizontal p).value := by
  have hm : horizontal p ∈ coordinateFields bs p := by
    exact List.mem_map.mpr ⟨p,List.mem_cons_self,rfl⟩
  simpa only [targetColumnData_get] using
    PlanarFieldIndependence.reconstruct_column (coordinateFields bs p) (horizontal p) hm

/-- Independent semantic polynomials give independent complete coefficient columns. -/
theorem basisMatrixData_independent (bs : List BivariateData) (p : BivariateData)
    (hbs : LinearIndependent ℚ (GreedyBasis.family polynomialValue bs)) :
    LinearIndependent ℚ (dataMatrix (basisMatrixData bs p)).col := by
  have hf := hbs.map' horizontalMap (LinearMap.ker_eq_bot.mpr horizontalMap_injective)
  have hi := (PlanarFieldIndependence.reconstruct (widthY bs p) (widthX bs p)).linearIndependent_iff
    (v := (dataMatrix (basisMatrixData bs p)).col)
    (LinearMap.ker_eq_bot.mpr (PlanarFieldIndependence.reconstruct_injective _ _))
  apply hi.mp
  simpa only [Function.comp_def,reconstruct_basisColumn,horizontal_value,GreedyBasis.family] using hf

/-- Every exact polynomial representation is also an exact equation on the stored coefficient columns. -/
theorem basisMatrixData_mulVec_eq (bs : List BivariateData) (p : BivariateData)
    (c : Fin bs.length → ℚ)
    (hc : ∑ i : Fin bs.length, c i • polynomialValue (bs.get i) = polynomialValue p) :
    dataMatrix (basisMatrixData bs p) *ᵥ c = fun j => (targetColumnData bs p)[j.val] := by
  apply PlanarFieldIndependence.reconstruct_injective (widthY bs p) (widthX bs p)
  have hm : dataMatrix (basisMatrixData bs p) *ᵥ c =
      ∑ i : Fin bs.length, c i • (dataMatrix (basisMatrixData bs p)).col i := by
    ext j
    simp [Matrix.mulVec,dotProduct,Matrix.col,mul_comm]
  rw [hm,map_sum,reconstruct_targetColumn]
  simp only [map_smul,reconstruct_basisColumn,horizontal_value]
  simpa only [map_sum,map_smul] using congrArg horizontalMap hc

/-- Cramer coefficients recover every exact representation in an independent polynomial family. -/
theorem coefficients_eq_solution (bs : List BivariateData) (p : BivariateData)
    (c : Fin bs.length → ℚ)
    (hbs : LinearIndependent ℚ (GreedyBasis.family polynomialValue bs))
    (hc : ∑ i : Fin bs.length, c i • polynomialValue (bs.get i) = polynomialValue p) :
    (fun i : Fin bs.length => (coefficients bs p)[i.val]) = c :=
  RationalCramerRelation.gramCoordinates_eq_solution _ _ c
    (basisMatrixData_independent bs p hbs) (basisMatrixData_mulVec_eq bs p c hc)

/-- Whenever the target belongs to an independent span, the computed coefficients reconstruct it. -/
theorem coefficients_reconstruct (bs : List BivariateData) (p : BivariateData)
    (hbs : LinearIndependent ℚ (GreedyBasis.family polynomialValue bs))
    (hp : polynomialValue p ∈ GreedyBasis.listSpan (k := ℚ) polynomialValue bs) :
    polynomialValue (linearCombination bs (coefficients bs p)) = polynomialValue p := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hp
  rw [linearCombination_value]
  have he := coefficients_eq_solution bs p c hbs hc
  calc
    (∑ i : Fin bs.length, (coefficients bs p)[i.val] • polynomialValue (bs.get i)) =
        ∑ i : Fin bs.length, c i • polynomialValue (bs.get i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [congrFun he i]
    _ = polynomialValue p := hc

/-- Every successful result consists of the unique coordinates of the target in an independent family. -/
theorem coordinates_sound (bs : List BivariateData) (p : BivariateData)
    (c : Vector ℚ bs.length) (h : coordinates bs p = some c) :
    LinearIndependent ℚ (GreedyBasis.family polynomialValue bs) ∧
      (∑ i : Fin bs.length, c[i.val] • polynomialValue (bs.get i)) = polynomialValue p := by
  cases hi : independent bs with
  | false => simp [coordinates,hi] at h
  | true =>
      cases he : PlanarDirectionTests.polynomialZero
          (PlanarPolynomial.sub (linearCombination bs (coefficients bs p)) p) with
      | false => simp [coordinates,hi,he] at h
      | true =>
          have hc : coefficients bs p = c := by simpa [coordinates,hi,he] using h
          subst c
          refine ⟨(independent_spec bs).mp hi,?_⟩
          have hh := (PlanarDirectionTests.polynomialZero_eq_true_iff _).mp he
          simpa only [PlanarPolynomial.polynomialValue_sub,sub_eq_zero,linearCombination_value] using hh

/-- Complete successful computation for every target in an independent polynomial span. -/
theorem coordinates_complete (bs : List BivariateData) (p : BivariateData)
    (hbs : LinearIndependent ℚ (GreedyBasis.family polynomialValue bs))
    (hp : polynomialValue p ∈ GreedyBasis.listSpan (k := ℚ) polynomialValue bs) :
    coordinates bs p = some (coefficients bs p) := by
  have hi := (independent_spec bs).mpr hbs
  have he : PlanarDirectionTests.polynomialZero
      (PlanarPolynomial.sub (linearCombination bs (coefficients bs p)) p) = true := by
    apply (PlanarDirectionTests.polynomialZero_eq_true_iff _).mpr
    rw [PlanarPolynomial.polynomialValue_sub,coefficients_reconstruct bs p hbs hp,sub_self]
  simp [coordinates,hi,he]

/-- A solver result exists exactly for independent families containing the target in their span. -/
theorem coordinates_exists_iff (bs : List BivariateData) (p : BivariateData) :
    (∃ c, coordinates bs p = some c) ↔
      LinearIndependent ℚ (GreedyBasis.family polynomialValue bs) ∧
        polynomialValue p ∈ GreedyBasis.listSpan (k := ℚ) polynomialValue bs := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨hi,he⟩ := coordinates_sound bs p c hc
    exact ⟨hi,(Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨fun i => c[i.val],he⟩⟩
  · rintro ⟨hi,hp⟩
    exact ⟨coefficients bs p,coordinates_complete bs p hi hp⟩

/-- An independent basis gives unique exact coordinates, independent of how the representation was obtained. -/
theorem representation_unique (bs : List BivariateData) (p : BivariateData)
    (hbs : LinearIndependent ℚ (GreedyBasis.family polynomialValue bs))
    (c d : Vector ℚ bs.length)
    (hc : polynomialValue (linearCombination bs c) = polynomialValue p)
    (hd : polynomialValue (linearCombination bs d) = polynomialValue p) : c = d := by
  have hec := coefficients_eq_solution bs p (fun i => c[i.val]) hbs
    (by simpa only [linearCombination_value] using hc)
  have hed := coefficients_eq_solution bs p (fun i => d[i.val]) hbs
    (by simpa only [linearCombination_value] using hd)
  apply Vector.ext
  intro i hi
  exact congrFun (hec.symm.trans hed) ⟨i,hi⟩

/-- A failed answer means dependence or genuine nonmembership, including empty families. -/
theorem coordinates_eq_none_iff (bs : List BivariateData) (p : BivariateData) :
    coordinates bs p = none ↔
      ¬ (LinearIndependent ℚ (GreedyBasis.family polynomialValue bs) ∧
        polynomialValue p ∈ GreedyBasis.listSpan (k := ℚ) polynomialValue bs) := by
  rw [← coordinates_exists_iff]
  cases coordinates bs p <;> simp

/-- The zero-dimensional basis accepts exactly the zero polynomial. -/
theorem coordinates_nil_exists_iff (p : BivariateData) :
    (∃ c, coordinates [] p = some c) ↔ polynomialValue p = 0 := by
  rw [coordinates_exists_iff]
  simp [GreedyBasis.listSpan_nil]

end
end Closure.PlanarPolynomialCoordinates
