module

public import Closure.FiniteQuotientStages
public import Closure.TangentTransverseBound

@[expose] public section

/-!
# A finite third-stage criterion for the transverse quotient

The quotient dimension bound and the generic finite-closure argument give
an exact test after three finite stages. Faithful polynomial determinant
coordinates express the same test as the rank of a finite space of actual
polynomials, without assuming finite-dimensionality of the ambient algebra.
-/

namespace Closure.Tangent

noncomputable section

open Closure.Generic

variable {k : Type*} [Field k]

/-- Polynomial determinant coordinates of one finite closure stage. The
third article stage corresponds to `n = 2`. -/
def determinantClosureStage (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    {ι : Type*} (X : ι → A) (n : ℕ) : Submodule k (Closure.Generic.Poly k) :=
  (stages (k := k) (Set.range X) n).map (algebraDeterminantMap A V)

theorem determinantClosureStage_finiteDimensional
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    {ι : Type*} [Fintype ι] (X : ι → A) (n : ℕ) :
    FiniteDimensional k (determinantClosureStage A V X n) := by
  let : FiniteDimensional k (stages (k := k) (Set.range X) n) :=
    stages_finiteDimensional (Set.range X) (Set.finite_range X) n
  unfold determinantClosureStage
  infer_instance

theorem determinantClosureStage_eq_map_quotientStage
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V)
    {ι : Type*} (X : ι → A) (n : ℕ) :
    determinantClosureStage A V X n =
      (stages (k := k)
        (Set.range (fun i => quotientProjection (tangentIdeal A V hnorm) (X i))) n).map
          (transverseCoordinateMap A V hnorm hV) := by
  rw [← map_stages_range (quotientProjection (tangentIdeal A V hnorm)) X n,
    ← Submodule.map_comp]
  rfl

theorem determinantClosureStage_finrank_eq_quotientStage
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V)
    {ι : Type*} (X : ι → A) (n : ℕ) :
    Module.finrank k (determinantClosureStage A V X n) =
      Module.finrank k (stages (k := k)
        (Set.range (fun i => quotientProjection (tangentIdeal A V hnorm) (X i))) n) := by
  rw [determinantClosureStage_eq_map_quotientStage A V hnorm hV X n]
  exact (Submodule.equivMapOfInjective (transverseCoordinateMap A V hnorm hV)
    (transverseCoordinateMap_injective A V hnorm hV) _).finrank_eq.symm

variable [CharZero k]

/-- The third finite stage of the projected generators decides whether the
transverse quotient is finite dimensional. -/
theorem tangent_quotient_finiteDimensional_iff_thirdStage_le_three
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V)
    {ι : Type*} [Fintype ι] (X : ι → A)
    (hgen : LieSubalgebra.lieSpan k A (Set.range X) = ⊤) :
    FiniteDimensional k (A ⧸ tangentIdeal A V hnorm) ↔
      Module.finrank k (stages (k := k)
        (Set.range (fun i => quotientProjection (tangentIdeal A V hnorm) (X i))) 2) ≤ 3 := by
  apply finiteDimensional_iff_thirdStage_le_three_of_dimension_bound _
    (Set.finite_range _) (lieSpan_range_comp_eq_top_of_surjective
      (quotientProjection (tangentIdeal A V hnorm))
      (quotientProjection_surjective _) X hgen)
  intro hfin
  let := hfin
  exact tangent_quotient_finrank_le_three A V hnorm hV

/-- The same exact finite test, expressed entirely by polynomial determinant
coordinates of words of length at most three in the supplied generators. -/
theorem tangent_quotient_finiteDimensional_iff_thirdDeterminantStage_le_three
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V)
    {ι : Type*} [Fintype ι] (X : ι → A)
    (hgen : LieSubalgebra.lieSpan k A (Set.range X) = ⊤) :
    FiniteDimensional k (A ⧸ tangentIdeal A V hnorm) ↔
      Module.finrank k (determinantClosureStage A V X 2) ≤ 3 := by
  rw [determinantClosureStage_finrank_eq_quotientStage A V hnorm hV X 2]
  exact tangent_quotient_finiteDimensional_iff_thirdStage_le_three A V hnorm hV X hgen

end
end Closure.Tangent
