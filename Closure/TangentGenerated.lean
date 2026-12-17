module

public import Closure.TangentIdeal

@[expose] public section

/-!
# Bridges from the original generated algebra to the tangent-ideal results

An ambient generating family also generates the subtype Lie algebra. The
abelian generic branch from Stage 5 provides exactly the normalized primitive
direction needed to construct its tangent ideal.
-/

namespace Closure.Tangent

section Generated

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

/-- An ambient generating family generates the whole subtype Lie algebra. -/
theorem lieSpan_subtype_eq_top_of_ambient_span_eq
    (A : LieSubalgebra k L) {ι : Type*} (X : ι → A)
    (hX : LieSubalgebra.lieSpan k L (Set.range (fun i => (X i : L))) = A) :
    LieSubalgebra.lieSpan k A (Set.range X) = ⊤ := by
  rw [← LieSubalgebra.comap_lieSpan_range_eq]
  change (LieSubalgebra.lieSpan k L (Set.range (fun i => (X i : L)))).comap A.incl = ⊤
  rw [hX]
  apply top_unique
  intro D _
  exact D.property

/-- The original inputs, viewed as elements of their generated Lie algebra. -/
def generatedFamily {ι : Type*} (X : ι → L) :
    ι → LieSubalgebra.lieSpan k L (Set.range X) :=
  fun i => ⟨X i, LieSubalgebra.subset_lieSpan (Set.mem_range_self i)⟩

@[simp] theorem generatedFamily_coe {ι : Type*} (X : ι → L) (i : ι) :
    (generatedFamily (k := k) X i : L) = X i := rfl

/-- The lifted input family generates its generated algebra internally. -/
theorem generatedFamily_lieSpan_eq_top {ι : Type*} (X : ι → L) :
    LieSubalgebra.lieSpan k (LieSubalgebra.lieSpan k L (Set.range X))
      (Set.range (generatedFamily (k := k) X)) = ⊤ :=
  lieSpan_subtype_eq_top_of_ambient_span_eq _ _ rfl

end Generated

open Closure.Generic

variable {k : Type*} [Field k] [CharZero k]

/-- The abelian generic branch supplies a primitive direction normalized by
the original algebra, with precisely the hypotheses established in Stage 5. -/
theorem abelian_generic_normalizedBy (A : LieSubalgebra k (PolyDer k))
    (hA : ¬ FiniteDimensional k A) {D E : PolyDer k}
    (hDA : D ∈ A) (hEA : E ∈ A) (hdet : polynomialDeterminant D E ≠ 0)
    (habelian : HigherAbelian (genericAlgebra A)) :
    ∃ V : PolyDer k, V ≠ 0 ∧ PrimitiveField V ∧ NormalizedBy A V := by
  obtain ⟨V,hV,hprimitive,_,hnorm⟩ :=
    abelian_generic_polynomial_direction A hA hDA hEA hdet habelian
  exact ⟨V,hV,hprimitive,hnorm⟩

end Closure.Tangent
