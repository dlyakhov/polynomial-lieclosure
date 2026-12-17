module

public import Closure.TangentRankTwo

@[expose] public section

/-!
# The actual tangent ideal of constants-field rank one

A one-dimensional constants-field tangent span is abelian. Its original
polynomial tangent ideal is therefore abelian as well, and is nonzero.
The rank assumption is equality to one: no inference from `finrank ≤ 1`
is made without a finite-dimensionality premise.
-/

namespace Closure.TangentRankOne

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

open Closure.Generic Closure.Tangent Closure.DifferentialTangent
open Closure.TangentSpan Closure.TangentRankTwo

variable {k : Type*} [Field k]

/-- The finite-dimensionality premise excludes the convention that the
natural-number finrank of an infinite-dimensional space is zero. -/
theorem isLieAbelian_of_finrank_le_one
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] (hdim : Module.finrank K L ≤ 1) :
    IsLieAbelian L := by
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp hdim
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := hv x
  obtain ⟨b,rfl⟩ := hv y
  simp only [smul_lie,lie_smul,lie_self,smul_zero]

/-- Exact positive rank supplies the required finite-dimensionality. -/
theorem tangentLieSpan_abelian_of_rank_one
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) (hV : V ≠ 0)
    (hdim : Module.finrank (TangentConstants V)
      (constantsSpan (rationalExtension V) (tangentRationalCoefficients A V)) = 1) :
    IsLieAbelian (TangentLieSpan A V) := by
  have hdimL : Module.finrank (TangentConstants V) (TangentLieSpan A V) = 1 := by
    rw [constantsLieSpan_finrank (rationalExtension_ne_zero hV)]
    exact hdim
  let : FiniteDimensional (TangentConstants V) (TangentLieSpan A V) :=
    FiniteDimensional.of_finrank_pos (by rw [hdimL]; decide)
  exact isLieAbelian_of_finrank_le_one hdimL.le

/-- Abelianity descends through the faithful embedding of the actual
polynomial ideal into its constants-field span. -/
theorem tangentIdeal_abelian_of_rank_one
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (hdim : Module.finrank (TangentConstants V)
      (constantsSpan (rationalExtension V) (tangentRationalCoefficients A V)) = 1) :
    IsLieAbelian (tangentIdeal A V hnorm) := by
  let : IsLieAbelian (TangentLieSpan A V) :=
    tangentLieSpan_abelian_of_rank_one A V hV hdim
  constructor
  intro Y Z
  apply idealIntoSpan_injective A V hV hnorm
  rw [idealIntoSpan_lie,map_zero]
  exact trivial_lie_zero _ _ _ _

/-- Positive constants-field rank cannot come only from an extension of
scalars: a nonzero polynomial tangent field already lies in the ideal. -/
theorem exists_nonzero_tangent_field_of_rank_one
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (hdim : Module.finrank (TangentConstants V)
      (constantsSpan (rationalExtension V) (tangentRationalCoefficients A V)) = 1) :
    ∃ Z0 : tangentIdeal A V hnorm, ((Z0 : A) : PolyDer k) ≠ 0 := by
  have hW : tangentRationalCoefficients A V ≠ ⊥ := by
    intro hW
    have hz : constantsSpan (rationalExtension V) (tangentRationalCoefficients A V) = ⊥ := by
      simp [constantsSpan,hW]
    rw [hz] at hdim
    simp at hdim
  obtain ⟨f,hf,hf0⟩ := (tangentRationalCoefficients A V).ne_bot_iff.mp hW
  obtain ⟨p,hp,hpf⟩ := Submodule.mem_map.mp hf
  have hp0 : p ≠ 0 := by
    intro hp0
    apply hf0
    rw [← hpf,hp0,map_zero]
  refine ⟨coefficientsToIdeal A V hnorm ⟨p,hp⟩,?_⟩
  change p • V ≠ 0
  intro hpV
  apply hp0
  apply polynomial_smul_injective hV
  simpa only [zero_smul] using hpV

theorem tangentIdeal_ne_bot_of_rank_one
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (hdim : Module.finrank (TangentConstants V)
      (constantsSpan (rationalExtension V) (tangentRationalCoefficients A V)) = 1) :
    tangentIdeal A V hnorm ≠ ⊥ := by
  obtain ⟨Z0,hZ0⟩ := exists_nonzero_tangent_field_of_rank_one A V hV hnorm hdim
  intro hz
  have hmem : (Z0 : A) ∈ (⊥ : LieIdeal k A) := by
    simpa only [hz] using Z0.property
  have he : (Z0 : A) = 0 := (LieSubmodule.mem_bot _).mp hmem
  exact hZ0 (congrArg (fun Z : A => (Z : PolyDer k)) he)

end
end Closure.TangentRankOne
