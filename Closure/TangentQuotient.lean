module

public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-!
# A finite presentation test for a Lie quotient

The test uses only the classes of the original generators and of the pairwise
brackets of finitely many proposed quotient lifts. No finite-dimensionality
assumption on the ambient Lie algebra is needed.
-/

namespace Closure.Tangent

noncomputable section

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

/-- The actual projection to the Lie quotient. -/
def quotientProjection (I : LieIdeal k L) : L →ₗ⁅k⁆ L ⧸ I :=
  { I.toSubmodule.mkQ with map_lie' := fun {_ _} => rfl }

@[simp] theorem quotientProjection_eq_zero (I : LieIdeal k L) (x : L) :
    quotientProjection I x = 0 ↔ x ∈ I :=
  LieSubmodule.Quotient.mk_eq_zero'

theorem quotientProjection_surjective (I : LieIdeal k L) :
    Function.Surjective (quotientProjection I) := I.toSubmodule.mkQ_surjective

/-- Membership in the span of quotient classes is exactly membership in
the span of the lifts modulo the ideal. -/
theorem quotient_mem_span_iff (I : LieIdeal k L) {ι : Type*} (Q : ι → L) (x : L) :
    quotientProjection I x ∈ Submodule.span k
        (Set.range (fun j => quotientProjection I (Q j))) ↔
      x ∈ Submodule.span k (Set.range Q) ⊔ I.toSubmodule := by
  have hmap : (Submodule.span k (Set.range Q)).map I.toSubmodule.mkQ =
      Submodule.span k (Set.range (fun j => quotientProjection I (Q j))) := by
    rw [Submodule.map_span, ← Set.range_comp']
    rfl
  rw [← hmap]
  change x ∈ Submodule.comap I.toSubmodule.mkQ
      ((Submodule.span k (Set.range Q)).map I.toSubmodule.mkQ) ↔ _
  rw [Submodule.comap_map_eq, Submodule.ker_mkQ]

theorem quotient_span_eq_top_iff (I : LieIdeal k L) {ι : Type*} (Q : ι → L) :
    Submodule.span k (Set.range (fun j => quotientProjection I (Q j))) = ⊤ ↔
      Submodule.span k (Set.range Q) ⊔ I.toSubmodule = ⊤ := by
  constructor
  · intro h
    apply top_unique
    intro x hx
    rw [← quotient_mem_span_iff, h]
    trivial
  · intro h
    apply top_unique
    intro z hz
    obtain ⟨x,rfl⟩ := quotientProjection_surjective I z
    rw [quotient_mem_span_iff, h]
    trivial

theorem quotient_lifts_disjoint (I : LieIdeal k L) {ι : Type*} (Q : ι → L)
    (hlin : LinearIndependent k (fun j => quotientProjection I (Q j))) :
    Disjoint (Submodule.span k (Set.range Q)) I.toSubmodule := by
  have h := Submodule.range_ker_disjoint (f := I.toSubmodule.mkQ) (v := Q) hlin
  simpa only [Submodule.ker_mkQ] using h

/-- Bracket closure of a linear span is tested on the spanning family. -/
theorem span_lie_closed {ι : Type*} (Q : ι → L)
    (hQ : ∀ a b, ⁅Q a,Q b⁆ ∈ Submodule.span k (Set.range Q))
    {x y : L} (hx : x ∈ Submodule.span k (Set.range Q))
    (hy : y ∈ Submodule.span k (Set.range Q)) :
    ⁅x,y⁆ ∈ Submodule.span k (Set.range Q) := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      exact hQ a b
  | zero_left y hy => simp
  | zero_right x hx => simp
  | add_left x y z _ _ _ hx hy => simp [Submodule.add_mem _ hx hy]
  | add_right x y z _ _ _ hx hy => simp [Submodule.add_mem _ hx hy]
  | smul_left r x y _ _ h => simp [Submodule.smul_mem _ r h]
  | smul_right r x y _ _ h => simp [Submodule.smul_mem _ r h]

/-- Passing the generator and pair-bracket tests proves that the proposed
classes span the whole quotient. -/
theorem quotient_span_eq_top_of_generator_relations
    (I : LieIdeal k L) (S : Set L) (hS : LieSubalgebra.lieSpan k L S = ⊤)
    {ι : Type*} (Q : ι → L)
    (hgen : ∀ x ∈ S, quotientProjection I x ∈
      Submodule.span k (Set.range (fun j => quotientProjection I (Q j))))
    (hbr : ∀ a b, quotientProjection I ⁅Q a,Q b⁆ ∈
      Submodule.span k (Set.range (fun j => quotientProjection I (Q j)))) :
    Submodule.span k (Set.range (fun j => quotientProjection I (Q j))) = ⊤ := by
  let P : Submodule k (L ⧸ I) :=
    Submodule.span k (Set.range (fun j => quotientProjection I (Q j)))
  have hclosed : ∀ x y : L ⧸ I, x ∈ P → y ∈ P → ⁅x,y⁆ ∈ P := by
    intro x y hx hy
    apply span_lie_closed (fun j => quotientProjection I (Q j)) ?_ hx hy
    intro a b
    exact hbr a b
  let B : LieSubalgebra k (L ⧸ I) :=
    { P with lie_mem' := fun {x y} hx hy => hclosed x y hx hy }
  have hs : LieSubalgebra.lieSpan k L S ≤ B.comap (quotientProjection I) :=
    LieSubalgebra.lieSpan_le.mpr hgen
  rw [hS] at hs
  apply top_unique
  intro z hz
  obtain ⟨x,rfl⟩ := quotientProjection_surjective I z
  exact hs (LieSubalgebra.mem_top x)

/-- The finite quotient test also gives finite-dimensionality, without
requiring independence of the proposed lifts. -/
theorem quotient_finiteDimensional_of_generator_relations
    (I : LieIdeal k L) (S : Set L) (hS : LieSubalgebra.lieSpan k L S = ⊤)
    {ι : Type*} [Fintype ι] (Q : ι → L)
    (hgen : ∀ x ∈ S, quotientProjection I x ∈
      Submodule.span k (Set.range (fun j => quotientProjection I (Q j))))
    (hbr : ∀ a b, quotientProjection I ⁅Q a,Q b⁆ ∈
      Submodule.span k (Set.range (fun j => quotientProjection I (Q j)))) :
    FiniteDimensional k (L ⧸ I) := by
  have hsp := quotient_span_eq_top_of_generator_relations I S hS Q hgen hbr
  refine ⟨?_⟩
  rw [← hsp]
  exact Submodule.fg_span (Set.finite_range _)

/-- A passing finite test bounds the quotient dimension by the number of lifts. -/
theorem quotient_finrank_le_of_generator_relations
    (I : LieIdeal k L) (S : Set L) (hS : LieSubalgebra.lieSpan k L S = ⊤)
    {ι : Type*} [Fintype ι] (Q : ι → L)
    (hgen : ∀ x ∈ S, quotientProjection I x ∈
      Submodule.span k (Set.range (fun j => quotientProjection I (Q j))))
    (hbr : ∀ a b, quotientProjection I ⁅Q a,Q b⁆ ∈
      Submodule.span k (Set.range (fun j => quotientProjection I (Q j)))) :
    Module.finrank k (L ⧸ I) ≤ Fintype.card ι := by
  exact finrank_le_of_span_eq_top
    (quotient_span_eq_top_of_generator_relations I S hS Q hgen hbr)

/-- Independent quotient lifts satisfying the finite relations form a basis. -/
def quotientBasisOfGeneratorRelations
    (I : LieIdeal k L) (S : Set L) (hS : LieSubalgebra.lieSpan k L S = ⊤)
    {ι : Type*} (Q : ι → L)
    (hgen : ∀ x ∈ S, quotientProjection I x ∈
      Submodule.span k (Set.range (fun j => quotientProjection I (Q j))))
    (hbr : ∀ a b, quotientProjection I ⁅Q a,Q b⁆ ∈
      Submodule.span k (Set.range (fun j => quotientProjection I (Q j))))
    (hlin : LinearIndependent k (fun j => quotientProjection I (Q j))) :
    Module.Basis ι k (L ⧸ I) :=
  Module.Basis.mk hlin (by rw [quotient_span_eq_top_of_generator_relations I S hS Q hgen hbr])

@[simp] theorem quotientBasisOfGeneratorRelations_apply
    (I : LieIdeal k L) (S : Set L) (hS : LieSubalgebra.lieSpan k L S = ⊤)
    {ι : Type*} (Q : ι → L) (hgen) (hbr) (hlin) (j : ι) :
    quotientBasisOfGeneratorRelations I S hS Q hgen hbr hlin j =
      quotientProjection I (Q j) := by
  simp [quotientBasisOfGeneratorRelations]

theorem quotient_finrank_eq_of_generator_relations
    (I : LieIdeal k L) (S : Set L) (hS : LieSubalgebra.lieSpan k L S = ⊤)
    {ι : Type*} [Fintype ι] (Q : ι → L)
    (hgen : ∀ x ∈ S, quotientProjection I x ∈
      Submodule.span k (Set.range (fun j => quotientProjection I (Q j))))
    (hbr : ∀ a b, quotientProjection I ⁅Q a,Q b⁆ ∈
      Submodule.span k (Set.range (fun j => quotientProjection I (Q j))))
    (hlin : LinearIndependent k (fun j => quotientProjection I (Q j))) :
    Module.finrank k (L ⧸ I) = Fintype.card ι :=
  Module.finrank_eq_card_basis (quotientBasisOfGeneratorRelations I S hS Q hgen hbr hlin)

end
end Closure.Tangent
