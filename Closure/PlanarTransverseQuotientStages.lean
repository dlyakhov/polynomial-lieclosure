module

public import Closure.PlanarPolynomialCoordinatesData
public import Closure.PlanarPreparedTangentIdeal
public import Closure.TangentQuotientCriterion
public import Closure.TangentGenerated

@[expose] public section

/-!
# Exact compressed stages of the transverse quotient

Only rational coefficient arithmetic is executed. Raw bracket fields are
retained as lifts, while dependencies are removed using their polynomial
determinants against the supplied direction. The semantic proof tags every
reachable field with membership in the generated algebra before applying the
quotient homomorphism. No quotient map on arbitrary outside fields is assumed.
-/

namespace Closure.PlanarTransverseQuotient

open Closure.PlanarPolynomial (FieldData BivariateData polynomialValue)
open Closure.PlanarDirectionTests (determinant)
open Closure.GreedyBasis (family listSpan)

/-- Exact independence of the polynomial determinant coordinates. -/
def independent (v : FieldData) (ds : List FieldData) : Bool :=
  PlanarPolynomialCoordinates.independent (ds.map (determinant v))

/-- Compressed closure stages retaining actual raw input fields and brackets. -/
def stage (v : FieldData) (ds : List FieldData) (n : ℕ) : List FieldData :=
  ExecutableLieClosure.stage (independent v) FieldData.bracket ds n

/-- The article's third stage has zero-based index two. -/
def basisCandidates (v : FieldData) (ds : List FieldData) : List FieldData := stage v ds 2

noncomputable section

abbrev generated := PlanarPolynomialClosure.generated

/-- The actual polynomial coordinate used by the executable rank oracle. -/
def determinantValue (v d : FieldData) : Generic.Poly ℚ :=
  Generic.polynomialDeterminant v.value d.value

private theorem family_map_independent {α β k M : Type*} [Field k]
    [AddCommGroup M] [Module k M] (f : α → β) (value : β → M) (xs : List α) :
    LinearIndependent k (family value (xs.map f)) ↔
      LinearIndependent k (family (value ∘ f) xs) := by
  let e : Fin (xs.map f).length ≃ Fin xs.length := finCongr (List.length_map (f := f))
  apply linearIndependent_equiv' e
  funext i
  simp [e, family, Function.comp_def]

/-- The determinant rank oracle is equivalent to intrinsic polynomial independence. -/
theorem independent_spec (v : FieldData) (ds : List FieldData) :
    independent v ds = true ↔ LinearIndependent ℚ (family (determinantValue v) ds) := by
  rw [independent, PlanarPolynomialCoordinates.independent_spec, family_map_independent]
  simp only [Function.comp_def, PlanarDirectionTests.determinant_value]
  rfl

/-- Every compressed stage is independent in the actual quotient coordinates. -/
theorem stage_independent (v : FieldData) (ds : List FieldData) (n : ℕ) :
    LinearIndependent ℚ (family (determinantValue v) (stage v ds n)) := by
  cases n with
  | zero =>
      exact GreedyBasis.select_linearIndependent (k := ℚ) (determinantValue v)
        (independent v) (independent_spec v) ds
  | succ n =>
      exact GreedyBasis.select_linearIndependent (k := ℚ) (determinantValue v)
        (independent v) (independent_spec v) _

/-- All retained lifts lie in the original generated algebra, without assumptions on `v`. -/
theorem stage_mem_generated (v : FieldData) (ds : List FieldData) (n : ℕ) (d : FieldData)
    (hd : d ∈ stage v ds n) : d.value ∈ generated ds := by
  induction n generalizing d with
  | zero =>
      have hm := GreedyBasis.select_mem (independent v) ds d hd
      exact LieSubalgebra.subset_lieSpan (List.mem_map.mpr ⟨d,hm,rfl⟩)
  | succ n ih =>
      have hm := GreedyBasis.select_mem (independent v) _ d hd
      rcases List.mem_append.mp hm with hm | hm
      · exact ih d hm
      · obtain ⟨x,hx,hd⟩ := List.mem_flatMap.mp hm
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hd
        rw [FieldData.bracket_value]
        exact (generated ds).lie_mem
          (LieSubalgebra.subset_lieSpan (List.mem_map.mpr ⟨x,hx,rfl⟩)) (ih y hy)

/-- Original input, as a family inside its generated Lie algebra. -/
def inputFamily (ds : List FieldData) : Fin ds.length → generated ds :=
  fun i => ⟨(ds.get i).value,
    LieSubalgebra.subset_lieSpan (List.mem_map.mpr ⟨ds.get i,List.get_mem ds i,rfl⟩)⟩

@[simp] theorem inputFamily_coe (ds : List FieldData) (i : Fin ds.length) :
    (inputFamily ds i : Generic.PolyDer ℚ) = family FieldData.value ds i := rfl

theorem inputFamily_generates (ds : List FieldData) :
    LieSubalgebra.lieSpan ℚ (generated ds) (Set.range (inputFamily ds)) = ⊤ := by
  apply Tangent.lieSpan_subtype_eq_top_of_ambient_span_eq
  change LieSubalgebra.lieSpan ℚ (Generic.PolyDer ℚ)
    (Set.range (family FieldData.value ds)) = generated ds
  rw [GreedyBasis.range_family]
  rfl

/-- Computed stage lifts, with their proved generated-algebra membership. -/
def stageFamily (v : FieldData) (ds : List FieldData) (n : ℕ) :
    Fin (stage v ds n).length → generated ds :=
  fun i => ⟨((stage v ds n).get i).value,
    stage_mem_generated v ds n _ (List.get_mem _ i)⟩

@[simp] theorem stageFamily_coe (v : FieldData) (ds : List FieldData) (n : ℕ)
    (i : Fin (stage v ds n).length) :
    (stageFamily v ds n i : Generic.PolyDer ℚ) =
      family FieldData.value (stage v ds n) i := rfl

private theorem select_map {α β : Type*} (f : α → β)
    (ta : List α → Bool) (tb : List β → Bool)
    (ht : ∀ xs, tb (xs.map f) = ta xs) (xs : List α) :
    (GreedyBasis.select ta xs).map f = GreedyBasis.select tb (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hh : tb (f x :: (GreedyBasis.select ta xs).map f) =
          ta (x :: GreedyBasis.select ta xs) := by simpa using ht (x :: GreedyBasis.select ta xs)
      simp only [GreedyBasis.select, List.map_cons, ← ih, hh]
      split_ifs <;> rfl

private theorem bracketList_map {α β : Type*} (f : α → β)
    (bra : α → α → α) (brb : β → β → β)
    (hbr : ∀ x y, f (bra x y) = brb (f x) (f y)) (gs bs : List α) :
    (ExecutableLieClosure.bracketList bra gs bs).map f =
      ExecutableLieClosure.bracketList brb (gs.map f) (bs.map f) := by
  simp [ExecutableLieClosure.bracketList, List.map_flatMap, List.flatMap_map,
    List.map_map, Function.comp_def, hbr]

private theorem stage_map {α β : Type*} (f : α → β)
    (ta : List α → Bool) (tb : List β → Bool)
    (bra : α → α → α) (brb : β → β → β)
    (ht : ∀ xs, tb (xs.map f) = ta xs)
    (hbr : ∀ x y, f (bra x y) = brb (f x) (f y)) (gs : List α) (n : ℕ) :
    (ExecutableLieClosure.stage ta bra gs n).map f =
      ExecutableLieClosure.stage tb brb (gs.map f) n := by
  induction n with
  | zero => exact select_map f ta tb ht gs
  | succ n ih =>
      simp only [ExecutableLieClosure.stage, ExecutableLieClosure.step]
      rw [select_map f ta tb ht, List.map_append,
        bracketList_map f bra brb hbr, ih]

private theorem listSpan_map_data {α β k M : Type*} [Field k]
    [AddCommGroup M] [Module k M] (f : α → β) (value : β → M) (xs : List α) :
    listSpan (k := k) value (xs.map f) = listSpan (value ∘ f) xs := by
  simp only [GreedyBasis.listSpan_eq_span_map, List.map_map]

private theorem listSpan_map_linear {α k M N : Type*} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (f : M →ₗ[k] N) (value : α → M) (xs : List α) :
    (listSpan (k := k) value xs).map f = listSpan (f ∘ value) xs := by
  rw [GreedyBasis.listSpan, Submodule.map_span, ← Set.range_comp']
  rfl

private abbrev Tagged (ds : List FieldData) := {d : FieldData // d.value ∈ generated ds}

private def taggedAlgebra (ds : List FieldData) (d : Tagged ds) : generated ds :=
  ⟨d.val.value,d.property⟩

private def taggedBracket (ds : List FieldData) (d e : Tagged ds) : Tagged ds :=
  ⟨d.val.bracket e.val, by
    rw [FieldData.bracket_value]
    exact (generated ds).lie_mem d.property e.property⟩

private def taggedInputs (ds : List FieldData) : List (Tagged ds) :=
  List.ofFn fun i : Fin ds.length =>
    ⟨ds.get i,LieSubalgebra.subset_lieSpan (List.mem_map.mpr ⟨ds.get i,List.get_mem ds i,rfl⟩)⟩

private theorem taggedInputs_map (ds : List FieldData) :
    (taggedInputs ds).map Subtype.val = ds := by
  simp only [taggedInputs, List.map_ofFn]
  exact List.ofFn_get ds

private def taggedTest (v : FieldData) (ds : List FieldData) (xs : List (Tagged ds)) : Bool :=
  independent v (xs.map Subtype.val)

private theorem taggedStage_map (v : FieldData) (ds : List FieldData) (n : ℕ) :
    (ExecutableLieClosure.stage (taggedTest v ds) (taggedBracket ds) (taggedInputs ds) n).map
      Subtype.val = stage v ds n := by
  rw [stage_map Subtype.val (taggedTest v ds) (independent v) (taggedBracket ds)
    FieldData.bracket (fun _ => rfl) (fun _ _ => rfl), taggedInputs_map]
  rfl

private def quotientValue (v : FieldData) (ds : List FieldData)
    (hnorm : Tangent.NormalizedBy (generated ds) v.value) :
    Tagged ds → (generated ds) ⧸ Tangent.tangentIdeal (generated ds) v.value hnorm :=
  fun d => Tangent.quotientProjection (Tangent.tangentIdeal (generated ds) v.value hnorm)
    (taggedAlgebra ds d)

private theorem taggedTest_spec (v : FieldData) (ds : List FieldData)
    (hnorm : Tangent.NormalizedBy (generated ds) v.value)
    (hv : Generic.PrimitiveField v.value) (xs : List (Tagged ds)) :
    taggedTest v ds xs = true ↔ LinearIndependent ℚ (family (quotientValue v ds hnorm) xs) := by
  rw [taggedTest, independent_spec, family_map_independent]
  exact (Tangent.quotient_independent_iff_determinants (generated ds) v.value hnorm hv
    (family (taggedAlgebra ds) xs)).symm

private theorem quotientValue_bracket (v : FieldData) (ds : List FieldData)
    (hnorm : Tangent.NormalizedBy (generated ds) v.value) (d e : Tagged ds) :
    quotientValue v ds hnorm (taggedBracket ds d e) =
      ⁅quotientValue v ds hnorm d,quotientValue v ds hnorm e⁆ := by
  change Tangent.quotientProjection _ (taggedAlgebra ds (taggedBracket ds d e)) =
    ⁅Tangent.quotientProjection _ (taggedAlgebra ds d),
      Tangent.quotientProjection _ (taggedAlgebra ds e)⁆
  rw [← LieHom.map_lie]
  congr 1
  apply Subtype.ext
  exact FieldData.bracket_value d.val e.val

private theorem quotientInputSet (v : FieldData) (ds : List FieldData)
    (hnorm : Tangent.NormalizedBy (generated ds) v.value) :
    ExecutableLieClosure.inputSet (quotientValue v ds hnorm) (taggedInputs ds) =
      Set.range (fun i => Tangent.quotientProjection
        (Tangent.tangentIdeal (generated ds) v.value hnorm) (inputFamily ds i)) := by
  ext q
  simp [ExecutableLieClosure.inputSet, taggedInputs, List.map_ofFn, List.mem_ofFn,
    quotientValue, taggedAlgebra, inputFamily]

/-- Computed determinant spans are exactly the article's finite quotient-coordinate stages. -/
theorem stage_span (v : FieldData) (ds : List FieldData)
    (hnorm : Tangent.NormalizedBy (generated ds) v.value)
    (hv : Generic.PrimitiveField v.value) (n : ℕ) :
    listSpan (k := ℚ) (determinantValue v) (stage v ds n) =
      Tangent.determinantClosureStage (generated ds) v.value (inputFamily ds) n := by
  have hs := ExecutableLieClosure.stage_span (quotientValue v ds hnorm)
    (taggedTest v ds) (taggedBracket ds) (taggedTest_spec v ds hnorm hv)
    (quotientValue_bracket v ds hnorm) (taggedInputs ds) n
  rw [quotientInputSet v ds hnorm] at hs
  rw [Tangent.determinantClosureStage_eq_map_quotientStage (generated ds) v.value hnorm hv]
  rw [← hs, listSpan_map_linear]
  rw [← taggedStage_map v ds n, listSpan_map_data]
  rfl

/-- Quotient classes of the retained raw fields. -/
def stageQuotientFamily (v : FieldData) (ds : List FieldData)
    (hnorm : Tangent.NormalizedBy (generated ds) v.value) (n : ℕ) :
    Fin (stage v ds n).length →
      (generated ds) ⧸ Tangent.tangentIdeal (generated ds) v.value hnorm :=
  fun i => Tangent.quotientProjection (Tangent.tangentIdeal (generated ds) v.value hnorm)
    (stageFamily v ds n i)

theorem stage_quotient_independent (v : FieldData) (ds : List FieldData)
    (hnorm : Tangent.NormalizedBy (generated ds) v.value)
    (hv : Generic.PrimitiveField v.value) (n : ℕ) :
    LinearIndependent ℚ (stageQuotientFamily v ds hnorm n) :=
  (Tangent.quotient_independent_iff_determinants (generated ds) v.value hnorm hv
    (stageFamily v ds n)).mpr (stage_independent v ds n)

/-- Compression represents exactly the same finite stage in the actual quotient. -/
theorem stage_quotient_span (v : FieldData) (ds : List FieldData)
    (hnorm : Tangent.NormalizedBy (generated ds) v.value)
    (hv : Generic.PrimitiveField v.value) (n : ℕ) :
    Submodule.span ℚ (Set.range (stageQuotientFamily v ds hnorm n)) =
      Closure.stages (k := ℚ) (Set.range (fun i => Tangent.quotientProjection
        (Tangent.tangentIdeal (generated ds) v.value hnorm) (inputFamily ds i))) n := by
  apply Submodule.map_injective_of_injective
    (Tangent.transverseCoordinateMap_injective (generated ds) v.value hnorm hv)
  rw [Submodule.map_span, ← Set.range_comp']
  change listSpan (k := ℚ) (determinantValue v) (stage v ds n) = _
  rw [stage_span v ds hnorm hv n,
    Tangent.determinantClosureStage_eq_map_quotientStage (generated ds) v.value hnorm hv]

/-- The independent retained count is the exact rank of every determinant stage. -/
theorem stage_finrank (v : FieldData) (ds : List FieldData)
    (hnorm : Tangent.NormalizedBy (generated ds) v.value)
    (hv : Generic.PrimitiveField v.value) (n : ℕ) :
    Module.finrank ℚ
      (Tangent.determinantClosureStage (generated ds) v.value (inputFamily ds) n) =
      (stage v ds n).length := by
  rw [← stage_span v ds hnorm hv n]
  exact (finrank_span_eq_card (stage_independent v ds n)).trans (Fintype.card_fin _)

end
end Closure.PlanarTransverseQuotient
