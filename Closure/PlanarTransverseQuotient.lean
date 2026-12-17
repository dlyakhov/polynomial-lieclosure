module

public import Closure.PlanarTransverseQuotientStages
public import Closure.PlanarDirectionDiscovery

@[expose] public section

/-!
# Complete automatic classification of the transverse quotient

For a certified primitive normalized direction, the third compressed stage
decides the actual quotient by the tangent ideal. A retained count at most
three gives a basis of the whole quotient and its exact dimension. A larger
count gives independent determinant witnesses and proves that the original
generated algebra is infinite dimensional. There is no pending quotient case.
-/

namespace Closure.PlanarTransverseQuotient

open Closure.PlanarPolynomial (FieldData)
open Closure.GreedyBasis (family listSpan)

/-- The finite answer concerns the quotient by the tangent ideal. -/
inductive Result where
  | finiteBasis (basis : List FieldData) (dimension : ℕ)
  | infiniteWitnesses (witnesses : List FieldData)

/-- Two adjoint expansions and exact determinant compression always terminate.
Correct classification requires a primitive direction normalized by the inputs. -/
def check (v : FieldData) (ds : List FieldData) : Result :=
  let bs := basisCandidates v ds
  if bs.length ≤ 3 then .finiteBasis bs bs.length else .infiniteWitnesses bs

theorem check_finite_iff (v : FieldData) (ds bs : List FieldData) (d : ℕ) :
    check v ds = .finiteBasis bs d ↔
      basisCandidates v ds = bs ∧ d = bs.length ∧ bs.length ≤ 3 := by
  unfold check
  dsimp only
  split_ifs with hsmall
  · constructor
    · intro h
      cases h
      exact ⟨rfl,rfl,hsmall⟩
    · rintro ⟨rfl,rfl,_⟩
      rfl
  · constructor
    · intro h
      cases h
    · rintro ⟨hbs,_,hsize⟩
      exact (hsmall (by simpa only [hbs] using hsize)).elim

theorem check_infinite_iff (v : FieldData) (ds bs : List FieldData) :
    check v ds = .infiniteWitnesses bs ↔
      basisCandidates v ds = bs ∧ 3 < bs.length := by
  unfold check
  dsimp only
  split_ifs with hsmall
  · constructor
    · intro h
      cases h
    · rintro ⟨hbs,hlarge⟩
      have hn : 3 < (basisCandidates v ds).length := by simpa only [hbs] using hlarge
      omega
  · constructor
    · intro h
      cases h
      exact ⟨rfl, Nat.lt_of_not_ge hsmall⟩
    · rintro ⟨rfl,_⟩
      rfl

noncomputable section

/-- The actual quotient whose classes the computed lists represent. -/
abbrev Quotient (v : FieldData) (ds : List FieldData)
    (hnorm : Tangent.NormalizedBy (generated ds) v.value) :=
  (generated ds) ⧸ Tangent.tangentIdeal (generated ds) v.value hnorm

/-- The two-step compressed count is an exact finiteness criterion, without ambient finiteness. -/
theorem finiteDimensional_iff_length (v : FieldData) (ds : List FieldData)
    (hnorm : Tangent.NormalizedBy (generated ds) v.value)
    (hv : Generic.PrimitiveField v.value) :
    FiniteDimensional ℚ (Quotient v ds hnorm) ↔ (basisCandidates v ds).length ≤ 3 := by
  rw [Tangent.tangent_quotient_finiteDimensional_iff_thirdDeterminantStage_le_three
    (generated ds) v.value hnorm hv (inputFamily ds) (inputFamily_generates ds)]
  rw [stage_finrank v ds hnorm hv 2]
  rfl

private theorem thirdStage_eq_generated_of_finrank_le_three
    {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (S : Set L) (hS : S.Finite)
    (hthird : Module.finrank k (Closure.stages (k := k) S 2) ≤ 3) :
    Closure.stages (k := k) S 2 = (LieSubalgebra.lieSpan k L S).toSubmodule := by
  let : FiniteDimensional k (Closure.stages (k := k) S 2) :=
    Closure.stages_finiteDimensional S hS 2
  let : FiniteDimensional k (Closure.stages (k := k) S 0) :=
    Submodule.finiteDimensional_of_le ((Closure.stages_mono S 0).trans (Closure.stages_mono S 1))
  apply le_antisymm (Closure.stages_le_lieSpan S 2)
  by_cases hfirst : 2 ≤ Module.finrank k (Closure.stages (k := k) S 0)
  · rcases Closure.low_dimension_forces_early_stabilization S hfirst hthird with h | h
    · rw [Closure.stages_stabilize_exact S 0 h]
      exact (Closure.stages_mono S 0).trans (Closure.stages_mono S 1)
    · rw [Closure.stages_stabilize_exact S 1 h]
      exact Closure.stages_mono S 1
  · rw [Closure.lieSpan_eq_firstStage_of_finrank_le_one S (by omega)]
    exact (Closure.stages_mono S 0).trans (Closure.stages_mono S 1)

/-- In the finite branch the third stage already spans the whole actual quotient. -/
theorem finite_span (v : FieldData) (ds : List FieldData)
    (hnorm : Tangent.NormalizedBy (generated ds) v.value)
    (hv : Generic.PrimitiveField v.value) (hsmall : (basisCandidates v ds).length ≤ 3) :
    Submodule.span ℚ (Set.range (stageQuotientFamily v ds hnorm 2)) = ⊤ := by
  let X := fun i => Tangent.quotientProjection
    (Tangent.tangentIdeal (generated ds) v.value hnorm) (inputFamily ds i)
  have hgen : LieSubalgebra.lieSpan ℚ (Quotient v ds hnorm) (Set.range X) = ⊤ :=
    Closure.lieSpan_range_comp_eq_top_of_surjective
      (Tangent.quotientProjection (Tangent.tangentIdeal (generated ds) v.value hnorm))
      (Tangent.quotientProjection_surjective _) (inputFamily ds) (inputFamily_generates ds)
  have hthird : Module.finrank ℚ (Closure.stages (k := ℚ) (Set.range X) 2) ≤ 3 := by
    rw [← stage_quotient_span v ds hnorm hv 2]
    rw [finrank_span_eq_card (stage_quotient_independent v ds hnorm hv 2), Fintype.card_fin]
    exact hsmall
  have hs := thirdStage_eq_generated_of_finrank_le_three (Set.range X) (Set.finite_range X) hthird
  rw [hgen, LieSubalgebra.top_toSubmodule] at hs
  rw [stage_quotient_span v ds hnorm hv 2]
  exact hs

/-- The automatically produced lifts satisfy all input and bracket relations in the quotient. -/
theorem finite_test (v : FieldData) (ds : List FieldData)
    (hnorm : Tangent.NormalizedBy (generated ds) v.value)
    (hv : Generic.PrimitiveField v.value) (hsmall : (basisCandidates v ds).length ≤ 3) :
    Tangent.DeterminantQuotientTest (generated ds) v.value (inputFamily ds) (stageFamily v ds 2) :=
  (Tangent.determinant_test_iff_quotient_span (generated ds) v.value hnorm hv
    (inputFamily ds) (stageFamily v ds 2) (inputFamily_generates ds)).mpr
      (finite_span v ds hnorm hv hsmall)

/-- A basis of the actual quotient consisting exactly of the computed raw lifts' classes. -/
def finiteBasis (v : FieldData) (ds : List FieldData)
    (hnorm : Tangent.NormalizedBy (generated ds) v.value)
    (hv : Generic.PrimitiveField v.value) (hsmall : (basisCandidates v ds).length ≤ 3) :
    Module.Basis (Fin (basisCandidates v ds).length) ℚ (Quotient v ds hnorm) :=
  Tangent.tangentQuotientBasisOfTest (generated ds) v.value hnorm hv
    (inputFamily ds) (stageFamily v ds 2) (inputFamily_generates ds)
    (finite_test v ds hnorm hv hsmall) (stage_independent v ds 2)

@[simp] theorem finiteBasis_apply (v : FieldData) (ds : List FieldData)
    (hnorm : Tangent.NormalizedBy (generated ds) v.value)
    (hv : Generic.PrimitiveField v.value) (hsmall : (basisCandidates v ds).length ≤ 3)
    (i : Fin (basisCandidates v ds).length) :
    finiteBasis v ds hnorm hv hsmall i = stageQuotientFamily v ds hnorm 2 i :=
  Tangent.tangentQuotientBasisOfTest_apply (generated ds) v.value hnorm hv
    (inputFamily ds) (stageFamily v ds 2) (inputFamily_generates ds)
    (finite_test v ds hnorm hv hsmall) (stage_independent v ds 2) i

theorem finite_finrank (v : FieldData) (ds : List FieldData)
    (hnorm : Tangent.NormalizedBy (generated ds) v.value)
    (hv : Generic.PrimitiveField v.value) (hsmall : (basisCandidates v ds).length ≤ 3) :
    Module.finrank ℚ (Quotient v ds hnorm) = (basisCandidates v ds).length := by
  simpa using Module.finrank_eq_card_basis (finiteBasis v ds hnorm hv hsmall)

/-- The finite answer gives an independent quotient basis and its exact dimension. -/
theorem check_finite_sound (v : FieldData) (ds bs : List FieldData) (d : ℕ)
    (hnorm : Tangent.NormalizedBy (generated ds) v.value)
    (hv : Generic.PrimitiveField v.value) (h : check v ds = .finiteBasis bs d) :
    LinearIndependent ℚ (family (determinantValue v) bs) ∧
      (∀ b ∈ bs, b.value ∈ generated ds) ∧
      FiniteDimensional ℚ (Quotient v ds hnorm) ∧
      Module.finrank ℚ (Quotient v ds hnorm) = d ∧ d = bs.length ∧ d ≤ 3 := by
  obtain ⟨rfl,rfl,hsmall⟩ := (check_finite_iff v ds bs d).mp h
  exact ⟨stage_independent v ds 2, stage_mem_generated v ds 2,
    (finiteDimensional_iff_length v ds hnorm hv).mpr hsmall,
    finite_finrank v ds hnorm hv hsmall, rfl, hsmall⟩

/-- Raw determinant lists and their semantic coordinate family have the same span. -/
theorem determinant_listSpan (v : FieldData) (bs : List FieldData) :
    listSpan (k := ℚ) PlanarPolynomial.polynomialValue (bs.map (PlanarDirectionTests.determinant v)) =
      listSpan (determinantValue v) bs := by
  simp only [GreedyBasis.listSpan_eq_span_map, List.map_map, Function.comp_def,
    PlanarDirectionTests.determinant_value]
  rfl

/-- Every algebra element has coordinates in the automatically computed quotient basis. -/
theorem finite_determinant_mem_span (v : FieldData) (ds bs : List FieldData) (dimension : ℕ)
    (hnorm : Tangent.NormalizedBy (generated ds) v.value)
    (hv : Generic.PrimitiveField v.value) (h : check v ds = .finiteBasis bs dimension)
    (d : FieldData) (hd : d.value ∈ generated ds) :
    PlanarPolynomial.polynomialValue (PlanarDirectionTests.determinant v d) ∈
      listSpan (k := ℚ) PlanarPolynomial.polynomialValue
        (bs.map (PlanarDirectionTests.determinant v)) := by
  obtain ⟨rfl,rfl,hsmall⟩ := (check_finite_iff v ds bs dimension).mp h
  rw [determinant_listSpan, PlanarDirectionTests.determinant_value]
  change Generic.polynomialDeterminant v.value d.value ∈
    Submodule.span ℚ (Set.range (fun i => Generic.polynomialDeterminant v.value
      ((stageFamily v ds 2 i : generated ds) : Generic.PolyDer ℚ)))
  apply (Tangent.quotient_mem_span_iff_determinants (generated ds) v.value hnorm hv
    (stageFamily v ds 2) ⟨d.value,hd⟩).mp
  change Tangent.quotientProjection (Tangent.tangentIdeal (generated ds) v.value hnorm)
    ⟨d.value,hd⟩ ∈ Submodule.span ℚ (Set.range (stageQuotientFamily v ds hnorm 2))
  rw [finite_span v ds hnorm hv hsmall]
  trivial

/-- A count above three proves that the quotient is infinite dimensional. -/
theorem infinite_quotient (v : FieldData) (ds : List FieldData)
    (hnorm : Tangent.NormalizedBy (generated ds) v.value)
    (hv : Generic.PrimitiveField v.value) (hlarge : 3 < (basisCandidates v ds).length) :
    ¬ FiniteDimensional ℚ (Quotient v ds hnorm) := by
  intro hfd
  have hn := (finiteDimensional_iff_length v ds hnorm hv).mp hfd
  omega

/-- The negative answer includes independent determinant witnesses in the input algebra. -/
theorem check_infinite_sound (v : FieldData) (ds bs : List FieldData)
    (hnorm : Tangent.NormalizedBy (generated ds) v.value)
    (hv : Generic.PrimitiveField v.value) (h : check v ds = .infiniteWitnesses bs) :
    3 < bs.length ∧ LinearIndependent ℚ (family (determinantValue v) bs) ∧
      (∀ b ∈ bs, b.value ∈ generated ds) ∧
      ¬ FiniteDimensional ℚ (Quotient v ds hnorm) ∧
      ¬ FiniteDimensional ℚ (generated ds) := by
  obtain ⟨rfl,hlarge⟩ := (check_infinite_iff v ds bs).mp h
  have hq := infinite_quotient v ds hnorm hv hlarge
  refine ⟨hlarge,stage_independent v ds 2,stage_mem_generated v ds 2,hq,?_⟩
  intro hA
  let := hA
  exact hq (by infer_instance)

/-- Exactly the finite quotients produce a finite-basis answer. -/
theorem exists_finite_iff (v : FieldData) (ds : List FieldData)
    (hnorm : Tangent.NormalizedBy (generated ds) v.value)
    (hv : Generic.PrimitiveField v.value) :
    (∃ bs d, check v ds = .finiteBasis bs d) ↔ FiniteDimensional ℚ (Quotient v ds hnorm) := by
  constructor
  · rintro ⟨bs,d,h⟩
    exact (check_finite_sound v ds bs d hnorm hv h).2.2.1
  · intro hfd
    have hn := (finiteDimensional_iff_length v ds hnorm hv).mp hfd
    exact ⟨basisCandidates v ds,(basisCandidates v ds).length,by simp [check,hn]⟩

/-- A Stage 27 accepted direction supplies every premise of the exact quotient criterion. -/
theorem finiteDimensional_iff_length_of_accept (ds : List FieldData)
    (c : PlanarDirectionEncoding.Candidate) (h : PlanarDirectionDiscovery.accept ds c = true) :
    FiniteDimensional ℚ (Quotient c.direction ds (PlanarDirectionDiscovery.accept_sound ds c h).2.2) ↔
      (basisCandidates c.direction ds).length ≤ 3 :=
  finiteDimensional_iff_length c.direction ds (PlanarDirectionDiscovery.accept_sound ds c h).2.2
    (PlanarDirectionDiscovery.accept_sound ds c h).2.1

end
end Closure.PlanarTransverseQuotient
