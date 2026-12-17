module

public import Closure.PlanarPrimitiveConstruction
public import Closure.PlanarDirectionDiscovery

@[expose] public section

/-!
# Complete automatic preparation for rational rank at most one

Pairwise zero determinants of the original generators are exactly checked.
For a nonzero family the primitive part of its first nonzero generator is a
common direction. The zero family uses the vertical constant direction.
The resulting direction is normalized by the entire generated algebra.
-/

namespace Closure.PlanarRankOnePreparation

open Closure.PlanarPolynomial
open Closure.PlanarDirectionTests
open Closure.PlanarDirectionEncoding (Candidate)

/-- Rank at most one over the rational function field, tested on the original input. -/
def rankOneTest (ds : List FieldData) : Bool :=
  ds.all fun d => ds.all fun e => polynomialZero (determinant d e)

def firstNonzero (ds : List FieldData) : Option FieldData :=
  ds.find? fun d => !fieldZero d

/-- A primitive direction for the zero algebra, with an executable certificate. -/
def verticalCandidate : Candidate :=
  ⟨⟨[], [ExecutablePolynomial.one]⟩,
    ⟨[], [ExecutablePolynomial.one], [], [ExecutablePolynomial.one],
      ExecutablePolynomial.one, ExecutablePolynomial.one⟩⟩

def factorCandidate (c : PlanarPrimitiveFactor.Data) : Candidate :=
  ⟨c.direction,c.evidence⟩

/-- This is total. Its general primitive-extraction fallback is a reference search. -/
def prepare (ds : List FieldData) : Option Candidate :=
  if rankOneTest ds then
    match firstNonzero ds with
    | none => some verticalCandidate
    | some w => (PlanarPrimitiveFactor.primitivePart w).map factorCandidate
  else none

theorem verticalCandidate_checked :
    PlanarPrimitiveCertificate.check verticalCandidate.direction verticalCandidate.evidence = true := by
  rw [PlanarPrimitiveCertificate.check_eq_true_iff]
  simp [verticalCandidate, decode]

noncomputable section

theorem rankOneTest_eq_true_iff (ds : List FieldData) :
    rankOneTest ds = true ↔ ∀ d ∈ ds, ∀ e ∈ ds,
      Generic.polynomialDeterminant d.value e.value = 0 := by
  simp [rankOneTest, List.all_eq_true, polynomialZero_eq_true_iff, determinant_value]

theorem firstNonzero_sound (ds : List FieldData) (w : FieldData)
    (h : firstNonzero ds = some w) : w ∈ ds ∧ w.value ≠ 0 := by
  refine ⟨List.mem_of_find?_eq_some h,?_⟩
  exact (fieldZero_eq_false_iff w).mp (by simpa using List.find?_some h)

theorem firstNonzero_eq_none_iff (ds : List FieldData) :
    firstNonzero ds = none ↔ ∀ d ∈ ds, d.value = 0 := by
  simp [firstNonzero, List.find?_eq_none, fieldZero_eq_true_iff]

theorem determinant_smul_left (f : Generic.Poly ℚ) (v d : Generic.PolyDer ℚ) :
    Generic.polynomialDeterminant (f • v) d = f * Generic.polynomialDeterminant v d := by
  simp only [Generic.polynomialDeterminant, Derivation.smul_apply, smul_eq_mul]
  ring

/-- A common scalar direction of all generators normalizes their generated algebra. -/
theorem accept_of_tangent_inputs (ds : List FieldData) (c : Candidate)
    (hc : PlanarPrimitiveCertificate.check c.direction c.evidence = true)
    (ht : ∀ d ∈ ds, Tangent.IsTangent c.direction.value d.value) :
    PlanarDirectionDiscovery.accept ds c = true := by
  have hp := PlanarPrimitiveCertificate.check_sound c.direction c.evidence hc
  have hn := PlanarPrimitiveCertificate.check_nonzero c.direction c.evidence hc
  have hall : allNormalizes ds c.direction = true :=
    (allNormalizes_eq_true_iff ds c.direction hp).mpr fun d hd =>
      Tangent.tangent_le_normalizer c.direction.value (ht d hd)
  simp only [PlanarDirectionDiscovery.accept, Bool.and_eq_true, candidateCheck,
    Bool.not_eq_true_eq_eq_false, fieldZero_eq_false_iff]
  exact ⟨hc,hn,hall⟩

/-- A checked primitive part of any nonzero rank-one generator is suitable for all inputs. -/
theorem factorCandidate_accept (ds : List FieldData) (w : FieldData)
    (c : PlanarPrimitiveFactor.Data) (hc : PlanarPrimitiveFactor.check w c = true)
    (hw : w ∈ ds) (hrank : rankOneTest ds = true) :
    PlanarDirectionDiscovery.accept ds (factorCandidate c) = true := by
  obtain ⟨_,hp,_,hg,he⟩ := PlanarPrimitiveFactor.check_sound w c hc
  have hcert := ((PlanarPrimitiveFactor.check_eq_true_iff w c).mp hc).2.2
  apply accept_of_tangent_inputs ds (factorCandidate c) hcert
  intro d hd
  apply (Tangent.tangent_iff_determinant_eq_zero hp).mpr
  have hdet := (rankOneTest_eq_true_iff ds).mp hrank w hw d hd
  rw [he, determinant_smul_left] at hdet
  exact (mul_eq_zero.mp hdet).resolve_left hg

theorem verticalCandidate_accept (ds : List FieldData)
    (hz : ∀ d ∈ ds, d.value = 0) :
    PlanarDirectionDiscovery.accept ds verticalCandidate = true := by
  apply accept_of_tangent_inputs ds verticalCandidate verticalCandidate_checked
  intro d hd
  exact ⟨0,by simp [hz d hd]⟩

/-- Every result of the rank-one branch carries the same checked direction contract. -/
theorem prepare_accepts (ds : List FieldData) (c : Candidate)
    (h : prepare ds = some c) : PlanarDirectionDiscovery.accept ds c = true := by
  unfold prepare at h
  split_ifs at h with hrank
  · cases hw : firstNonzero ds with
    | none =>
        simp only [hw] at h
        cases h
        exact verticalCandidate_accept ds ((firstNonzero_eq_none_iff ds).mp hw)
    | some w =>
        simp only [hw] at h
        cases hpart : PlanarPrimitiveFactor.primitivePart w with
        | none => simp [hpart] at h
        | some p =>
            simp only [hpart, Option.map_some, Option.some.injEq] at h
            subst c
            exact factorCandidate_accept ds w p
              (PlanarPrimitiveFactor.primitivePart_checked w p hpart)
              (firstNonzero_sound ds w hw).1 hrank

/-- Precisely the rational-rank-at-most-one inputs are handled by this complete branch. -/
theorem prepare_exists_iff (ds : List FieldData) :
    (∃ c, prepare ds = some c) ↔ rankOneTest ds = true := by
  constructor
  · rintro ⟨c,h⟩
    by_contra hrank
    simp [prepare, hrank] at h
  · intro hrank
    cases hw : firstNonzero ds with
    | none => exact ⟨verticalCandidate,by simp [prepare, hrank, hw]⟩
    | some w =>
        obtain ⟨p,hp⟩ := (PlanarPrimitiveFactor.primitivePart_exists_iff w).mpr
          (firstNonzero_sound ds w hw).2
        exact ⟨factorCandidate p,by simp [prepare, hrank, hw, hp]⟩

theorem prepare_sound (ds : List FieldData) (c : Candidate)
    (h : prepare ds = some c) :
    PlanarDirectionDiscovery.ValidDirection ds c.direction.value :=
  PlanarDirectionDiscovery.accept_sound ds c (prepare_accepts ds c h)

/-- The whole algebra is tangent for a rank-one result, not only its input list. -/
theorem prepare_generated_tangent (ds : List FieldData) (c : Candidate)
    (h : prepare ds = some c) :
    ∀ D ∈ PlanarPolynomialClosure.generated ds, Tangent.IsTangent c.direction.value D := by
  have hall : ∀ d ∈ ds, Tangent.IsTangent c.direction.value d.value := by
    unfold prepare at h
    split_ifs at h with hrank
    · cases hw : firstNonzero ds with
      | none =>
          intro d hd
          exact ⟨0,by simp [(firstNonzero_eq_none_iff ds).mp hw d hd]⟩
      | some w =>
          cases hpart : PlanarPrimitiveFactor.primitivePart w with
          | none => simp [hw, hpart] at h
          | some p =>
              simp only [hw, hpart, Option.map_some, Option.some.injEq] at h
              subst c
              obtain ⟨_,hprim,_,hg,he⟩ := PlanarPrimitiveFactor.check_sound w p
                (PlanarPrimitiveFactor.primitivePart_checked w p hpart)
              intro d hd
              apply (Tangent.tangent_iff_determinant_eq_zero hprim).mpr
              have hdet := (rankOneTest_eq_true_iff ds).mp hrank w
                (firstNonzero_sound ds w hw).1 d hd
              rw [he, determinant_smul_left] at hdet
              exact (mul_eq_zero.mp hdet).resolve_left hg
  have hle : PlanarPolynomialClosure.generated ds ≤ Tangent.tangentAlgebra c.direction.value := by
    apply LieSubalgebra.lieSpan_le.mpr
    intro D hD
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hD
    exact hall d hd
  exact fun D hD => hle hD

end
end Closure.PlanarRankOnePreparation
