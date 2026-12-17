module

public import Closure.PlanarDirectionEncoding
public import Closure.PlanarDirectionTests

@[expose] public section

/-!
# Certified bounded discovery of invariant polynomial directions

The enumeration contains finite rational coefficient data for both the
candidate direction and its primitive certificate. Every accepted result
is a nonzero primitive direction normalized by the full input algebra.
Failure of a finite prefix means only that this prefix contained no accepted
certificate. It is not a proof that an invariant direction does not exist.
-/

namespace Closure.PlanarDirectionDiscovery

open Closure.PlanarPolynomial (FieldData)
open Closure.PlanarDirectionEncoding (Candidate candidateAt)

/-- Verify primitive evidence and normalization on every original input field. -/
def accept (ds : List FieldData) (c : Candidate) : Bool :=
  PlanarPrimitiveCertificate.check c.direction c.evidence &&
    PlanarDirectionTests.candidateCheck ds c.direction

/-- One exact checked code, skipping invalid encodings or certificates. -/
def checkedAt (ds : List FieldData) (n : ℕ) : Option Candidate :=
  match candidateAt n with
  | none => none
  | some c => if accept ds c then some c else none

/-- Inspect exactly a bounded interval of natural certificate codes. -/
def searchFrom (ds : List FieldData) : ℕ → ℕ → Option Candidate
  | _, 0 => none
  | start, fuel + 1 =>
      match checkedAt ds start with
      | some c => some c
      | none => searchFrom ds (start + 1) fuel

/-- Search codes strictly below `limit`; no a priori degree bound is assumed. -/
def search (ds : List FieldData) (limit : ℕ) : Option Candidate :=
  searchFrom ds 0 limit

theorem checkedAt_sound (ds : List FieldData) (n : ℕ) (c : Candidate)
    (h : checkedAt ds n = some c) : candidateAt n = some c ∧ accept ds c = true := by
  unfold checkedAt at h
  cases hc : candidateAt n with
  | none => simp [hc] at h
  | some d =>
      simp only [hc] at h
      split_ifs at h with hd
      · cases h
        exact ⟨rfl,hd⟩

theorem checkedAt_of_accept (ds : List FieldData) (n : ℕ) (c : Candidate)
    (hc : candidateAt n = some c) (ha : accept ds c = true) : checkedAt ds n = some c := by
  simp [checkedAt,hc,ha]

/-- Every returned candidate was accepted at an index in the searched interval. -/
theorem searchFrom_result (ds : List FieldData) (start fuel : ℕ) (c : Candidate)
    (h : searchFrom ds start fuel = some c) :
    accept ds c = true ∧ ∃ n, start ≤ n ∧ n < start + fuel ∧ candidateAt n = some c := by
  induction fuel generalizing start with
  | zero => simp [searchFrom] at h
  | succ fuel ih =>
      cases hc : checkedAt ds start with
      | some d =>
          simp only [searchFrom,hc] at h
          cases h
          obtain ⟨hcode,ha⟩ := checkedAt_sound ds start c hc
          exact ⟨ha,start,le_rfl,by omega,hcode⟩
      | none =>
          simp only [searchFrom,hc] at h
          obtain ⟨ha,n,hn,hn',hcode⟩ := ih (start+1) h
          exact ⟨ha,n,by omega,by omega,hcode⟩

/-- The bounded search succeeds precisely when its interval contains an accepted code. -/
theorem searchFrom_exists_iff (ds : List FieldData) (start fuel : ℕ) :
    (∃ c, searchFrom ds start fuel = some c) ↔
      ∃ n, start ≤ n ∧ n < start + fuel ∧ ∃ c, checkedAt ds n = some c := by
  induction fuel generalizing start with
  | zero =>
      simp [searchFrom]
      intro n hlo hhi
      omega
  | succ fuel ih =>
      cases hc : checkedAt ds start with
      | some c =>
          constructor
          · intro _
            exact ⟨start,le_rfl,by omega,c,hc⟩
          · intro _
            exact ⟨c,by simp [searchFrom,hc]⟩
      | none =>
          simp only [searchFrom,hc]
          constructor
          · intro h
            obtain ⟨n,hn,hn',c,hc'⟩ := (ih (start+1)).mp h
            exact ⟨n,by omega,by omega,c,hc'⟩
          · rintro ⟨n,hn,hn',c,hc'⟩
            have hne : n ≠ start := by
              intro he
              subst n
              rw [hc] at hc'
              cases hc'
            exact (ih (start+1)).mpr ⟨n,by omega,by omega,c,hc'⟩

/-- All fields in a successful public answer carry accepted checked evidence. -/
theorem search_accepts (ds : List FieldData) (limit : ℕ) (c : Candidate)
    (h : search ds limit = some c) : accept ds c = true :=
  (searchFrom_result ds 0 limit c h).1

/-- Every accepted certificate is reached once its code lies in the inspected prefix. -/
theorem search_complete_of_code (ds : List FieldData) (n : ℕ) (c : Candidate)
    (hc : candidateAt n = some c) (ha : accept ds c = true) :
    ∃ d, search ds (n+1) = some d :=
  (searchFrom_exists_iff ds 0 (n+1)).mpr
    ⟨n,Nat.zero_le _,by omega,c,checkedAt_of_accept ds n c hc ha⟩

/-- Every fixed accepted raw certificate has a sufficient finite search limit. -/
theorem search_complete_of_candidate (ds : List FieldData) (c : Candidate)
    (ha : accept ds c = true) : ∃ limit d, search ds limit = some d := by
  obtain ⟨n,hn⟩ := PlanarDirectionEncoding.candidateAt_surjective c
  obtain ⟨d,hd⟩ := search_complete_of_code ds n c hn ha
  exact ⟨n+1,d,hd⟩

/-- Exhaustive certificate completeness, without a global direction-existence assumption. -/
theorem exists_search_iff_exists_certificate (ds : List FieldData) :
    (∃ limit c, search ds limit = some c) ↔
      ∃ v e, PlanarPrimitiveCertificate.check v e = true ∧
        PlanarDirectionTests.candidateCheck ds v = true := by
  constructor
  · rintro ⟨limit,c,h⟩
    exact ⟨c.direction,c.evidence,Bool.and_eq_true_iff.mp (search_accepts ds limit c h)⟩
  · rintro ⟨v,e,hv,hn⟩
    exact search_complete_of_candidate ds ⟨v,e⟩ (Bool.and_eq_true_iff.mpr ⟨hv,hn⟩)

/-- No accepted certificate occurred within a failed finite prefix. -/
theorem search_eq_none_iff (ds : List FieldData) (limit : ℕ) :
    search ds limit = none ↔
      ∀ n < limit, ∀ c, candidateAt n = some c → accept ds c = false := by
  constructor
  · intro h n hn c hc
    apply Bool.eq_false_iff.mpr
    intro ha
    obtain ⟨d,hd⟩ := (searchFrom_exists_iff ds 0 limit).mpr
      ⟨n,Nat.zero_le _,by omega,c,checkedAt_of_accept ds n c hc ha⟩
    change search ds limit = some d at hd
    rw [h] at hd
    cases hd
  · intro hall
    cases h : search ds limit with
    | none => rfl
    | some c =>
        obtain ⟨ha,n,_,hn,hcode⟩ := searchFrom_result ds 0 limit c h
        have hf := hall n (by omega) c hcode
        rw [ha] at hf
        cases hf

noncomputable section

/-- A suitable invariant direction for the actual whole generated Lie algebra. -/
def ValidDirection (ds : List FieldData) (V : Generic.PolyDer ℚ) : Prop :=
  V ≠ 0 ∧ Generic.PrimitiveField V ∧
    Tangent.NormalizedBy (PlanarPolynomialClosure.generated ds) V

/-- Verification produces primitive normalized directions in the original coordinates. -/
theorem accept_sound (ds : List FieldData) (c : Candidate) (h : accept ds c = true) :
    ValidDirection ds c.direction.value := by
  obtain ⟨hp,hn⟩ := Bool.and_eq_true_iff.mp h
  have hprimitive := PlanarPrimitiveCertificate.check_sound c.direction c.evidence hp
  exact ⟨PlanarDirectionTests.candidateCheck_nonzero ds c.direction hn,
    hprimitive,PlanarDirectionTests.candidateCheck_normalizedBy ds c.direction hprimitive hn⟩

/-- Every bounded-search success supplies the full mathematical direction contract. -/
theorem search_sound (ds : List FieldData) (limit : ℕ) (c : Candidate)
    (h : search ds limit = some c) : ValidDirection ds c.direction.value :=
  accept_sound ds c (search_accepts ds limit c h)

/-- When primitive certificates are complete, bounded discovery eventually finds
any existing rational polynomial normalized direction. The hypothesis is the
certificate constructor's completeness, not the answer of the Lie closure problem. -/
theorem exists_search_iff_exists_direction_of_certificate_complete
    (hcomplete : ∀ v : FieldData, Generic.PrimitiveField v.value →
      ∃ e, PlanarPrimitiveCertificate.check v e = true) (ds : List FieldData) :
    (∃ limit c, search ds limit = some c) ↔ ∃ V, ValidDirection ds V := by
  constructor
  · rintro ⟨limit,c,h⟩
    exact ⟨c.direction.value,search_sound ds limit c h⟩
  · rintro ⟨V,hV,hp,hn⟩
    obtain ⟨v,rfl⟩ := FieldData.value_surjective V
    obtain ⟨e,he⟩ := hcomplete v hp
    have hc := (PlanarDirectionTests.candidateCheck_eq_true_iff ds v hp).mpr ⟨hV,hn⟩
    exact (exists_search_iff_exists_certificate ds).mpr ⟨v,e,he,hc⟩

end
end Closure.PlanarDirectionDiscovery
