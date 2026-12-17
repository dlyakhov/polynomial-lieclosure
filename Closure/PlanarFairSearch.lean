module

public import Closure.PlanarFourCertificateCompleteness

@[expose] public section

/-! Stage38C: the fair outer loop, separated from the certificate coding
problem. The completeness hypothesis is deliberately explicit. -/
namespace Closure.PlanarFairSearch
open Closure.PlanarPolynomial (FieldData)
open Closure.PlanarUnifiedCertificate (Kind Valid)

/-- Every code up to the budget is examined, with no early negative conclusion. -/
def prefixCheck (test : ℕ → Bool) : ℕ → Bool
  | 0 => test 0
  | n+1 => prefixCheck test n || test (n+1)

theorem prefix_eq_true_iff (test : ℕ → Bool) (n : ℕ) :
    prefixCheck test n = true ↔ ∃ k ≤ n, test k = true := by
  induction n with
  | zero => simp [prefixCheck]
  | succ n ih =>
      rw [prefixCheck, Bool.or_eq_true, ih]
      constructor
      · rintro (⟨k,hk,ht⟩ | ht)
        · exact ⟨k,Nat.le_succ_of_le hk,ht⟩
        · exact ⟨n+1,le_rfl,ht⟩
      · rintro ⟨k,hk,ht⟩
        by_cases h : k ≤ n
        · exact Or.inl ⟨k,h,ht⟩
        · have he : k = n+1 := by omega
          exact Or.inr (he ▸ ht)

inductive Answer where
  | pending
  | finite (basis : List FieldData)
  | infinite

/-- A single total round for a supplied total Boolean negative checker. -/
def round (ds : List FieldData) (test : ℕ → Bool) (budget : ℕ) : Answer :=
  match PlanarPolynomialClosure.check ds budget with
  | .closed bs => .finite bs
  | .pending _ => if prefixCheck test budget then .infinite else .pending

def decisive : Answer → Prop
  | .pending => False
  | .finite _ => True
  | .infinite => True

instance (a : Answer) : Decidable (decisive a) := by
  cases a <;> unfold decisive <;> infer_instance

/-- The accepted finite checker cannot return a false finite result. -/
theorem finite_sound (ds : List FieldData) (test : ℕ → Bool) (n : ℕ)
    (bs : List FieldData) (h : round ds test n = .finite bs) :
    FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) ∧
      Module.finrank ℚ (PlanarPolynomialClosure.generated ds) = bs.length := by
  unfold round at h
  split at h
  · rename_i b he
    cases h
    exact (PlanarPolynomialClosure.check_closed_sound ds n bs he).2.2
  · split at h <;> contradiction

/-- A negative result is valid only through a sound finite test. -/
theorem infinite_sound (ds : List FieldData) (test : ℕ → Bool)
    (hs : ∀ code, test code = true → ∃ kind : Kind, Valid ds kind)
    (n : ℕ) (h : round ds test n = .infinite) :
    ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) := by
  unfold round at h
  split at h
  · contradiction
  · split at h
    · rename_i ht
      obtain ⟨k,_,hk⟩ := (prefix_eq_true_iff test n).mp ht
      obtain ⟨kind,hv⟩ := hs k hk
      exact PlanarUnifiedCertificate.sound ds kind hv
    · contradiction

/-- Positive termination needs no completeness assumption about the four
negative formats. -/
theorem finite_eventually (ds : List FieldData) (test : ℕ → Bool)
    (hf : FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds)) :
    ∃ n bs, round ds test n = .finite bs := by
  obtain ⟨n,bs,h⟩ := (PlanarPolynomialClosure.exists_closed_iff_finiteDimensional ds).mpr hf
  exact ⟨n,bs,by simp [round,h]⟩

/-- Once a valid negative code exists, increasing the budget is sufficient.
The checker's completeness is NOT proved by this scheduling lemma. -/
theorem infinite_eventually_of_hit (ds : List FieldData) (test : ℕ → Bool)
    (hi : ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds))
    {n : ℕ} (ht : test n = true) : round ds test n = .infinite := by
  have hp := (prefix_eq_true_iff test n).mpr ⟨n,le_rfl,ht⟩
  unfold round
  split
  · rename_i bs he
    exact (hi (PlanarPolynomialClosure.check_closed_sound ds n bs he).2.2.1).elim
  · simp [hp]

/-- The remaining totality obligation is precisely effective coverage of
infinite inputs. This theorem is conditional on that obligation. -/
theorem eventually_decisive (ds : List FieldData) (test : ℕ → Bool)
    (hc : (¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds)) →
      ∃ k, test k = true) : ∃ n, decisive (round ds test n) := by
  classical
  by_cases hf : FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds)
  · obtain ⟨n,bs,h⟩ := finite_eventually ds test hf
    exact ⟨n,by simp [h,decisive]⟩
  · obtain ⟨n,h⟩ := hc hf
    exact ⟨n,by simp [infinite_eventually_of_hit ds test hf h,decisive]⟩

/-- An executable unbounded search, with its termination obligation exposed
as a proposition. The coverage proof is erased during evaluation. -/
def firstBudget (ds : List FieldData) (test : ℕ → Bool)
    (hc : (¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds)) →
      ∃ k, test k = true) : ℕ :=
  Nat.find (eventually_decisive ds test hc)

def solve (ds : List FieldData) (test : ℕ → Bool)
    (hc : (¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds)) →
      ∃ k, test k = true) : Answer :=
  round ds test (firstBudget ds test hc)

theorem solve_decisive (ds : List FieldData) (test : ℕ → Bool)
    (hc : (¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds)) →
      ∃ k, test k = true) : decisive (solve ds test hc) :=
  Nat.find_spec (eventually_decisive ds test hc)

/-- No earlier budget is skipped by the actual recursive search. -/
theorem before_firstBudget (ds : List FieldData) (test : ℕ → Bool)
    (hc : (¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds)) →
      ∃ k, test k = true) (n : ℕ) (hn : n < firstBudget ds test hc) :
    round ds test n = .pending := by
  have h := Nat.find_min (eventually_decisive ds test hc) hn
  cases he : round ds test n <;> simp_all [decisive]

theorem solve_infinite_iff (ds : List FieldData) (test : ℕ → Bool)
    (hs : ∀ code, test code = true → ∃ kind : Kind, Valid ds kind)
    (hc : (¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds)) →
      ∃ k, test k = true) :
    solve ds test hc = .infinite ↔
      ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) := by
  constructor
  · exact infinite_sound ds test hs (firstBudget ds test hc)
  · intro hi
    have hd := solve_decisive ds test hc
    cases he : solve ds test hc with
    | pending => simp [he,decisive] at hd
    | finite bs => exact (hi (finite_sound ds test _ bs he).1).elim
    | infinite => rfl

theorem solve_finite_iff (ds : List FieldData) (test : ℕ → Bool)
    (hs : ∀ code, test code = true → ∃ kind : Kind, Valid ds kind)
    (hc : (¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds)) →
      ∃ k, test k = true) :
    (∃ bs, solve ds test hc = .finite bs) ↔
      FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) := by
  constructor
  · rintro ⟨bs,hb⟩
    exact (finite_sound ds test _ bs hb).1
  · intro hf
    have hd := solve_decisive ds test hc
    cases he : solve ds test hc with
    | pending => simp [he,decisive] at hd
    | finite bs => exact ⟨bs,rfl⟩
    | infinite => exact ((solve_infinite_iff ds test hs hc).mp he hf).elim

end Closure.PlanarFairSearch
