module

public import Closure.RationalFinitePlace
public import Closure.ExecutablePolynomialMultiplicity
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section

/-!
# Executable verification that a supplied list covers all finite places

Each supplied place carries proofs of monicity and irreducibility. The list
need not be distinct and may contain extra places. Repeatedly stripping all
powers of each supplied polynomial leaves a nonzero constant precisely when
the list contains every irreducible factor of the nonzero input polynomial.

This verifies a proposed complete factor support. It does not discover an
irreducible factorization. All functions used by the check are executable and
terminate by list recursion and the proved extraction bound from Stage 17.
-/

namespace Closure.RationalInputCover

open Polynomial
open Closure.RationalFiniteInput (Place)
open Closure.ExecutablePolynomialMultiplicity

/-- Remove the complete power of each supplied place, in list order. -/
def stripAll : List Place → ℚ[X] → ℚ[X]
  | [], p => p
  | q :: qs, p => stripAll qs (strip q.polynomial p).2

/-- Reject the zero polynomial; accept exactly a constant final cofactor. -/
def covers (qs : List Place) (p : ℚ[X]) : Bool :=
  !RationalResidueRoot.zeroTest p && decide ((stripAll qs p).natDegree = 0)

/-- All irreducible factors of `p` occur, up to associates, in the list. -/
def Covered (qs : List Place) (p : ℚ[X]) : Prop :=
  ∀ r : ℚ[X], Irreducible r → r ∣ p →
    ∃ q ∈ qs, Associated r q.polynomial

@[simp] theorem stripAll_nil (p : ℚ[X]) : stripAll [] p = p := rfl

@[simp] theorem stripAll_cons (q : Place) (qs : List Place) (p : ℚ[X]) :
    stripAll (q :: qs) p = stripAll qs (strip q.polynomial p).2 := rfl

@[simp] theorem stripAll_zero (qs : List Place) : stripAll qs 0 = 0 := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simpa only [stripAll, strip_zero] using ih

theorem stripAll_ne_zero (qs : List Place) (p : ℚ[X]) (hp : p ≠ 0) :
    stripAll qs p ≠ 0 := by
  induction qs generalizing p with
  | nil => exact hp
  | cons q qs ih =>
      exact ih _ (strip_remainder_ne_zero q.polynomial p hp)

/-- Stripping only removes factors. -/
theorem stripAll_dvd (qs : List Place) (p : ℚ[X]) : stripAll qs p ∣ p := by
  induction qs generalizing p with
  | nil => exact dvd_rfl
  | cons q qs ih =>
      have h : (strip q.polynomial p).2 ∣ p := by
        exact ⟨q.polynomial ^ (strip q.polynomial p).1,
          (strip_factorization q.polynomial p).trans (mul_comm _ _)⟩
      exact (ih _).trans h

/-- No supplied place divides the final cofactor of a nonzero input. -/
theorem stripAll_not_dvd_of_mem (qs : List Place) (p : ℚ[X]) (hp : p ≠ 0)
    (q : Place) (hq : q ∈ qs) : ¬ q.polynomial ∣ stripAll qs p := by
  induction qs generalizing p with
  | nil => simp at hq
  | cons r rs ih =>
      rcases List.mem_cons.mp hq with hqr | hqr
      · subst q
        intro hdvd
        exact strip_remainder_not_dvd r.polynomial p r.monic r.natDegree_pos hp
          (hdvd.trans (stripAll_dvd rs _))
      · exact ih _ (strip_remainder_ne_zero r.polynomial p hp) hqr

/-- An irreducible divisor either survives the list or was one of its places. -/
theorem irreducible_dvd_stripAll_or_mem (qs : List Place) (p r : ℚ[X])
    (hr : Irreducible r) (hrp : r ∣ p) :
    r ∣ stripAll qs p ∨ ∃ q ∈ qs, Associated r q.polynomial := by
  induction qs generalizing p with
  | nil => exact Or.inl hrp
  | cons q qs ih =>
      have hdvd : r ∣ q.polynomial ^ (strip q.polynomial p).1 *
          (strip q.polynomial p).2 := by
        simpa only [← strip_factorization q.polynomial p] using hrp
      rcases hr.prime.dvd_or_dvd hdvd with hpow | hrem
      · exact Or.inr ⟨q, List.mem_cons_self,
          hr.associated_of_dvd q.irreducible (hr.prime.dvd_of_dvd_pow hpow)⟩
      · rcases ih _ hrem with hfinal | ⟨s, hs, hsq⟩
        · exact Or.inl hfinal
        · exact Or.inr ⟨s, List.mem_cons_of_mem q hs, hsq⟩

/-- The arithmetic check exposes its nonzero and constant-cofactor facts. -/
theorem covers_iff (qs : List Place) (p : ℚ[X]) :
    covers qs p = true ↔ p ≠ 0 ∧ (stripAll qs p).natDegree = 0 := by
  simp only [covers, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    Bool.eq_false_iff]
  constructor
  · rintro ⟨hz, hd⟩
    exact ⟨fun hp => hz ((RationalResidueRoot.zeroTest_iff p).mpr hp), hd⟩
  · rintro ⟨hp, hd⟩
    exact ⟨fun hz => hp ((RationalResidueRoot.zeroTest_iff p).mp hz), hd⟩

theorem covered_of_stripAll_natDegree_eq_zero (qs : List Place) (p : ℚ[X])
    (hp : p ≠ 0) (hdeg : (stripAll qs p).natDegree = 0) : Covered qs p := by
  intro r hr hrp
  rcases irreducible_dvd_stripAll_or_mem qs p r hr hrp with hrem | hmem
  · have hle := Polynomial.natDegree_le_of_dvd hrem (stripAll_ne_zero qs p hp)
    have hpos := hr.natDegree_pos
    rw [hdeg] at hle
    omega
  · exact hmem

/-- Completeness: if the supplied support is complete, extraction leaves a unit. -/
theorem stripAll_natDegree_eq_zero_of_covered (qs : List Place) (p : ℚ[X])
    (hp : p ≠ 0) (hc : Covered qs p) : (stripAll qs p).natDegree = 0 := by
  by_contra hdeg
  have hunit : ¬ IsUnit (stripAll qs p) :=
    fun hu => hdeg (Polynomial.natDegree_eq_zero_of_isUnit hu)
  obtain ⟨r, hr, hrd⟩ := WfDvdMonoid.exists_irreducible_factor hunit
    (stripAll_ne_zero qs p hp)
  obtain ⟨q, hq, hrq⟩ := hc r hr (hrd.trans (stripAll_dvd qs p))
  exact stripAll_not_dvd_of_mem qs p hp q hq (hrq.symm.dvd.trans hrd)

/-- Exact specification of the executable cover verifier, including zero input. -/
theorem covers_eq_true_iff (qs : List Place) (p : ℚ[X]) :
    covers qs p = true ↔ p ≠ 0 ∧ Covered qs p := by
  rw [covers_iff]
  constructor
  · rintro ⟨hp, hdeg⟩
    exact ⟨hp, covered_of_stripAll_natDegree_eq_zero qs p hp hdeg⟩
  · rintro ⟨hp, hc⟩
    exact ⟨hp, stripAll_natDegree_eq_zero_of_covered qs p hp hc⟩

theorem covers_of_covered (qs : List Place) (p : ℚ[X])
    (hp : p ≠ 0) (hc : Covered qs p) : covers qs p = true :=
  (covers_eq_true_iff qs p).mpr ⟨hp, hc⟩

theorem covered_of_covers (qs : List Place) (p : ℚ[X])
    (hc : covers qs p = true) : Covered qs p :=
  ((covers_eq_true_iff qs p).mp hc).2

theorem ne_zero_of_covers (qs : List Place) (p : ℚ[X])
    (hc : covers qs p = true) : p ≠ 0 :=
  ((covers_eq_true_iff qs p).mp hc).1

@[simp] theorem covers_zero (qs : List Place) : covers qs 0 = false := by
  simp [covers, RationalResidueRoot.zeroTest_iff]

/-- Passing to a divisor preserves support coverage. -/
theorem Covered.of_dvd {qs : List Place} {p d : ℚ[X]}
    (hc : Covered qs p) (hd : d ∣ p) : Covered qs d := by
  intro r hr hrd
  exact hc r hr (hrd.trans hd)

/-- Adding places never destroys the mathematical coverage property. -/
theorem Covered.mono {qs rs : List Place} {p : ℚ[X]}
    (hc : Covered qs p) (hsub : ∀ q ∈ qs, q ∈ rs) : Covered rs p := by
  intro r hr hrp
  obtain ⟨q, hq, hrq⟩ := hc r hr hrp
  exact ⟨q, hsub q hq, hrq⟩

/-- A listed place and each of its powers are covered by the same list. -/
theorem covered_place_pow (qs : List Place) (q : Place) (hq : q ∈ qs) (n : ℕ) :
    Covered qs (q.polynomial ^ n) := by
  intro r hr hdiv
  exact ⟨q, hq, hr.associated_of_dvd q.irreducible (hr.prime.dvd_of_dvd_pow hdiv)⟩

theorem Covered.mul {qs : List Place} {p d : ℚ[X]}
    (hp : Covered qs p) (hd : Covered qs d) : Covered qs (p * d) := by
  intro r hr hrd
  rcases hr.prime.dvd_or_dvd hrd with h | h
  · exact hp r hr h
  · exact hd r hr h

/-- For a monic irreducible divisor, the associated listed place is exactly equal. -/
theorem Covered.exists_polynomial_eq {qs : List Place} {p : ℚ[X]}
    (hc : Covered qs p) (r : ℚ[X]) (hr : Irreducible r) (hm : r.Monic)
    (hd : r ∣ p) : ∃ q ∈ qs, q.polynomial = r := by
  obtain ⟨q, hq, hrq⟩ := hc r hr hd
  exact ⟨q, hq, (Polynomial.eq_of_monic_of_associated hm q.monic hrq).symm⟩

theorem exists_polynomial_eq_of_covers (qs : List Place) (p r : ℚ[X])
    (hc : covers qs p = true) (hr : Irreducible r) (hm : r.Monic) (hd : r ∣ p) :
    ∃ q ∈ qs, q.polynomial = r :=
  (covered_of_covers qs p hc).exists_polynomial_eq r hr hm hd

/-- Every nonzero polynomial has a finite support certificate accepted by the
verifier. This is mathematical existence, not executable factor discovery. -/
theorem exists_cover (p : ℚ[X]) (hp : p ≠ 0) :
    ∃ qs : List Place, covers qs p = true := by
  classical
  let factors := (UniqueFactorizationMonoid.normalizedFactors p).toList
  let toPlace : {q // q ∈ factors} → Place := fun q => {
    polynomial := q.1
    monic := by
      have hmem : q.1 ∈ UniqueFactorizationMonoid.normalizedFactors p := by
        simpa only [factors, Multiset.mem_toList] using q.2
      have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q.1 hmem
      exact (Polynomial.normalize_eq_self_iff_monic hirr.ne_zero).mp
        (UniqueFactorizationMonoid.normalize_normalized_factor q.1 hmem)
    irreducible := by
      apply UniqueFactorizationMonoid.irreducible_of_normalized_factor q.1
      simpa only [factors, Multiset.mem_toList] using q.2 }
  refine ⟨factors.attach.map toPlace, covers_of_covered _ p hp ?_⟩
  intro r hr hrd
  obtain ⟨q, hq, hrq⟩ :=
    UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hp hr hrd
  have hqf : q ∈ factors := by simpa only [factors, Multiset.mem_toList] using hq
  refine ⟨toPlace ⟨q, hqf⟩, ?_, hrq⟩
  exact List.mem_map.mpr ⟨⟨q, hqf⟩, List.mem_attach _ _, rfl⟩

end Closure.RationalInputCover
