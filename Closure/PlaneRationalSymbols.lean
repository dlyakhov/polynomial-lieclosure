module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rational arithmetic of planar lowest symbols

These are the arithmetic lemmas in Appendix A of
`closure-n12-reorganized-r4.tex`. A `RatSymbol` is the normalized nonradial
symbol data. `Failure` is a necessary (weaker) consequence of failure of
the exact resonance witness. `BracketData` records the lowest-weight
bracket calculation; the geometric realization is a separate obligation.

No conclusion here identifies these abstract data with polynomial fields.
-/

namespace Closure.Plane

structure RatSymbol where
  mu : ℚ
  w : ℚ
  rho : ℚ
  mu_pos : 0 < mu

namespace RatSymbol

def charge (A : RatSymbol) : ℚ := A.mu * A.rho - A.w

def cross (A B : RatSymbol) : ℚ := B.mu * A.rho - B.w

def Same (A B : RatSymbol) : Prop :=
  A.rho = B.rho ∧ A.charge = B.charge

def Failure (A B : RatSymbol) : Prop :=
  (A.charge = 0 → A.cross B = 0) ∧
  (A.charge ≠ 0 → A.cross B / A.charge ≤ 0 ∨ Same A B)

def ZeroBracket (A B : RatSymbol) : Prop :=
  Same A B ∨ (A.cross B = 0 ∧ B.cross A = 0)

structure BracketData (A B Z : RatSymbol) : Prop where
  mu_add : Z.mu = A.mu + B.mu
  zero_jump : ZeroBracket A B → A.w + B.w + 1 ≤ Z.w
  nonzero_add : ¬ ZeroBracket A B → Z.w = A.w + B.w

structure SixFailures (A B Z : RatSymbol) : Prop where
  ab : Failure A B
  ba : Failure B A
  az : Failure A Z
  za : Failure Z A
  bz : Failure B Z
  zb : Failure Z B

structure BoundedPair (A B : RatSymbol) : Prop where
  neg_charge : A.charge < 0
  pos_charge : 0 < B.charge
  ratio_lt : A.rho < B.rho
  ab : Failure A B
  ba : Failure B A

def degreeBound (A B : RatSymbol) : ℚ :=
  max B.charge (-A.charge) / (B.rho - A.rho)

theorem cross_eq_charge (A B : RatSymbol) :
    A.cross B = B.charge + B.mu * (A.rho - B.rho) := by
  unfold cross charge
  ring

theorem same_symm {A B : RatSymbol} (h : Same A B) : Same B A :=
  ⟨h.1.symm, h.2.symm⟩

theorem zeroBracket_symm {A B : RatSymbol} (h : ZeroBracket A B) :
    ZeroBracket B A := by
  rcases h with h | h
  · exact Or.inl (same_symm h)
  · exact Or.inr ⟨h.2, h.1⟩

theorem cross_eq_of_same {A B : RatSymbol} (h : Same A B) :
    A.cross B = A.charge := by
  rw [cross_eq_charge, h.1, sub_self, mul_zero, add_zero, h.2]

theorem failure_quotient_nonpos {A B : RatSymbol}
    (h : Failure A B) (hc : A.charge ≠ 0) (hs : ¬ Same A B) :
    A.cross B / A.charge ≤ 0 := by
  exact (h.2 hc).resolve_right hs

theorem cross_nonpos_of_failure_pos {A B : RatSymbol}
    (h : Failure A B) (hc : 0 < A.charge) (hs : ¬ Same A B) :
    A.cross B ≤ 0 := by
  have hq := failure_quotient_nonpos h (ne_of_gt hc) hs
  have hm := mul_nonpos_of_nonpos_of_nonneg hq hc.le
  simpa only [div_mul_cancel₀ _ (ne_of_gt hc)] using hm

theorem cross_nonneg_of_failure_neg {A B : RatSymbol}
    (h : Failure A B) (hc : A.charge < 0) (hs : ¬ Same A B) :
    0 ≤ A.cross B := by
  have hq := failure_quotient_nonpos h (ne_of_lt hc) hs
  have hm := mul_nonneg_of_nonpos_of_nonpos hq hc.le
  simpa only [div_mul_cancel₀ _ (ne_of_lt hc)] using hm

theorem charge_le_cross_of_failure_neg {A B : RatSymbol}
    (h : Failure A B) (hc : A.charge < 0) :
    A.charge ≤ A.cross B := by
  by_cases hs : Same A B
  · exact le_of_eq (cross_eq_of_same hs).symm
  · exact hc.le.trans (cross_nonneg_of_failure_neg h hc hs)

theorem same_of_positive {A B : RatSymbol}
    (hab : Failure A B) (hba : Failure B A)
    (ha : 0 < A.charge) (hb : 0 < B.charge) : Same A B := by
  by_contra hs
  have hs' : ¬ Same B A := fun h => hs (same_symm h)
  have hab' := cross_nonpos_of_failure_pos hab ha hs
  have hba' := cross_nonpos_of_failure_pos hba hb hs'
  rw [cross_eq_charge] at hab' hba'
  have hr : A.rho < B.rho := by
    by_contra hn
    have hp : 0 ≤ B.mu * (A.rho - B.rho) :=
      mul_nonneg B.mu_pos.le (sub_nonneg.mpr (le_of_not_gt hn))
    linarith
  have hp : 0 < A.mu * (B.rho - A.rho) :=
    mul_pos A.mu_pos (sub_pos.mpr hr)
  linarith

theorem same_of_negative {A B : RatSymbol}
    (hab : Failure A B) (hba : Failure B A)
    (ha : A.charge < 0) (hb : B.charge < 0) : Same A B := by
  by_contra hs
  have hs' : ¬ Same B A := fun h => hs (same_symm h)
  have hab' := cross_nonneg_of_failure_neg hab ha hs
  have hba' := cross_nonneg_of_failure_neg hba hb hs'
  rw [cross_eq_charge] at hab' hba'
  have hr : B.rho < A.rho := by
    by_contra hn
    have hp : B.mu * (A.rho - B.rho) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos B.mu_pos.le
        (sub_nonpos.mpr (le_of_not_gt hn))
    linarith
  have hp : A.mu * (B.rho - A.rho) < 0 :=
    mul_neg_of_pos_of_neg A.mu_pos (sub_neg.mpr hr)
  linarith

theorem same_of_same_sign {A B : RatSymbol}
    (hab : Failure A B) (hba : Failure B A)
    (hc : 0 < A.charge * B.charge) : Same A B := by
  rcases mul_pos_iff.mp hc with h | h
  · exact same_of_positive hab hba h.1 h.2
  · exact same_of_negative hab hba h.1 h.2

theorem isotope_propagates {A B : RatSymbol}
    (hab : Failure A B) (hba : Failure B A) (ha : A.charge = 0) :
    B.charge = 0 ∧ A.rho = B.rho := by
  have hcross := hab.1 ha
  have hwa : A.w = A.mu * A.rho := by
    unfold charge at ha
    linarith
  have hwb : B.w = B.mu * A.rho := by
    unfold cross at hcross
    linarith
  have hb : B.charge = 0 := by
    by_contra hb
    rcases hba.2 hb with hq | hs
    · have heq : B.cross A / B.charge = A.mu / B.mu := by
        apply (div_eq_div_iff hb (ne_of_gt B.mu_pos)).2
        unfold cross charge
        rw [hwa, hwb]
        ring
      rw [heq] at hq
      exact (not_le_of_gt (div_pos A.mu_pos B.mu_pos)) hq
    · exact hb (hs.2.trans ha)
  refine ⟨hb, ?_⟩
  have hm : B.mu * (B.rho - A.rho) = 0 := by
    unfold charge at hb
    rw [hwb] at hb
    nlinarith
  rcases mul_eq_zero.mp hm with hm | hm
  · exact False.elim ((ne_of_gt B.mu_pos) hm)
  · linarith

theorem bracketData_swap {A B Z : RatSymbol} (h : BracketData A B Z) :
    BracketData B A Z := by
  refine ⟨?_, ?_, ?_⟩
  · linarith [h.mu_add]
  · intro hz
    have hh := h.zero_jump (zeroBracket_symm hz)
    linarith
  · intro hn
    have hh := h.nonzero_add (fun hz => hn (zeroBracket_symm hz))
    linarith

theorem sixFailures_swap {A B Z : RatSymbol} (h : SixFailures A B Z) :
    SixFailures B A Z :=
  ⟨h.ba, h.ab, h.bz, h.zb, h.az, h.za⟩

theorem triple_charges_ne_zero {A B Z : RatSymbol}
    (hd : BracketData A B Z) (hf : SixFailures A B Z) :
    A.charge ≠ 0 ∧ B.charge ≠ 0 ∧ Z.charge ≠ 0 := by
  have ha : A.charge ≠ 0 := by
    intro ha
    obtain ⟨hb, hrb⟩ := isotope_propagates hf.ab hf.ba ha
    obtain ⟨hz, hrz⟩ := isotope_propagates hf.az hf.za ha
    have hs : Same A B := ⟨hrb, ha.trans hb.symm⟩
    have hj := hd.zero_jump (Or.inl hs)
    have hwa : A.w = A.mu * A.rho := by
      unfold charge at ha
      linarith
    have hwb : B.w = B.mu * A.rho := by
      unfold charge at hb
      rw [← hrb] at hb
      linarith
    have hwz : Z.w = Z.mu * A.rho := by
      unfold charge at hz
      rw [← hrz] at hz
      linarith
    rw [hwa, hwb, hwz, hd.mu_add] at hj
    nlinarith
  refine ⟨ha, ?_, ?_⟩
  · intro hb
    exact ha (isotope_propagates hf.ba hf.ab hb).1
  · intro hz
    exact ha (isotope_propagates hf.za hf.az hz).1

theorem two_negative_impossible {A B Z : RatSymbol}
    (hd : BracketData A B Z) (hf : SixFailures A B Z)
    (ha : A.charge < 0) (hb : B.charge < 0) : False := by
  have hs := same_of_negative hf.ab hf.ba ha hb
  have hj := hd.zero_jump (Or.inl hs)
  have hc := charge_le_cross_of_failure_neg hf.az ha
  have heq : A.cross Z = A.charge + B.charge + A.w + B.w - Z.w := by
    unfold cross charge
    rw [hd.mu_add, ← hs.1]
    ring
  linarith

theorem weight_add_of_opposite {A B Z : RatSymbol}
    (hd : BracketData A B Z) (haz : Failure A Z)
    (ha : A.charge < 0) (hb : 0 < B.charge) :
    ¬ ZeroBracket A B ∧ Z.w = A.w + B.w := by
  have hn : ¬ ZeroBracket A B := by
    intro hz
    have hj := hd.zero_jump hz
    have hc := charge_le_cross_of_failure_neg haz ha
    rcases hz with hs | hs
    · have heq := hs.2
      linarith
    · have heq : A.cross Z = A.charge + A.cross B + A.w + B.w - Z.w := by
        unfold cross charge
        rw [hd.mu_add]
        ring
      rw [hs.1] at heq
      linarith
  exact ⟨hn, hd.nonzero_add hn⟩

theorem bounded_of_opposite {A B Z : RatSymbol}
    (hd : BracketData A B Z) (hf : SixFailures A B Z)
    (ha : A.charge < 0) (hb : 0 < B.charge) : BoundedPair A B := by
  have hz := (triple_charges_ne_zero hd hf).2.2
  have hw := (weight_add_of_opposite hd hf.az ha hb).2
  refine ⟨ha, hb, ?_, hf.ab, hf.ba⟩
  rcases lt_or_gt_of_ne hz with hzn | hzp
  · have hs := same_of_negative hf.za hf.az hzn ha
    have heq : B.charge = B.mu * (B.rho - A.rho) := by
      have hc := hs.2
      unfold charge at hc ⊢
      rw [hd.mu_add, hw, hs.1] at hc
      nlinarith
    by_contra hnr
    have hm : B.mu * (B.rho - A.rho) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos B.mu_pos.le
        (sub_nonpos.mpr (le_of_not_gt hnr))
    linarith
  · have hs := same_of_positive hf.zb hf.bz hzp hb
    have heq : -A.charge = A.mu * (B.rho - A.rho) := by
      have hc := hs.2
      unfold charge at hc ⊢
      rw [hd.mu_add, hw, hs.1] at hc
      nlinarith
    by_contra hnr
    have hm : A.mu * (B.rho - A.rho) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos A.mu_pos.le
        (sub_nonpos.mpr (le_of_not_gt hnr))
    linarith

/-- The arithmetic alternative at one line. Geometric multiplicities are
obtained by substituting `k = w + 1` for nonradial symbols. -/
theorem one_line_alternative {A B Z : RatSymbol}
    (hd : BracketData A B Z) (hf : SixFailures A B Z) :
    BoundedPair A B ∨ BoundedPair B A ∨
      (0 < A.charge ∧ Same A B ∧ ZeroBracket A B ∧
        A.w + B.w + 1 ≤ Z.w) := by
  obtain ⟨ha, hb, hz⟩ := triple_charges_ne_zero hd hf
  rcases lt_or_gt_of_ne ha with han | hap
  · rcases lt_or_gt_of_ne hb with hbn | hbp
    · exact False.elim (two_negative_impossible hd hf han hbn)
    · exact Or.inl (bounded_of_opposite hd hf han hbp)
  · rcases lt_or_gt_of_ne hb with hbn | hbp
    · exact Or.inr (Or.inl (bounded_of_opposite
        (bracketData_swap hd) (sixFailures_swap hf) hbn hap))
    · have hs := same_of_positive hf.ab hf.ba hap hbp
      have hz : ZeroBracket A B := Or.inl hs
      exact Or.inr (Or.inr ⟨hap, hs, hz, hd.zero_jump hz⟩)

theorem bounded_cross_signs {A B : RatSymbol} (h : BoundedPair A B) :
    0 ≤ A.cross B ∧ B.cross A ≤ 0 := by
  have hs : ¬ Same A B := by
    intro hs
    have := hs.2
    linarith [h.neg_charge, h.pos_charge]
  exact ⟨cross_nonneg_of_failure_neg h.ab h.neg_charge hs,
    cross_nonpos_of_failure_pos h.ba h.pos_charge
      (fun hh => hs (same_symm hh))⟩

theorem bounded_pair_inequalities {A B : RatSymbol} (h : BoundedPair A B) :
    A.mu * (B.rho - A.rho) ≤ -A.charge ∧
    B.mu * (B.rho - A.rho) ≤ B.charge := by
  obtain ⟨hab, hba⟩ := bounded_cross_signs h
  rw [cross_eq_charge] at hab hba
  constructor <;> nlinarith

theorem bounded_exponents_independent {A B : RatSymbol} (h : BoundedPair A B) :
    A.w * B.mu ≠ B.w * A.mu := by
  intro he
  have hc := (bounded_cross_signs h).1
  have hnonneg := mul_nonneg A.mu_pos.le hc
  have hneg := mul_neg_of_pos_of_neg B.mu_pos h.neg_charge
  have hid : A.mu * A.cross B = B.mu * A.charge := by
    unfold cross charge
    nlinarith
  linarith

theorem degreeBound_pos {A B : RatSymbol} (h : BoundedPair A B) :
    0 < degreeBound A B := by
  unfold degreeBound
  exact div_pos (lt_of_lt_of_le h.pos_charge (le_max_left _ _))
    (sub_pos.mpr h.ratio_lt)

theorem pair_degrees_le_bound {A B : RatSymbol} (h : BoundedPair A B) :
    A.mu ≤ degreeBound A B ∧ B.mu ≤ degreeBound A B := by
  obtain ⟨ha, hb⟩ := bounded_pair_inequalities h
  have hd : 0 < B.rho - A.rho := sub_pos.mpr h.ratio_lt
  constructor
  · apply (le_div_iff₀ hd).2
    exact ha.trans (le_max_right _ _)
  · apply (le_div_iff₀ hd).2
    exact hb.trans (le_max_left _ _)

theorem charge_ne_zero_of_bounded_failures {A B H : RatSymbol}
    (h : BoundedPair A B) (hha : Failure H A) (hhb : Failure H B) :
    H.charge ≠ 0 := by
  intro hc
  have ha := hha.1 hc
  have hb := hhb.1 hc
  have hwa : A.w = A.mu * H.rho := by
    unfold cross at ha
    linarith
  have hwb : B.w = B.mu * H.rho := by
    unfold cross at hb
    linarith
  apply bounded_exponents_independent h
  rw [hwa, hwb]
  ring

/-- Every rational nonradial symbol avoiding all four witness tests has
reduced degree at most the explicit bound of the bounded pair. -/
theorem degree_le_bound_of_four_failures {A B H : RatSymbol}
    (h : BoundedPair A B) (hah : Failure A H) (hha : Failure H A)
    (hbh : Failure B H) (hhb : Failure H B) :
    H.mu ≤ degreeBound A B := by
  have hc := charge_ne_zero_of_bounded_failures h hha hhb
  have hd : 0 < B.rho - A.rho := sub_pos.mpr h.ratio_lt
  apply (le_div_iff₀ hd).2
  rcases lt_or_gt_of_ne hc with hn | hp
  · have hs := same_of_negative hha hah hn h.neg_charge
    have hns : ¬ Same B H := by
      intro hs'
      have := hs'.2
      linarith [h.pos_charge]
    have hcross := cross_nonpos_of_failure_pos hbh h.pos_charge hns
    rw [cross_eq_charge, hs.1, hs.2] at hcross
    have hh : H.mu * (B.rho - A.rho) ≤ -A.charge := by linarith
    exact hh.trans (le_max_right _ _)
  · have hs := same_of_positive hhb hbh hp h.pos_charge
    have hns : ¬ Same A H := by
      intro hs'
      have := hs'.2
      linarith [h.neg_charge]
    have hcross := cross_nonneg_of_failure_neg hah h.neg_charge hns
    rw [cross_eq_charge, hs.1, hs.2] at hcross
    have hh : H.mu * (B.rho - A.rho) ≤ B.charge := by nlinarith
    exact hh.trans (le_max_left _ _)

end RatSymbol
end Closure.Plane
