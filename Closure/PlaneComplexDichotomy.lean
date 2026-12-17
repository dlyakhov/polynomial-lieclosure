module

public import Closure.PlaneSymbolBridge

@[expose] public section

/-!
# Local dichotomy for complex lowest-symbol data

The bracket input is the explicit lowest-weight calculation `BracketData`.
Theorems in this file use the exact complex nonresonance witness, not its
weaker rational arithmetic consequence. Their application to polynomial
vector fields requires construction of `BracketData` from those fields.
-/

namespace Closure.Plane.Symbol

noncomputable section

structure BracketData (A B Z : Symbol) : Prop where
  mu_add : Z.mu = A.mu + B.mu
  zero_weight : BracketZero A B → A.w + B.w + 1 ≤ Z.w
  nonzero_weight : ¬ BracketZero A B → Z.w = A.w + B.w

structure SixFailures (A B Z : Symbol) : Prop where
  ab : ¬ Witness A B
  ba : ¬ Witness B A
  az : ¬ Witness A Z
  za : ¬ Witness Z A
  bz : ¬ Witness B Z
  zb : ¬ Witness Z B

/-- The bounded pair of the article, including exact witness failure. -/
def BoundedPair (A B : Symbol) : Prop :=
  Nonradial A ∧ Nonradial B ∧ ¬ Witness A B ∧ ¬ Witness B A ∧
    ∃ r s : ℚ, ratio A = (r : ℂ) ∧ ratio B = (s : ℂ) ∧
      RatSymbol.BoundedPair (rationalForm A r) (rationalForm B s)

theorem rationalForm_bracketData {A B Z : Symbol} {r s t : ℚ}
    (hd : BracketData A B Z)
    (hA : Nonradial A) (hB : Nonradial B)
    (hr : ratio A = (r : ℂ)) (hs : ratio B = (s : ℂ)) :
    RatSymbol.BracketData (rationalForm A r) (rationalForm B s)
      (rationalForm Z t) := by
  refine ⟨?_, ?_, ?_⟩
  · change (Z.mu : ℚ) = (A.mu : ℚ) + (B.mu : ℚ)
    exact_mod_cast hd.mu_add
  · intro hz
    have hzC := (rationalForm_zeroBracket hA hB hr hs).mpr hz
    have hh := hd.zero_weight hzC
    change (A.w : ℚ) + (B.w : ℚ) + 1 ≤ (Z.w : ℚ)
    exact_mod_cast hh
  · intro hn
    have hnC : ¬ BracketZero A B :=
      fun hz => hn ((rationalForm_zeroBracket hA hB hr hs).mp hz)
    have hh := hd.nonzero_weight hnC
    change (Z.w : ℚ) = (A.w : ℚ) + (B.w : ℚ)
    exact_mod_cast hh

theorem rationalForm_sixFailures {A B Z : Symbol} {r s t : ℚ}
    (hf : SixFailures A B Z)
    (hA : Nonradial A) (hB : Nonradial B) (hZ : Nonradial Z)
    (hr : ratio A = (r : ℂ)) (hs : ratio B = (s : ℂ))
    (ht : ratio Z = (t : ℂ)) :
    RatSymbol.SixFailures (rationalForm A r) (rationalForm B s)
      (rationalForm Z t) :=
  ⟨rationalForm_failure hA hr hs hf.ab,
   rationalForm_failure hB hs hr hf.ba,
   rationalForm_failure hA hr ht hf.az,
   rationalForm_failure hZ ht hr hf.za,
   rationalForm_failure hB hs ht hf.bz,
   rationalForm_failure hZ ht hs hf.zb⟩

/-- Failed tests on the three symbols force nonradiality and rationality;
these are conclusions, not added hypotheses of the local alternative. -/
theorem rational_data_of_six_failures {A B Z : Symbol}
    (hd : BracketData A B Z) (hf : SixFailures A B Z) :
    Nonradial A ∧ Nonradial B ∧ Nonradial Z ∧
      ∃ r s t : ℚ, ratio A = (r : ℂ) ∧ ratio B = (s : ℂ) ∧
        ratio Z = (t : ℂ) := by
  have hsum := hd.mu_add
  have hAZ : A.mu ≠ Z.mu := by have := B.mu_pos; omega
  have hBZ : B.mu ≠ Z.mu := by have := A.mu_pos; omega
  have hA : Nonradial A := (nonradial_iff A).mpr
    (fun hrad => hf.az (radial_witness_of_mu_ne hrad hAZ))
  have hB : Nonradial B := (nonradial_iff B).mpr
    (fun hrad => hf.bz (radial_witness_of_mu_ne hrad hBZ))
  have hZ : Nonradial Z := (nonradial_iff Z).mpr
    (fun hrad => hf.za (radial_witness_of_mu_ne hrad (Ne.symm hAZ)))
  obtain ⟨r, hr⟩ := ratio_rational_of_failure hA hAZ hf.az
  obtain ⟨s, hs⟩ := ratio_rational_of_failure hB hBZ hf.bz
  obtain ⟨t, ht⟩ := ratio_rational_of_failure hZ (Ne.symm hAZ) hf.za
  exact ⟨hA, hB, hZ, r, s, t, hr, hs, ht⟩

/-- The one-line alternative with exact complex witnesses. The last branch
is the weight jump that becomes the tangency-multiplicity inequality. -/
theorem one_line_alternative {A B Z : Symbol}
    (hd : BracketData A B Z) (hf : SixFailures A B Z) :
    Nonradial A ∧ Nonradial B ∧ Nonradial Z ∧
      (BoundedPair A B ∨ BoundedPair B A ∨
        (BracketZero A B ∧ A.w + B.w + 1 ≤ Z.w)) := by
  obtain ⟨hA, hB, hZ, r, s, t, hr, hs, ht⟩ :=
    rational_data_of_six_failures hd hf
  refine ⟨hA, hB, hZ, ?_⟩
  have hdQ := rationalForm_bracketData (t := t) hd hA hB hr hs
  have hfQ := rationalForm_sixFailures hf hA hB hZ hr hs ht
  rcases RatSymbol.one_line_alternative hdQ hfQ with hab | hba | hj
  · exact Or.inl ⟨hA, hB, hf.ab, hf.ba, r, s, hr, hs, hab⟩
  · exact Or.inr (Or.inl ⟨hB, hA, hf.ba, hf.ab, s, r, hs, hr, hba⟩)
  · have hz := (rationalForm_zeroBracket hA hB hr hs).mpr hj.2.2.1
    exact Or.inr (Or.inr ⟨hz, hd.zero_weight hz⟩)

/-- Explicit positive rational bound for a complex bounded pair. Any symbol
of larger reduced degree gives one of the four exact witnesses. -/
theorem boundedPair_degree_bound {A B : Symbol} (h : BoundedPair A B) :
    ∃ N : ℚ, 0 < N ∧ (A.mu : ℚ) ≤ N ∧ (B.mu : ℚ) ≤ N ∧
      ∀ H : Symbol, N < (H.mu : ℚ) →
        Witness A H ∨ Witness H A ∨ Witness B H ∨ Witness H B := by
  obtain ⟨hA, hB, hab, hba, r, s, hr, hs, hQ⟩ := h
  let N := RatSymbol.degreeBound (rationalForm A r) (rationalForm B s)
  have hN : 0 < N := RatSymbol.degreeBound_pos hQ
  obtain ⟨ha, hb⟩ := RatSymbol.pair_degrees_le_bound hQ
  change (A.mu : ℚ) ≤ N at ha
  change (B.mu : ℚ) ≤ N at hb
  refine ⟨N, hN, ha, hb, ?_⟩
  intro H hlarge
  by_contra hn
  have hah : ¬ Witness A H := fun hw => hn (Or.inl hw)
  have hha : ¬ Witness H A := fun hw => hn (Or.inr (Or.inl hw))
  have hbh : ¬ Witness B H := fun hw => hn (Or.inr (Or.inr (Or.inl hw)))
  have hhb : ¬ Witness H B := fun hw => hn (Or.inr (Or.inr (Or.inr hw)))
  have hmu : H.mu ≠ A.mu := by
    intro he
    have heQ : (H.mu : ℚ) = (A.mu : ℚ) := by rw [he]
    linarith
  have hH : Nonradial H := (nonradial_iff H).mpr
    (fun hrad => hha (radial_witness_of_mu_ne hrad hmu))
  obtain ⟨t, ht⟩ := ratio_rational_of_failure hH hmu hha
  have hh := RatSymbol.degree_le_bound_of_four_failures hQ
    (rationalForm_failure hA hr ht hah)
    (rationalForm_failure hH ht hr hha)
    (rationalForm_failure hB hs ht hbh)
    (rationalForm_failure hH ht hs hhb)
  change (H.mu : ℚ) ≤ N at hh
  linarith

end
end Closure.Plane.Symbol
