module

public import Closure.PlaneSymbols
public import Mathlib.Tactic

@[expose] public section

/-!
The scalar two-coordinate core of the Stage37D completeness argument.
The two coordinates are coefficients in a basis of a symbol space of dimension
at most two. The second space may be handled by taking each basis vector and
one component of the bilinear bracket in turn. No computational search or
number-field implementation is assumed in these theorems.
-/
namespace Closure.Plane.C1.Combination

/-- Absence of every natural resonance in a linear combination. -/
def Good (l0 l1 m0 m1 x y : ℂ) : Prop :=
  ∀ j : ℕ, (m0 + (j : ℂ) * l0) * x + (m1 + (j : ℂ) * l1) * y ≠ 0

private theorem choose_pair (l0 l1 m0 m1 b0 b1 x0 y0 x1 y1 : ℂ)
    (g0 : Good l0 l1 m0 m1 x0 y0) (g1 : Good l0 l1 m0 m1 x1 y1)
    (hd : x0 * y1 - x1 * y0 ≠ 0) (hb : b0 ≠ 0 ∨ b1 ≠ 0) :
    ∃ x y : ℂ, b0 * x + b1 * y ≠ 0 ∧ Good l0 l1 m0 m1 x y := by
  by_cases h0 : b0 * x0 + b1 * y0 = 0
  · by_cases h1 : b0 * x1 + b1 * y1 = 0
    · have hz0 : b0 * (x0 * y1 - x1 * y0) = 0 := by
        linear_combination y1 * h0 - y0 * h1
      have hz1 : b1 * (x0 * y1 - x1 * y0) = 0 := by
        linear_combination x0 * h1 - x1 * h0
      rcases hb with hn | hn
      · exact False.elim (mul_ne_zero hn hd hz0)
      · exact False.elim (mul_ne_zero hn hd hz1)
    · exact ⟨x1, y1, h1, g1⟩
  · exact ⟨x0, y0, h0, g0⟩

private theorem one_plus_nat_ne (j : ℕ) : (1 : ℂ) + (j : ℂ) ≠ 0 := by
  have h : ((1 + j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simpa only [Nat.cast_add, Nat.cast_one] using h

private theorem two_plus_nat_ne (j : ℕ) : (2 : ℂ) + (j : ℂ) ≠ 0 := by
  have h : ((1 + (1 + j) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : (1 : ℂ) + (1 + (j : ℂ)) = 2 + (j : ℂ) := by ring
  rw [← he]
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- In two coordinates, if there is no common natural resonance, an admissible
    combination can avoid the kernel of any nonzero linear functional. -/
theorem exists_good_nonzero (l0 l1 m0 m1 b0 b1 : ℂ)
    (hb : b0 ≠ 0 ∨ b1 ≠ 0)
    (hn : ∀ j : ℕ, m0 + (j : ℂ) * l0 ≠ 0 ∨ m1 + (j : ℂ) * l1 ≠ 0) :
    ∃ x y : ℂ, b0 * x + b1 * y ≠ 0 ∧ Good l0 l1 m0 m1 x y := by
  by_cases hd : l0 * m1 - l1 * m0 = 0
  · by_cases hl0 : l0 = 0
    · by_cases hl1 : l1 = 0
      · subst l0
        subst l1
        have hm : m0 ≠ 0 ∨ m1 ≠ 0 := by simpa using hn 0
        rcases hm with hm0 | hm1
        · have g0 : Good 0 0 m0 m1 1 0 := by
            intro j
            simpa using hm0
          have g1 : Good 0 0 m0 m1 (m0 - m1) m0 := by
            intro j
            have he : (m0 + (j : ℂ) * 0) * (m0 - m1) +
                (m1 + (j : ℂ) * 0) * m0 = m0 * m0 := by ring
            rw [he]
            exact mul_ne_zero hm0 hm0
          apply choose_pair 0 0 m0 m1 b0 b1 1 0 (m0 - m1) m0 g0 g1
          · simpa using hm0
          · exact hb
        · have g0 : Good 0 0 m0 m1 0 1 := by
            intro j
            simpa using hm1
          have g1 : Good 0 0 m0 m1 m1 (m1 - m0) := by
            intro j
            have he : (m0 + (j : ℂ) * 0) * m1 +
                (m1 + (j : ℂ) * 0) * (m1 - m0) = m1 * m1 := by ring
            rw [he]
            exact mul_ne_zero hm1 hm1
          apply choose_pair 0 0 m0 m1 b0 b1 0 1 m1 (m1 - m0) g0 g1
          · simpa using hm1
          · exact hb
      · have hr : ∀ j : ℕ, m1 + (j : ℂ) * l1 ≠ 0 := by
          intro j hz
          have hc : l1 * (m0 + (j : ℂ) * l0) = 0 := by
            linear_combination l0 * hz - hd
          have h0 := (mul_eq_zero.mp hc).resolve_left hl1
          exact (hn j).elim (fun h => h h0) (fun h => h hz)
        have g0 : Good l0 l1 m0 m1 0 1 := by
          intro j
          simpa only [mul_zero, mul_one, zero_add] using hr j
        have g1 : Good l0 l1 m0 m1 l1 (l1 - l0) := by
          intro j
          have he : (m0 + (j : ℂ) * l0) * l1 +
              (m1 + (j : ℂ) * l1) * (l1 - l0) = l1 * (m1 + (j : ℂ) * l1) := by
            linear_combination -hd
          rw [he]
          exact mul_ne_zero hl1 (hr j)
        apply choose_pair l0 l1 m0 m1 b0 b1 0 1 l1 (l1 - l0) g0 g1
        · simpa using hl1
        · exact hb
    · have hr : ∀ j : ℕ, m0 + (j : ℂ) * l0 ≠ 0 := by
        intro j hz
        have hc : l0 * (m1 + (j : ℂ) * l1) = 0 := by
          linear_combination hd + l1 * hz
        have h1 := (mul_eq_zero.mp hc).resolve_left hl0
        exact (hn j).elim (fun h => h hz) (fun h => h h1)
      have g0 : Good l0 l1 m0 m1 1 0 := by
        intro j
        simpa only [mul_zero, mul_one, add_zero] using hr j
      have g1 : Good l0 l1 m0 m1 (l0 - l1) l0 := by
        intro j
        have he : (m0 + (j : ℂ) * l0) * (l0 - l1) +
            (m1 + (j : ℂ) * l1) * l0 = l0 * (m0 + (j : ℂ) * l0) := by
          linear_combination hd
        rw [he]
        exact mul_ne_zero hl0 (hr j)
      apply choose_pair l0 l1 m0 m1 b0 b1 1 0 (l0 - l1) l0 g0 g1
      · simpa using hl0
      · exact hb
  · have g0 : Good l0 l1 m0 m1 (m1 - l1) (l0 - m0) := by
      intro j
      have he : (m0 + (j : ℂ) * l0) * (m1 - l1) +
          (m1 + (j : ℂ) * l1) * (l0 - m0) =
          (1 + (j : ℂ)) * (l0 * m1 - l1 * m0) := by ring
      rw [he]
      exact mul_ne_zero (one_plus_nat_ne j) hd
    have g1 : Good l0 l1 m0 m1 (m1 - 2 * l1) (2 * l0 - m0) := by
      intro j
      have he : (m0 + (j : ℂ) * l0) * (m1 - 2 * l1) +
          (m1 + (j : ℂ) * l1) * (2 * l0 - m0) =
          (2 + (j : ℂ)) * (l0 * m1 - l1 * m0) := by ring
      rw [he]
      exact mul_ne_zero (two_plus_nat_ne j) hd
    apply choose_pair l0 l1 m0 m1 b0 b1 (m1 - l1) (l0 - m0)
      (m1 - 2 * l1) (2 * l0 - m0) g0 g1
    · have he : (m1 - l1) * (2 * l0 - m0) -
          (m1 - 2 * l1) * (l0 - m0) = l0 * m1 - l1 * m0 := by ring
      rw [he]
      exact hd
    · exact hb

/-- Exact two-coordinate obstruction criterion for one scalar bracket
    coordinate with the second symbol fixed. -/
theorem exists_good_iff (l0 l1 m0 m1 b0 b1 : ℂ) :
    (∃ x y : ℂ, b0 * x + b1 * y ≠ 0 ∧ Good l0 l1 m0 m1 x y) ↔
      (b0 ≠ 0 ∨ b1 ≠ 0) ∧
        ∀ j : ℕ, m0 + (j : ℂ) * l0 ≠ 0 ∨ m1 + (j : ℂ) * l1 ≠ 0 := by
  constructor
  · rintro ⟨x, y, hb, hg⟩
    constructor
    · by_cases h0 : b0 = 0
      · right
        intro h1
        exact hb (by simp [h0, h1])
      · exact Or.inl h0
    · intro j
      by_cases h0 : m0 + (j : ℂ) * l0 = 0
      · right
        intro h1
        exact hg j (by rw [h0, h1]; ring)
      · exact Or.inl h0
  · rintro ⟨hb, hn⟩
    exact exists_good_nonzero l0 l1 m0 m1 b0 b1 hb hn

/-- The bilinear version: it is enough that one column of the bracket matrix
    is nonzero and that the resonance forms have no common natural resonance. -/
theorem bilinear_iff (l0 l1 m0 m1 b00 b10 b01 b11 : ℂ) :
    (∃ x0 x1 y0 y1 : ℂ,
      (b00 * x0 + b10 * x1) * y0 + (b01 * x0 + b11 * x1) * y1 ≠ 0 ∧
        Good l0 l1 m0 m1 x0 x1) ↔
      ((b00 ≠ 0 ∨ b10 ≠ 0) ∨ (b01 ≠ 0 ∨ b11 ≠ 0)) ∧
        ∀ j : ℕ, m0 + (j : ℂ) * l0 ≠ 0 ∨ m1 + (j : ℂ) * l1 ≠ 0 := by
  constructor
  · rintro ⟨x0, x1, y0, y1, hb, hg⟩
    have hc : b00 * x0 + b10 * x1 ≠ 0 ∨ b01 * x0 + b11 * x1 ≠ 0 := by
      by_cases h0 : b00 * x0 + b10 * x1 = 0
      · right
        intro h1
        exact hb (by rw [h0, h1]; ring)
      · exact Or.inl h0
    rcases hc with hc | hc
    · have h := (exists_good_iff l0 l1 m0 m1 b00 b10).mp ⟨x0, x1, hc, hg⟩
      exact ⟨Or.inl h.1, h.2⟩
    · have h := (exists_good_iff l0 l1 m0 m1 b01 b11).mp ⟨x0, x1, hc, hg⟩
      exact ⟨Or.inr h.1, h.2⟩
  · rintro ⟨hb, hn⟩
    rcases hb with hb | hb
    · obtain ⟨x0, x1, hx, hg⟩ := exists_good_nonzero l0 l1 m0 m1 b00 b10 hb hn
      exact ⟨x0, x1, 1, 0, by simpa using hx, hg⟩
    · obtain ⟨x0, x1, hx, hg⟩ := exists_good_nonzero l0 l1 m0 m1 b01 b11 hb hn
      exact ⟨x0, x1, 0, 1, by simpa using hx, hg⟩

end Closure.Plane.C1.Combination
