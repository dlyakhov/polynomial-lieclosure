module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Complex monomial symbols in the local planar dichotomy

This file treats the exact scalar algebra of lowest monomial symbols.
It does not assume that the ambient vector fields are homogeneous: the
geometric interpretation of these symbols is supplied by a separate file.
-/

namespace Closure.Plane

noncomputable section

/-- A nonzero monomial symbol of positive reduced degree. -/
structure Symbol where
  mu : ℕ
  mu_pos : 0 < mu
  w : ℤ
  uy : ℂ
  uz : ℂ
  direction_ne_zero : uy ≠ 0 ∨ uz ≠ 0

namespace Symbol

def kappa (A B : Symbol) : ℂ :=
  A.uy * (B.w : ℂ) + A.uz * ((B.mu : ℂ) - (B.w : ℂ))

def lambda (A : Symbol) : ℂ := kappa A A

def bracketVector (A B : Symbol) : ℂ × ℂ :=
  (kappa A B * B.uy - kappa B A * A.uy,
    kappa A B * B.uz - kappa B A * A.uz)

def BracketZero (A B : Symbol) : Prop :=
  kappa A B * B.uy = kappa B A * A.uy ∧
    kappa A B * B.uz = kappa B A * A.uz

theorem bracketZero_iff (A B : Symbol) :
    BracketZero A B ↔ bracketVector A B = 0 := by
  simp [BracketZero, bracketVector, Prod.ext_iff, sub_eq_zero]

/-- The exact nonresonance witness from the article. -/
def Witness (A B : Symbol) : Prop :=
  ¬ BracketZero A B ∧ ∀ j : ℕ, kappa A B + (j : ℂ) * lambda A ≠ 0

def Radial (A : Symbol) : Prop := A.uy = A.uz

def scale (A : Symbol) : ℂ := A.uz - A.uy

def Nonradial (A : Symbol) : Prop := scale A ≠ 0

def ratio (A : Symbol) : ℂ := A.uz / scale A

def charge (A : Symbol) : ℂ := (A.mu : ℂ) * ratio A - (A.w : ℂ)

theorem nonradial_iff (A : Symbol) : Nonradial A ↔ ¬ Radial A := by
  simp [Nonradial, scale, Radial, sub_ne_zero, ne_comm]

theorem scale_mul_ratio (A : Symbol) (hA : Nonradial A) :
    scale A * ratio A = A.uz := by
  exact mul_div_cancel₀ _ hA

theorem kappa_eq (A B : Symbol) (hA : Nonradial A) :
    kappa A B = scale A * ((B.mu : ℂ) * ratio A - (B.w : ℂ)) := by
  have h := scale_mul_ratio A hA
  unfold kappa scale at *
  linear_combination -(B.mu : ℂ) * h

theorem lambda_eq (A : Symbol) (hA : Nonradial A) :
    lambda A = scale A * charge A := kappa_eq A A hA

theorem uy_eq (A : Symbol) (hA : Nonradial A) :
    A.uy = scale A * (ratio A - 1) := by
  have h := scale_mul_ratio A hA
  unfold scale at *
  linear_combination -h

theorem uz_eq (A : Symbol) (hA : Nonradial A) :
    A.uz = scale A * ratio A := (scale_mul_ratio A hA).symm

/-- A vanishing bracket forces one of two scalar equalities. -/
theorem bracketZero_kappa {A B : Symbol} (h : BracketZero A B) :
    kappa A B = 0 ∨ kappa A B = lambda A := by
  have hf : kappa B A * (kappa A B - lambda A) = 0 := by
    rcases h with ⟨hy, hz⟩
    unfold lambda kappa at *
    linear_combination (A.w : ℂ) * hy + ((A.mu : ℂ) - (A.w : ℂ)) * hz
  rcases mul_eq_zero.mp hf with hb | ha
  · left
    rcases B.direction_ne_zero with hy | hz
    · exact (mul_eq_zero.mp (by simpa [hb] using h.1)).resolve_right hy
    · exact (mul_eq_zero.mp (by simpa [hb] using h.2)).resolve_right hz
  · exact Or.inr (sub_eq_zero.mp ha)

/-- The exceptional nonzero scalar case gives identical normalized data. -/
theorem bracketZero_parallel_data {A B : Symbol} (hA : Nonradial A)
    (h : BracketZero A B) (hk : kappa A B ≠ 0) :
    Nonradial B ∧ ratio B = ratio A ∧ charge B = charge A := by
  have hs : kappa A B * scale B = kappa B A * scale A := by
    unfold scale
    linear_combination h.2 - h.1
  have hB : Nonradial B := by
    intro hb
    have hk' : kappa B A = 0 := by
      have hz : kappa B A * scale A = 0 := by simpa [hb] using hs.symm
      exact (mul_eq_zero.mp hz).resolve_right hA
    have hby : B.uy = 0 := by
      exact (mul_eq_zero.mp (by simpa [hk'] using h.1)).resolve_left hk
    have hbz : B.uz = 0 := by
      exact (mul_eq_zero.mp (by simpa [hk'] using h.2)).resolve_left hk
    exact B.direction_ne_zero.elim (fun hn => hn hby) (fun hn => hn hbz)
  have hr : ratio B = ratio A := by
    unfold ratio
    apply (div_eq_div_iff hB hA).mpr
    apply (mul_left_cancel₀ hk)
    linear_combination scale A * h.2 - A.uz * hs
  have heq : kappa A B = lambda A := (bracketZero_kappa h).resolve_left hk
  have hc : charge B = charge A := by
    apply (mul_left_cancel₀ hA)
    rw [← lambda_eq A hA, ← heq, kappa_eq A B hA]
    simp only [charge, hr]
  exact ⟨hB, hr, hc⟩

theorem bracketZero_cross {A B : Symbol} (h : BracketZero A B)
    (hk : kappa A B = 0) : kappa B A = 0 := by
  rcases A.direction_ne_zero with hy | hz
  · exact (mul_eq_zero.mp (by simpa [hk] using h.1.symm)).resolve_right hy
  · exact (mul_eq_zero.mp (by simpa [hk] using h.2.symm)).resolve_right hz

theorem bracketZero_of_same {A B : Symbol} (hA : Nonradial A)
    (hB : Nonradial B) (hr : ratio A = ratio B) (hc : charge A = charge B) :
    BracketZero A B := by
  have hab : (B.mu : ℂ) * ratio A - (B.w : ℂ) = charge A := by
    rw [hr, hc]
    rfl
  have hba : (A.mu : ℂ) * ratio B - (A.w : ℂ) = charge B := by
    rw [← hr, ← hc]
    rfl
  constructor
  · rw [kappa_eq A B hA, kappa_eq B A hB, hab, hba,
      uy_eq A hA, uy_eq B hB, hr, hc]
    ring
  · rw [kappa_eq A B hA, kappa_eq B A hB, hab, hba,
      uz_eq A hA, uz_eq B hB, hr, hc]
    ring

/-- Failure is either the exceptional value one or a nonpositive integral resonance. -/
theorem failure_scalar {A B : Symbol} (h : ¬ Witness A B) :
    kappa A B = lambda A ∨
      ∃ j : ℕ, kappa A B + (j : ℂ) * lambda A = 0 := by
  by_cases hz : BracketZero A B
  · rcases bracketZero_kappa hz with ha | ha
    · exact Or.inr ⟨0, by simpa using ha⟩
    · exact Or.inl ha
  · right
    by_contra hn
    apply h
    refine ⟨hz, ?_⟩
    intro j hj
    exact hn ⟨j, hj⟩

theorem resonance_normalized_iff {A B : Symbol} (hA : Nonradial A) (j : ℕ) :
    kappa A B + (j : ℂ) * lambda A = 0 ↔
      (B.mu : ℂ) * ratio A - (B.w : ℂ) + (j : ℂ) * charge A = 0 := by
  have heq : kappa A B + (j : ℂ) * lambda A = scale A *
      ((B.mu : ℂ) * ratio A - (B.w : ℂ) + (j : ℂ) * charge A) := by
    rw [kappa_eq A B hA, lambda_eq A hA]
    ring
  rw [heq]
  exact mul_eq_zero.trans (or_iff_right hA)

/-- A failed witness has an integral resonance, or equal normalized data. -/
theorem failure_normalized {A B : Symbol} (hA : Nonradial A)
    (hf : ¬ Witness A B) :
    (∃ j : ℕ, (B.mu : ℂ) * ratio A - (B.w : ℂ) +
      (j : ℂ) * charge A = 0) ∨
    (Nonradial B ∧ ratio B = ratio A ∧ charge B = charge A) := by
  by_cases hz : BracketZero A B
  · by_cases hk : kappa A B = 0
    · left
      refine ⟨0, (resonance_normalized_iff hA 0).mp ?_⟩
      simpa using hk
    · exact Or.inr (bracketZero_parallel_data hA hz hk)
  · left
    by_contra hn
    apply hf
    refine ⟨hz, ?_⟩
    intro j hj
    exact hn ⟨j, (resonance_normalized_iff hA j).mp hj⟩

theorem witness_iff_of_lambda_zero {A B : Symbol} (hA : lambda A = 0) :
    Witness A B ↔ kappa A B ≠ 0 := by
  constructor
  · intro h
    simpa using h.2 0
  · intro hk
    refine ⟨?_, ?_⟩
    · intro hz
      rcases bracketZero_kappa hz with h | h
      · exact hk h
      · exact hk (h.trans hA)
    · intro j
      simpa [hA] using hk

theorem radial_kappa {A : Symbol} (hA : Radial A) (B : Symbol) :
    kappa A B = A.uz * (B.mu : ℂ) := by
  unfold kappa
  rw [show A.uy = A.uz from hA]
  ring

theorem radial_coefficient_ne_zero {A : Symbol} (hA : Radial A) : A.uz ≠ 0 := by
  rcases A.direction_ne_zero with h | h
  · simpa [show A.uy = A.uz from hA] using h
  · exact h

/-- In particular a radial symbol witnesses every distinct reduced degree. -/
theorem radial_witness_of_mu_ne {A B : Symbol} (hA : Radial A)
    (hmu : A.mu ≠ B.mu) : Witness A B := by
  have hcoeff := radial_coefficient_ne_zero hA
  have hb : (B.mu : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt B.mu_pos)
  have hk : kappa A B ≠ 0 := by
    rw [radial_kappa hA B]
    exact mul_ne_zero hcoeff hb
  refine ⟨?_, ?_⟩
  · intro hz
    rcases bracketZero_kappa hz with hzero | heq
    · exact hk hzero
    · have hc : (B.mu : ℂ) = (A.mu : ℂ) := by
        apply (mul_left_cancel₀ hcoeff)
        simpa only [lambda, radial_kappa hA] using heq
      exact hmu (Nat.cast_injective hc).symm
  · intro j
    have hp : 0 < B.mu + j * A.mu := by have := B.mu_pos; omega
    have hn : ((B.mu + j * A.mu : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
    have heq : kappa A B + (j : ℂ) * lambda A =
        A.uz * ((B.mu + j * A.mu : ℕ) : ℂ) := by
      simp only [lambda, radial_kappa hA, Nat.cast_add, Nat.cast_mul]
      ring
    rw [heq]
    exact mul_ne_zero hcoeff hn

/-- With distinct reduced degrees, a failed witness forces a rational ratio. -/
theorem ratio_rational_of_failure {A B : Symbol} (hA : Nonradial A)
    (hmu : A.mu ≠ B.mu) (hfail : ¬ Witness A B) :
    ∃ r : ℚ, ratio A = (r : ℂ) := by
  rcases failure_scalar hfail with hone | ⟨j, hj⟩
  · have hs : (B.mu : ℂ) * ratio A - (B.w : ℂ) = charge A := by
      apply (mul_left_cancel₀ hA)
      simpa only [kappa_eq A B hA, lambda_eq A hA] using hone
    have hd : (B.mu : ℚ) - (A.mu : ℚ) ≠ 0 := by
      intro h
      have heq : B.mu = A.mu := Nat.cast_injective (sub_eq_zero.mp h)
      exact hmu heq.symm
    refine ⟨((B.w : ℚ) - (A.w : ℚ)) / ((B.mu : ℚ) - (A.mu : ℚ)), ?_⟩
    have hdC : (B.mu : ℂ) - (A.mu : ℂ) ≠ 0 := by
      exact_mod_cast hd
    push_cast
    apply (eq_div_iff hdC).mpr
    unfold charge at hs
    linear_combination hs
  · have hs : (B.mu : ℂ) * ratio A - (B.w : ℂ) +
        (j : ℂ) * charge A = 0 := by
      apply (mul_left_cancel₀ hA)
      rw [mul_zero]
      rw [kappa_eq A B hA, lambda_eq A hA] at hj
      linear_combination hj
    have hBpos : 0 < (B.mu : ℚ) := by exact_mod_cast B.mu_pos
    have hp : 0 < (B.mu : ℚ) + (j : ℚ) * (A.mu : ℚ) := by positivity
    refine ⟨((B.w : ℚ) + (j : ℚ) * (A.w : ℚ)) /
      ((B.mu : ℚ) + (j : ℚ) * (A.mu : ℚ)), ?_⟩
    have hdC : (B.mu : ℂ) + (j : ℂ) * (A.mu : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt hp)
    push_cast
    apply (eq_div_iff hdC).mpr
    unfold charge at hs
    linear_combination hs

theorem charge_rational_of_ratio {A : Symbol} {r : ℚ}
    (hr : ratio A = (r : ℂ)) :
    charge A = ((A.mu : ℚ) * r - (A.w : ℚ) : ℚ) := by
  simp [charge, hr]

end Symbol
end
end Closure.Plane
