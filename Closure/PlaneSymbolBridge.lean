module

public import Closure.PlaneSymbols
public import Closure.PlaneRationalSymbols

@[expose] public section

/-! # Transfer from complex lowest symbols to rational arithmetic -/

namespace Closure.Plane

noncomputable section

namespace Symbol

def rationalForm (A : Symbol) (r : ℚ) : RatSymbol where
  mu := A.mu
  w := A.w
  rho := r
  mu_pos := by exact_mod_cast A.mu_pos

theorem rationalForm_charge_cast (A : Symbol) (r : ℚ)
    (hr : ratio A = (r : ℂ)) :
    ((rationalForm A r).charge : ℂ) = charge A := by
  simp [rationalForm, RatSymbol.charge, charge, hr]

theorem rationalForm_cross_cast (A B : Symbol) (r s : ℚ)
    (hr : ratio A = (r : ℂ)) :
    ((rationalForm A r).cross (rationalForm B s) : ℂ) =
      (B.mu : ℂ) * ratio A - (B.w : ℂ) := by
  simp [rationalForm, RatSymbol.cross, hr]

theorem rationalForm_same {A B : Symbol} {r s : ℚ}
    (hr : ratio A = (r : ℂ)) (hs : ratio B = (s : ℂ))
    (hratio : ratio A = ratio B) (hcharge : charge A = charge B) :
    RatSymbol.Same (rationalForm A r) (rationalForm B s) := by
  constructor
  · change r = s
    exact_mod_cast (hr.symm.trans (hratio.trans hs))
  · apply (Rat.cast_injective (α := ℂ))
    simpa only [rationalForm_charge_cast A r hr,
      rationalForm_charge_cast B s hs] using hcharge

/-- Exact resonance failure implies the weaker ordered arithmetic condition. -/
theorem rationalForm_failure {A B : Symbol} {r s : ℚ}
    (hA : Nonradial A) (hr : ratio A = (r : ℂ)) (hs : ratio B = (s : ℂ))
    (hf : ¬ Witness A B) :
    RatSymbol.Failure (rationalForm A r) (rationalForm B s) := by
  rcases failure_normalized hA hf with ⟨j, hj⟩ | hp
  · have hjQ : (rationalForm A r).cross (rationalForm B s) +
        (j : ℚ) * (rationalForm A r).charge = 0 := by
      have hcast : (((rationalForm A r).cross (rationalForm B s) +
          (j : ℚ) * (rationalForm A r).charge : ℚ) : ℂ) = 0 := by
        push_cast
        rw [rationalForm_cross_cast A B r s hr,
          rationalForm_charge_cast A r hr]
        exact hj
      exact_mod_cast hcast
    constructor
    · intro hc
      simpa [hc] using hjQ
    · intro hc
      left
      have heq : (rationalForm A r).cross (rationalForm B s) /
          (rationalForm A r).charge = -(j : ℚ) := by
        apply (div_eq_iff hc).mpr
        linarith
      rw [heq]
      exact neg_nonpos.mpr (Nat.cast_nonneg j)
  · have hsame := rationalForm_same hr hs hp.2.1.symm hp.2.2.symm
    constructor
    · intro hc
      rw [RatSymbol.cross_eq_of_same hsame, hc]
    · intro _
      exact Or.inr hsame

theorem rationalForm_zeroBracket {A B : Symbol} {r s : ℚ}
    (hA : Nonradial A) (hB : Nonradial B)
    (hr : ratio A = (r : ℂ)) (hs : ratio B = (s : ℂ)) :
    BracketZero A B ↔ RatSymbol.ZeroBracket (rationalForm A r) (rationalForm B s) := by
  constructor
  · intro hz
    by_cases hk : kappa A B = 0
    · right
      have hk' := bracketZero_cross hz hk
      have hab : (B.mu : ℂ) * ratio A - (B.w : ℂ) = 0 := by
        apply (mul_eq_zero.mp ?_).resolve_left hA
        rwa [← kappa_eq A B hA]
      have hba : (A.mu : ℂ) * ratio B - (A.w : ℂ) = 0 := by
        apply (mul_eq_zero.mp ?_).resolve_left hB
        rwa [← kappa_eq B A hB]
      constructor
      · have : ((rationalForm A r).cross (rationalForm B s) : ℂ) = 0 := by
          simpa only [rationalForm_cross_cast A B r s hr] using hab
        exact_mod_cast this
      · have : ((rationalForm B s).cross (rationalForm A r) : ℂ) = 0 := by
          simpa only [rationalForm_cross_cast B A s r hs] using hba
        exact_mod_cast this
    · left
      have hp := bracketZero_parallel_data hA hz hk
      exact rationalForm_same hr hs hp.2.1.symm hp.2.2.symm
  · rintro (hp | hp)
    · have hratio : ratio A = ratio B := by
        rw [hr, hs]
        exact_mod_cast hp.1
      have hcharge : charge A = charge B := by
        rw [← rationalForm_charge_cast A r hr, ← rationalForm_charge_cast B s hs]
        exact_mod_cast hp.2
      exact bracketZero_of_same hA hB hratio hcharge
    · have hab : kappa A B = 0 := by
        rw [kappa_eq A B hA, ← rationalForm_cross_cast A B r s hr, hp.1]
        simp
      have hba : kappa B A = 0 := by
        rw [kappa_eq B A hB, ← rationalForm_cross_cast B A s r hs, hp.2]
        simp
      simp [BracketZero, hab, hba]

end Symbol
end
end Closure.Plane
