module

public import Closure.PlaneLocalOrder
public import Closure.RationalScalarIntegerRoot
public import Mathlib.Tactic

@[expose] public section

/-!
# Stage 34: exact rational arithmetic for local C1 symbols

The geometric local dichotomy and the Taylor lifting theorem are already in
`PlaneLocalOrder`. This module supplies the missing *finite arithmetic test*
for the symbol resonance condition, including negative integer roots.

`RationalData` carries proof that the reduced degree is positive and that the
symbol's direction is nonzero. These are not unchecked assumptions about a
concrete field: a caller constructing this data from Taylor coefficients
must prove the equalities to its actual projective symbol.

No new axiom and no `native_decide` is used.
-/

namespace Closure.Plane.C1

open Closure.RationalScalarIntegerRoot

/-- The rational symbol resonance condition for all nonnegative integers.
The output is computable without an unbounded search. -/
def resonanceOK (kappa lam : ℚ) : Bool :=
  if lam = 0 then decide (kappa ≠ 0)
  else
    match Closure.RationalScalarIntegerRoot.find lam kappa with
    | none => true
    | some z => decide (z < 0)

/-- A successful finite test excludes **every** nonnegative resonance. -/
theorem resonanceOK_sound (kappa lam : ℚ)
    (h : resonanceOK kappa lam = true) (j : ℕ) :
    kappa + (j : ℚ) * lam ≠ 0 := by
  by_cases hl : lam = 0
  · simp only [resonanceOK, if_pos hl] at h
    have hk : kappa ≠ 0 := by simpa only [decide_eq_true_eq] using h
    simpa [hl] using hk
  · simp only [resonanceOK, if_neg hl] at h
    cases hf : Closure.RationalScalarIntegerRoot.find lam kappa with
    | none =>
        have hn := (Closure.RationalScalarIntegerRoot.find_eq_none_iff lam kappa).mp hf
        intro hzero
        apply hn (j : ℤ)
        simpa [Closure.RationalScalarIntegerRoot.IntegerRoot, add_comm, mul_comm] using hzero
    | some z =>
        have hz : z < 0 := by simpa [hf] using h
        have hroot := Closure.RationalScalarIntegerRoot.find_eq_some_sound lam kappa z hf
        intro hzero
        have hj : Closure.RationalScalarIntegerRoot.IntegerRoot lam kappa (j : ℤ) := by
          simpa [Closure.RationalScalarIntegerRoot.IntegerRoot, add_comm, mul_comm] using hzero
        have heq := Closure.RationalScalarIntegerRoot.integerRoot_unique lam kappa hl z (j : ℤ) hroot hj
        omega

/-- The finite arithmetic test is also complete for rational symbols. -/
theorem resonanceOK_complete (kappa lam : ℚ)
    (h : ∀ j : ℕ, kappa + (j : ℚ) * lam ≠ 0) :
    resonanceOK kappa lam = true := by
  by_cases hl : lam = 0
  · have hk : kappa ≠ 0 := by simpa [hl] using h 0
    simp [resonanceOK, hl, hk]
  · simp only [resonanceOK, if_neg hl]
    cases hf : Closure.RationalScalarIntegerRoot.find lam kappa with
    | none => simp [hf]
    | some z =>
        have hz : z < 0 := by
          by_contra hn
          have hz0 : 0 ≤ z := le_of_not_gt hn
          have hjz : ((z.toNat : ℕ) : ℤ) = z := by omega
          have hroot := Closure.RationalScalarIntegerRoot.find_eq_some_sound lam kappa z hf
          have heq : kappa + (z.toNat : ℚ) * lam = 0 := by
            have hc : (z : ℚ) = (z.toNat : ℚ) := by exact_mod_cast hjz.symm
            simpa [Closure.RationalScalarIntegerRoot.IntegerRoot, hc, add_comm, mul_comm] using hroot
          exact (h z.toNat) heq
        simp [hf, hz]

/-- No complex arithmetic is evaluated by this test; the result only uses ℚ. -/
theorem resonanceOK_iff (kappa lam : ℚ) :
    resonanceOK kappa lam = true ↔
      ∀ j : ℕ, kappa + (j : ℚ) * lam ≠ 0 :=
  ⟨resonanceOK_sound kappa lam, resonanceOK_complete kappa lam⟩

/-- A nonzero rational homogeneous monomial symbol. -/
structure RationalData where
  mu : ℕ
  mu_pos : 0 < mu
  w : ℤ
  uy : ℚ
  uz : ℚ
  nonzero : uy ≠ 0 ∨ uz ≠ 0

def RationalData.kappa (A B : RationalData) : ℚ :=
  A.uy * (B.w : ℚ) + A.uz * ((B.mu : ℚ) - (B.w : ℚ))

def RationalData.bracketY (A B : RationalData) : ℚ :=
  A.kappa B * B.uy - B.kappa A * A.uy

def RationalData.bracketZ (A B : RationalData) : ℚ :=
  A.kappa B * B.uz - B.kappa A * A.uz

/-- This is an executable C1 symbol test, **not** a test of field membership. -/
def RationalData.check (A B : RationalData) : Bool :=
  decide (A.bracketY B ≠ 0 ∨ A.bracketZ B ≠ 0) &&
  resonanceOK (A.kappa B) (A.kappa A)

noncomputable def RationalData.toSymbol (A : RationalData) : Closure.Plane.Symbol where
  mu := A.mu
  mu_pos := A.mu_pos
  w := A.w
  uy := (A.uy : ℂ)
  uz := (A.uz : ℂ)
  direction_ne_zero := by
    rcases A.nonzero with ha | ha
    · left; exact_mod_cast ha
    · right; exact_mod_cast ha

theorem RationalData.toSymbol_kappa (A B : RationalData) :
    Closure.Plane.Symbol.kappa A.toSymbol B.toSymbol = (A.kappa B : ℂ) := by
  change (A.uy : ℂ) * (B.w : ℂ) +
      (A.uz : ℂ) * ((B.mu : ℂ) - (B.w : ℂ)) =
      ((A.uy * (B.w : ℚ) + A.uz * ((B.mu : ℚ) - (B.w : ℚ)) : ℚ) : ℂ)
  push_cast
  ring

theorem RationalData.toSymbol_bracketZero_iff (A B : RationalData) :
    Closure.Plane.Symbol.BracketZero A.toSymbol B.toSymbol ↔
      A.bracketY B = 0 ∧ A.bracketZ B = 0 := by
  change
    (Closure.Plane.Symbol.kappa A.toSymbol B.toSymbol * (B.uy : ℂ) =
       Closure.Plane.Symbol.kappa B.toSymbol A.toSymbol * (A.uy : ℂ)) ∧
    (Closure.Plane.Symbol.kappa A.toSymbol B.toSymbol * (B.uz : ℂ) =
       Closure.Plane.Symbol.kappa B.toSymbol A.toSymbol * (A.uz : ℂ)) ↔
    (A.bracketY B = 0 ∧ A.bracketZ B = 0)
  rw [RationalData.toSymbol_kappa, RationalData.toSymbol_kappa]
  simp only [RationalData.bracketY, RationalData.bracketZ, sub_eq_zero]
  constructor
  · rintro ⟨hy, hz⟩
    constructor
    · exact_mod_cast hy
    · exact_mod_cast hz
  · rintro ⟨hy, hz⟩
    constructor
    · exact_mod_cast hy
    · exact_mod_cast hz

/-- Passing the finite exact test supplies the existing analytic/algebraic
witness predicate used by the formally proved local C1 theorem. -/
theorem RationalData.check_sound (A B : RationalData)
    (h : A.check B = true) :
    Closure.Plane.Symbol.Witness A.toSymbol B.toSymbol := by
  have hparts := Bool.and_eq_true_iff.mp h
  have hbr : ¬ Closure.Plane.Symbol.BracketZero A.toSymbol B.toSymbol := by
    intro hz
    have hzero := (A.toSymbol_bracketZero_iff B).mp hz
    have hnon : A.bracketY B ≠ 0 ∨ A.bracketZ B ≠ 0 := by
      simpa only [decide_eq_true_eq] using hparts.1
    exact hnon.elim (fun hn => hn hzero.1) (fun hn => hn hzero.2)
  refine ⟨hbr, ?_⟩
  intro j
  have hnon := resonanceOK_sound (A.kappa B) (A.kappa A) hparts.2 j
  intro hz
  apply hnon
  have hcast : (((A.kappa B + (j : ℚ) * A.kappa A) : ℚ) : ℂ) = 0 := by
    simpa [RationalData.toSymbol_kappa, Closure.Plane.Symbol.lambda] using hz
  exact_mod_cast hcast

/-- The total arithmetic checker is *complete* for rational symbols.
This is distinct from completeness of the search over Taylor points and
projective lines. -/
theorem RationalData.check_complete (A B : RationalData)
    (h : Closure.Plane.Symbol.Witness A.toSymbol B.toSymbol) :
    A.check B = true := by
  have hbr : A.bracketY B ≠ 0 ∨ A.bracketZ B ≠ 0 := by
    by_contra hn
    have hz : A.bracketY B = 0 ∧ A.bracketZ B = 0 := by
      simpa only [not_ne_iff] using (not_or.mp hn)
    exact h.1 ((A.toSymbol_bracketZero_iff B).mpr hz)
  have hres : ∀ j : ℕ, A.kappa B + (j : ℚ) * A.kappa A ≠ 0 := by
    intro j hz
    have hcast := congrArg (fun q : ℚ => (q : ℂ)) hz
    have heq : Closure.Plane.Symbol.kappa A.toSymbol B.toSymbol +
        (j : ℂ) * Closure.Plane.Symbol.lambda A.toSymbol = 0 := by
      simpa [RationalData.toSymbol_kappa, Closure.Plane.Symbol.lambda] using hcast
    exact h.2 j heq
  have hcheck := (resonanceOK_iff (A.kappa B) (A.kappa A)).mpr hres
  simp [RationalData.check, hbr, hcheck]

/-- Exact decidability of the C1 *symbol predicate* over ℚ. -/
theorem RationalData.check_iff (A B : RationalData) :
    A.check B = true ↔ Closure.Plane.Symbol.Witness A.toSymbol B.toSymbol :=
  ⟨A.check_sound B, A.check_complete B⟩

end Closure.Plane.C1
