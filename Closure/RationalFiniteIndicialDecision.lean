module

public import Closure.RationalFiniteIndicial
public import Closure.RationalRegularResidue
public import Closure.RationalResiduePencil

@[expose] public section

/-!
# Exact integer-root decision for the actual finite-place indicial expression

The scaled rational coefficients are regular at the irreducible place. Their
normalized numerators and denominators give the polynomial pencil passed to
the previously verified coefficient test. This file proves agreement with the
actual Laurent indicial equation. Extracting normalized `RatFunc` data remains
noncomputable in this interface; the coefficient test itself is executable.
-/

namespace Closure.RationalFiniteIndicialDecision

noncomputable section
open Polynomial
open Closure.RationalFiniteIndicial Closure.RationalPrimeLocalOrbit

/-- Reduced coefficient of the integer unknown after clearing denominators. -/
def pencilA (q : ℚ[X]) (lam a : RatFunc ℚ) (r : ℕ) : ℚ[X] :=
  ((scaledDerivative q lam r).num * (scaledMultiplier q a r).denom) %ₘ q

/-- Reduced constant coefficient after clearing denominators. -/
def pencilB (q : ℚ[X]) (lam a : RatFunc ℚ) (r : ℕ) : ℚ[X] :=
  ((scaledMultiplier q a r).num * (scaledDerivative q lam r).denom) %ₘ q

/-- The exact arithmetic integer-root test applied to the actual scaled data. -/
def findRoot (q : ℚ[X]) (lam a : RatFunc ℚ) (r : ℕ) : Option ℤ :=
  RationalResidueRoot.findIntegerRoot (pencilA q lam a r) (pencilB q lam a r)

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The normalized denominators of both scaled coefficients are regular at `q`. -/
theorem scaled_denominators_regular (q : ℚ[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (lam a : RatFunc ℚ)
    (r : ℕ) (hr : 0 < r) (hdepth : (r : ℤ) = depth q lam a) :
    ¬ q ∣ (scaledDerivative q lam r).denom ∧
    ¬ q ∣ (scaledMultiplier q a r).denom := by
  constructor
  · exact RationalRegularResidue.not_dvd_denom_of_supportedFrom q hq c hc _
      (scaledDerivative_supportedFrom q hq c hc lam a r hr hdepth)
  · exact RationalRegularResidue.not_dvd_denom_of_supportedFrom q hq c hc _
      (scaledMultiplier_supportedFrom q hq c hc lam a r hr hdepth)

/-- The actual finite-place indicial equation equals the equation evaluated
from the normalized scaled rational coefficients. -/
theorem fraction_pencil_iff_indicial (q : ℚ[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (lam a : RatFunc ℚ)
    (r : ℕ) (hr : 0 < r) (hdepth : (r : ℤ) = depth q lam a) (s : ℤ) :
    Polynomial.aeval c (scaledDerivative q lam r).num /
        Polynomial.aeval c (scaledDerivative q lam r).denom * (s : K) +
      Polynomial.aeval c (scaledMultiplier q a r).num /
        Polynomial.aeval c (scaledMultiplier q a r).denom = 0 ↔
      indicialAtRoot c lam a s = 0 := by
  have hA := RationalRegularResidue.coeff_zero_expansion_of_supportedFrom q hq c hc _
    (scaledDerivative_supportedFrom q hq c hc lam a r hr hdepth)
  have hB := RationalRegularResidue.coeff_zero_expansion_of_supportedFrom q hq c hc _
    (scaledMultiplier_supportedFrom q hq c hc lam a r hr hdepth)
  have h := scaled_pencil_zero_iff_indicial q hq c hc lam a r hr hdepth s
  change (RationalFinitePoint.expansionAt c
      (RationalScalarExtension.embed (algebraMap ℚ K) (scaledDerivative q lam r))).coeff 0 *
      (s : K) + (RationalFinitePoint.expansionAt c
      (RationalScalarExtension.embed (algebraMap ℚ K) (scaledMultiplier q a r))).coeff 0 = 0 ↔
      indicialAtRoot c lam a s = 0 at h
  rw [hA, hB] at h
  exact h

/-- Every returned integer is a root of the actual Laurent indicial expression. -/
theorem findRoot_eq_some_sound (q : ℚ[X]) (hq : Irreducible q) (hm : q.Monic)
    (c : K) (hc : Polynomial.aeval c q = 0) (lam a : RatFunc ℚ)
    (r : ℕ) (hr : 0 < r) (hdepth : (r : ℤ) = depth q lam a) (s : ℤ)
    (hs : findRoot q lam a r = some s) : indicialAtRoot c lam a s = 0 := by
  obtain ⟨hDA, hDB⟩ := scaled_denominators_regular q hq c hc lam a r hr hdepth
  apply (fraction_pencil_iff_indicial q hq c hc lam a r hr hdepth s).mp
  exact RationalResiduePencil.findIntegerRoot_fractions_eq_some_sound q hq hm c hc
    (scaledDerivative q lam r).num (scaledDerivative q lam r).denom
    (scaledMultiplier q a r).num (scaledMultiplier q a r).denom hDA hDB s hs

/-- Completeness: no integer indicial root is missed. -/
theorem findRoot_isSome_iff (q : ℚ[X]) (hq : Irreducible q) (hm : q.Monic)
    (c : K) (hc : Polynomial.aeval c q = 0) (lam a : RatFunc ℚ)
    (r : ℕ) (hr : 0 < r) (hdepth : (r : ℤ) = depth q lam a) :
    (findRoot q lam a r).isSome = true ↔ ∃ s : ℤ, indicialAtRoot c lam a s = 0 := by
  obtain ⟨hDA, hDB⟩ := scaled_denominators_regular q hq c hc lam a r hr hdepth
  unfold findRoot pencilA pencilB
  rw [RationalResiduePencil.findIntegerRoot_fractions_isSome_iff q hq hm c hc _ _ _ _ hDA hDB]
  exact exists_congr fun s => fraction_pencil_iff_indicial q hq c hc lam a r hr hdepth s

/-- Failure of the finite arithmetic test excludes every integer indicial root. -/
theorem findRoot_eq_none_iff (q : ℚ[X]) (hq : Irreducible q) (hm : q.Monic)
    (c : K) (hc : Polynomial.aeval c q = 0) (lam a : RatFunc ℚ)
    (r : ℕ) (hr : 0 < r) (hdepth : (r : ℤ) = depth q lam a) :
    findRoot q lam a r = none ↔ ¬ ∃ s : ℤ, indicialAtRoot c lam a s = 0 := by
  rw [← findRoot_isSome_iff q hq hm c hc lam a r hr hdepth]
  cases findRoot q lam a r <;> simp

/-- At a singular place the integer indicial root, if it exists, is unique. -/
theorem indicialRoot_unique (q : ℚ[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (lam a : RatFunc ℚ)
    (hr : 0 < depth q lam a) (s t : ℤ)
    (hs : indicialAtRoot c lam a s = 0) (ht : indicialAtRoot c lam a t = 0) : s = t := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hr' : 0 < RationalFinitePoint.depthAt c
      (RationalScalarExtension.embed (algebraMap ℚ K) lam)
      (RationalScalarExtension.embed (algebraMap ℚ K) a) := by
    rw [depthAt_embed_eq_depth q hq c hc]
    exact hr
  have hlead := RationalFinitePoint.principal_ne_zero_of_integer_root c
    (RationalScalarExtension.embed (algebraMap ℚ K) lam)
    (RationalScalarExtension.embed (algebraMap ℚ K) a) hr' s hs
  exact LaurentIndicial.indicial_integer_root_unique _ _ _ s t hlead hs ht

/-- Exact output characterization, using uniqueness at positive depth. -/
theorem findRoot_eq_some_iff (q : ℚ[X]) (hq : Irreducible q) (hm : q.Monic)
    (c : K) (hc : Polynomial.aeval c q = 0) (lam a : RatFunc ℚ)
    (r : ℕ) (hr : 0 < r) (hdepth : (r : ℤ) = depth q lam a) (s : ℤ) :
    findRoot q lam a r = some s ↔ indicialAtRoot c lam a s = 0 := by
  constructor
  · exact findRoot_eq_some_sound q hq hm c hc lam a r hr hdepth s
  · intro hs
    have hsome := (findRoot_isSome_iff q hq hm c hc lam a r hr hdepth).mpr ⟨s, hs⟩
    cases hfind : findRoot q lam a r with
    | none => simp [hfind] at hsome
    | some t =>
      have ht := findRoot_eq_some_sound q hq hm c hc lam a r hr hdepth t hfind
      have hpos : 0 < depth q lam a := by omega
      have hts := indicialRoot_unique q hq c hc lam a hpos t s ht hs
      simp only [hts]

end
end Closure.RationalFiniteIndicialDecision
