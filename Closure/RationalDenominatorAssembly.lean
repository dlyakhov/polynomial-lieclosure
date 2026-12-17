module

public import Closure.RationalPoleSupport
public import Closure.CyclicOperatorClosures
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

@[expose] public section

/-!
# Assembling a denominator from finitely many local pole bounds

The irreducible factors come from the actual input denominator.  This module
proves that bounds on their multiplicities imply divisibility by the explicit
product.  In particular, no bound on factors outside this finite set is an
extra assumption: their absence follows from the operator's pole support.
-/

namespace Closure.RationalDenominatorAssembly
noncomputable section
open Polynomial UniqueFactorizationMonoid Closure.RationalPoleSupport
open Closure.CyclicOperators Closure.SingleOperator
open scoped Classical
variable {k : Type*} [Field k]

/-- The finite set of normalized irreducible factors of `P`. -/
def finitePlaces (P : k[X]) : Finset k[X] := by
  classical
  exact (normalizedFactors P).toFinset

theorem mem_finitePlaces {P q : k[X]} :
    q ∈ finitePlaces P ↔ q ∈ normalizedFactors P := by
  classical
  simp only [finitePlaces, Multiset.mem_toFinset]

theorem irreducible_of_mem_finitePlaces {P q : k[X]}
    (hq : q ∈ finitePlaces P) : Irreducible q :=
  irreducible_of_normalized_factor q (mem_finitePlaces.mp hq)

theorem dvd_of_mem_finitePlaces {P q : k[X]}
    (hq : q ∈ finitePlaces P) : q ∣ P :=
  dvd_of_mem_normalizedFactors (mem_finitePlaces.mp hq)

/-- The candidate denominator formed from the supplied natural pole orders. -/
def boundedDenominator (P : k[X]) (B : k[X] → ℕ) : k[X] :=
  ∏ q ∈ finitePlaces P, q ^ B q

theorem boundedDenominator_ne_zero (P : k[X]) (B : k[X] → ℕ) :
    boundedDenominator P B ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro q hq
  exact pow_ne_zero _ (irreducible_of_mem_finitePlaces hq).ne_zero

theorem place_power_dvd_boundedDenominator (P : k[X]) (B : k[X] → ℕ)
    {q : k[X]} (hq : q ∈ finitePlaces P) :
    q ^ B q ∣ boundedDenominator P B := by
  classical
  exact Finset.dvd_prod_of_mem (fun q => q ^ B q) hq

/-- The local-to-global divisibility step for normalized rational denominators. -/
theorem denom_dvd_boundedDenominator (P : k[X]) (hP : P ≠ 0)
    (B : k[X] → ℕ) (f : RatFunc k) (hsupport : SupportedBy P f)
    (hbound : ∀ q ∈ finitePlaces P, multiplicity q f.denom ≤ B q) :
    f.denom ∣ boundedDenominator P B := by
  classical
  apply (dvd_iff_multiplicity_le f.denom_ne_zero
    (boundedDenominator_ne_zero P B)).mpr
  intro q hq
  by_cases hdiv : q ∣ f.denom
  · have hqP := hsupport.irreducible_dvd hq.irreducible hdiv
    obtain ⟨p, hp, hqp⟩ := exists_mem_normalizedFactors_of_dvd hP hq.irreducible hqP
    have hpS : p ∈ finitePlaces P := mem_finitePlaces.mpr hp
    have hm : multiplicity q f.denom = multiplicity p f.denom :=
      multiplicity_eq_of_associated_left hqp.symm
    have hpow : q ^ multiplicity q f.denom ∣ p ^ B p := by
      apply pow_dvd_pow_of_dvd_of_le hqp.dvd
      rw [hm]
      exact hbound p hpS
    exact (FiniteMultiplicity.of_prime_left hq
      (boundedDenominator_ne_zero P B)).le_multiplicity_of_pow_dvd
        (hpow.trans (place_power_dvd_boundedDenominator P B hpS))
  · rw [multiplicity_eq_zero_of_not_dvd hdiv]
    exact Nat.zero_le _

/-- Pole support holds for the whole cyclic span, including arbitrary linear
combinations of iterates. -/
theorem cyclicSpan_le_supportedSubmodule (lam a f : RatFunc k) :
    cyclicSpan (Closure.RationalDifferential.differentialOperator k lam a) f ≤
      supportedSubmodule (inputDenominator lam a f) := by
  rw [cyclicSpan_eq_span_powers]
  apply Submodule.span_le.mpr
  rintro _ ⟨n, rfl⟩
  exact power_supportedBy_input lam a f n

theorem supportedBy_of_mem_cyclicSpan (lam a f g : RatFunc k)
    (hg : g ∈ cyclicSpan (Closure.RationalDifferential.differentialOperator k lam a) f) :
    SupportedBy (inputDenominator lam a f) g :=
  cyclicSpan_le_supportedSubmodule lam a f hg

/-- For differential orbits the only remaining local hypotheses are bounds at
the finite set of input factors. -/
theorem cyclic_denom_dvd_boundedDenominator (lam a f g : RatFunc k)
    (B : k[X] → ℕ)
    (hg : g ∈ cyclicSpan (Closure.RationalDifferential.differentialOperator k lam a) f)
    (hbound : ∀ q ∈ finitePlaces (inputDenominator lam a f),
      multiplicity q g.denom ≤ B q) :
    g.denom ∣ boundedDenominator (inputDenominator lam a f) B :=
  denom_dvd_boundedDenominator _ (inputDenominator_ne_zero lam a f) B g
    (supportedBy_of_mem_cyclicSpan lam a f g hg) hbound

end
end Closure.RationalDenominatorAssembly
