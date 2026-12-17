module

public import Closure.ExecutablePolynomial

@[expose] public section

/-!
# Executable division by a monic polynomial

The recursive call strictly decreases the dividend's polynomial degree.
The proof matches the standard mathematical division algorithm.  Inputs
whose divisor is not monic receive the same totalized outputs as Mathlib.
-/

namespace Closure.ExecutablePolynomial

open Polynomial

/-- Executable long division with an erased proof of monicity. -/
def divModAux (p q : ℚ[X]) (hq : q.Monic) : ℚ[X] × ℚ[X] :=
  if h : q.degree ≤ p.degree ∧ RationalResidueRoot.zeroTest p = false then
    let z := monomial (p.natDegree - q.natDegree) p.leadingCoeff
    let dm := divModAux (sub p (mul q z)) q hq
    (add z dm.1, dm.2)
  else (zero, p)
termination_by p
 decreasing_by
  have hp : p ≠ 0 := by
    intro hp
    have hz := (RationalResidueRoot.zeroTest_iff p).mpr hp
    simp [h.2] at hz
  change (sub p (mul q (monomial (p.natDegree - q.natDegree) p.leadingCoeff))).degree < p.degree
  simpa only [sub_eq, mul_eq, monomial_eq, Polynomial.C_mul_X_pow_eq_monomial] using
    Polynomial.div_wf_lemma ⟨h.1, hp⟩ hq

/-- The quotient and remainder, with the conventional nonmonic fallback. -/
def divModByMonic (p q : ℚ[X]) : ℚ[X] × ℚ[X] :=
  if hq : q.leadingCoeff = 1 then divModAux p q hq else (zero, p)

def divByMonic (p q : ℚ[X]) : ℚ[X] := (divModByMonic p q).1

def modByMonic (p q : ℚ[X]) : ℚ[X] := (divModByMonic p q).2

theorem divModAux_eq (p q : ℚ[X]) (hq : q.Monic) :
    divModAux p q hq = Polynomial.divModByMonicAux p hq := by
  classical
  by_cases h : q.degree ≤ p.degree ∧ p ≠ 0
  · have hz : RationalResidueRoot.zeroTest p = false := by
      apply Bool.eq_false_iff.mpr
      intro hz
      exact h.2 ((RationalResidueRoot.zeroTest_iff p).mp hz)
    have hex : q.degree ≤ p.degree ∧ RationalResidueRoot.zeroTest p = false := ⟨h.1, hz⟩
    rw [divModAux, Polynomial.divModByMonicAux]
    simp only [hz, h.1, h.2, and_self, dite_true]
    rw [divModAux_eq (sub p (mul q (monomial (p.natDegree - q.natDegree) p.leadingCoeff))) q hq]
    simp only [add_eq, sub_eq, mul_eq, monomial_eq, Polynomial.C_mul_X_pow_eq_monomial]
    simp_all
  · have hex : ¬ (q.degree ≤ p.degree ∧ RationalResidueRoot.zeroTest p = false) := by
      intro hh
      apply h
      refine ⟨hh.1, ?_⟩
      intro hp
      have hz := (RationalResidueRoot.zeroTest_iff p).mpr hp
      simp [hh.2] at hz
    rw [divModAux, Polynomial.divModByMonicAux]
    simp only [hex, h, dite_false, zero_eq]
termination_by p
 decreasing_by
  change (sub p (mul q (monomial (p.natDegree - q.natDegree) p.leadingCoeff))).degree < p.degree
  simpa only [sub_eq, mul_eq, monomial_eq, Polynomial.C_mul_X_pow_eq_monomial] using
    Polynomial.div_wf_lemma h hq

/-- Executable quotient agrees with Mathlib for every monic divisor. -/
theorem divByMonic_eq (p q : ℚ[X]) (hq : q.Monic) : divByMonic p q = p /ₘ q := by
  unfold divByMonic divModByMonic Polynomial.divByMonic
  simp only [show q.leadingCoeff = 1 from hq, hq, dite_true]
  exact congrArg Prod.fst (divModAux_eq p q hq)

/-- Executable remainder agrees with Mathlib for every monic divisor. -/
theorem modByMonic_eq (p q : ℚ[X]) (hq : q.Monic) : modByMonic p q = p %ₘ q := by
  unfold modByMonic divModByMonic Polynomial.modByMonic
  simp only [show q.leadingCoeff = 1 from hq, hq, dite_true]
  exact congrArg Prod.snd (divModAux_eq p q hq)

/-- Long division reconstructs its input dividend. -/
theorem modByMonic_add_div (p q : ℚ[X]) (hq : q.Monic) :
    modByMonic p q + q * divByMonic p q = p := by
  rw [modByMonic_eq p q hq, divByMonic_eq p q hq]
  exact Polynomial.modByMonic_add_div p q

/-- The computed remainder has strictly smaller degree than the monic divisor. -/
theorem degree_modByMonic_lt (p q : ℚ[X]) (hq : q.Monic) :
    (modByMonic p q).degree < q.degree := by
  rw [modByMonic_eq p q hq]
  exact Polynomial.degree_modByMonic_lt p hq

theorem natDegree_modByMonic_lt (p q : ℚ[X]) (hq : q.Monic) (hq1 : q ≠ 1) :
    (modByMonic p q).natDegree < q.natDegree := by
  rw [modByMonic_eq p q hq]
  exact Polynomial.natDegree_modByMonic_lt p hq hq1

/-- Vanishing of the executable remainder is exactly divisibility. -/
theorem modByMonic_eq_zero_iff_dvd (p q : ℚ[X]) (hq : q.Monic) :
    modByMonic p q = 0 ↔ q ∣ p := by
  rw [modByMonic_eq p q hq]
  exact Polynomial.modByMonic_eq_zero_iff_dvd hq

theorem divByMonic_eq_all (p q : ℚ[X]) : divByMonic p q = p /ₘ q := by
  classical
  by_cases hq : q.Monic
  · exact divByMonic_eq p q hq
  · have hl : q.leadingCoeff ≠ 1 := hq
    simp only [divByMonic, divModByMonic, hl, dite_false, zero_eq,
      Polynomial.divByMonic_eq_of_not_monic p hq]

theorem modByMonic_eq_all (p q : ℚ[X]) : modByMonic p q = p %ₘ q := by
  classical
  by_cases hq : q.Monic
  · exact modByMonic_eq p q hq
  · have hl : q.leadingCoeff ≠ 1 := hq
    simp only [modByMonic, divModByMonic, hl, dite_false,
      Polynomial.modByMonic_eq_of_not_monic p hq]

end Closure.ExecutablePolynomial
