module

public import Closure.RationalMinimalPrefix
public import Closure.RationalAnnihilatorDecision

@[expose] public section

/-!
# Minimality and exact cyclic dimension of the returned polynomial

These statements refer to the coefficient list returned by the executable
Stage 20 solver. They do not replace that result by a separately chosen
minimal polynomial. The zero seed is included and returns the polynomial one.
-/

namespace Closure.RationalMinimal

open Polynomial
open Closure.RationalInfinityInput (FractionData polynomialOfList)
open Closure.RationalFiniteInput (Place)
open Closure.CyclicOperators

noncomputable section

local instance minimalDecisionRatFuncAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

/-- The actual output is monic, and the powers before its degree are independent.
Both facts are derived from execution; neither is an extra input hypothesis. -/
theorem check_eq_finiteOrbit_monic_independent (qs : List Place) (lam a f : FractionData)
    (cs : List ℚ) (h : RationalAnnihilator.check qs lam a f = .finiteOrbit cs) :
    (polynomialOfList cs).Monic ∧
      LinearIndependent ℚ (fun i : Fin (polynomialOfList cs).natDegree =>
        (RationalDifferential.differentialOperator ℚ lam.value a.value ^ i.val) f.value) := by
  unfold RationalAnnihilator.check at h
  cases hg : RationalGlobalInput.check qs lam a f with
  | invalidInput => simp [hg] at h
  | incompleteCover => simp [hg] at h
  | obstruction => simp [hg] at h
  | zeroOrbit =>
      simp only [hg, RationalAnnihilator.Result.finiteOrbit.injEq] at h
      subst cs
      rw [RationalAnnihilator.polynomialOfList_one, Polynomial.natDegree_one]
      exact ⟨Polynomial.monic_one, linearIndependent_empty_type⟩
  | bound N =>
      simp only [hg] at h
      cases hp : RationalAnnihilator.prefixCoefficients lam a f (N + 1) with
      | none => simp [hp] at h
      | some ds =>
          simp only [hp, RationalAnnihilator.Result.finiteOrbit.injEq] at h
          subst cs
          obtain ⟨hl, ha, hf, _, _, _⟩ :=
            (RationalGlobalInput.check_eq_bound_iff qs lam a f N).mp hg
          exact prefixCoefficients_some_monic_independent lam a f
            ((FractionData.isValid_iff lam).mp hl) ((FractionData.isValid_iff a).mp ha)
            ((FractionData.isValid_iff f).mp hf) (N + 1) ds hp

theorem check_eq_finiteOrbit_monic (qs : List Place) (lam a f : FractionData)
    (cs : List ℚ) (h : RationalAnnihilator.check qs lam a f = .finiteOrbit cs) :
    (polynomialOfList cs).Monic :=
  (check_eq_finiteOrbit_monic_independent qs lam a f cs h).1

/-- No nonzero annihilating polynomial has smaller degree than the returned one. -/
theorem check_eq_finiteOrbit_minimal_degree (qs : List Place) (lam a f : FractionData)
    (cs : List ℚ) (h : RationalAnnihilator.check qs lam a f = .finiteOrbit cs)
    (q : ℚ[X]) (hq : q ≠ 0)
    (hqv : Polynomial.aeval
      (RationalDifferential.differentialOperator ℚ lam.value a.value) q f.value = 0) :
    (polynomialOfList cs).natDegree ≤ q.natDegree := by
  exact annihilator_natDegree_ge_of_prefix_independent _ _
    (check_eq_finiteOrbit_monic_independent qs lam a f cs h).2 q hq hqv

/-- The returned degree is the exact dimension of the whole cyclic space. -/
theorem check_eq_finiteOrbit_finrank (qs : List Place) (lam a f : FractionData)
    (cs : List ℚ) (h : RationalAnnihilator.check qs lam a f = .finiteOrbit cs) :
    Module.finrank ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) =
        (polynomialOfList cs).natDegree := by
  obtain ⟨hp, hpv⟩ := RationalAnnihilator.check_eq_finiteOrbit_sound qs lam a f cs h
  exact cyclicSpan_finrank_eq_of_annihilator _ _ (polynomialOfList cs) hp hpv
    (check_eq_finiteOrbit_monic_independent qs lam a f cs h).2

/-- The computed polynomial generates the full annihilator ideal of the seed. -/
theorem check_eq_finiteOrbit_annihilator_iff_dvd (qs : List Place) (lam a f : FractionData)
    (cs : List ℚ) (h : RationalAnnihilator.check qs lam a f = .finiteOrbit cs) (q : ℚ[X]) :
    Polynomial.aeval (RationalDifferential.differentialOperator ℚ lam.value a.value)
      q f.value = 0 ↔ polynomialOfList cs ∣ q := by
  obtain ⟨hp, hpv⟩ := RationalAnnihilator.check_eq_finiteOrbit_sound qs lam a f cs h
  exact annihilator_iff_dvd_of_prefix_independent _ _ (polynomialOfList cs) hp hpv
    (check_eq_finiteOrbit_monic_independent qs lam a f cs h).2 q

/-- There is only one monic annihilator of this minimum degree. -/
theorem check_eq_finiteOrbit_unique (qs : List Place) (lam a f : FractionData)
    (cs : List ℚ) (h : RationalAnnihilator.check qs lam a f = .finiteOrbit cs)
    (q : ℚ[X]) (hq : q.Monic)
    (hqv : Polynomial.aeval
      (RationalDifferential.differentialOperator ℚ lam.value a.value) q f.value = 0)
    (hdeg : q.natDegree ≤ (polynomialOfList cs).natDegree) : q = polynomialOfList cs := by
  obtain ⟨hm, hli⟩ := check_eq_finiteOrbit_monic_independent qs lam a f cs h
  exact monic_annihilator_unique_of_prefix_independent _ _ (polynomialOfList cs) hm
    (RationalAnnihilator.check_eq_finiteOrbit_sound qs lam a f cs h).2 hli q hq hqv hdeg

end
end Closure.RationalMinimal
