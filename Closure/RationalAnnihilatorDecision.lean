module

public import Closure.RationalAnnihilatorPrefix
public import Closure.RationalExecutableDecision

@[expose] public section

/-!
# A terminating rational orbit solver returning an explicit annihilator

The new finite answer contains a concrete list of rational coefficients.
Forgetting that list gives exactly the verified Stage 19 decision. The list
itself is proved to represent a nonzero polynomial that annihilates the
original orbit. No coefficient search, factor discovery, or new assumption
of finite-dimensionality is used in the executable construction.
-/

namespace Closure.RationalAnnihilator

open Polynomial
open Closure.RationalInfinityInput (FractionData polynomialOfList)
open Closure.RationalFiniteInput (Place)

inductive Result where
  | invalidInput
  | incompleteCover
  | finiteOrbit (coefficients : List ℚ)
  | infiniteOrbit
  deriving Repr, DecidableEq

/-- Forget only the explicit polynomial, retaining the mathematical decision. -/
def Result.forget : Result → RationalExecutable.Result
  | .invalidInput => .invalidInput
  | .incompleteCover => .incompleteCover
  | .finiteOrbit _ => .finiteOrbit
  | .infiniteOrbit => .infiniteOrbit

/-- A complete decision with an explicit positive certificate. The constant
polynomial one is returned for the zero seed. -/
def check (qs : List Place) (lam a f : FractionData) : Result :=
  match RationalGlobalInput.check qs lam a f with
  | .invalidInput => .invalidInput
  | .zeroOrbit => .finiteOrbit [1]
  | .incompleteCover => .incompleteCover
  | .obstruction => .infiniteOrbit
  | .bound N =>
      match prefixCoefficients lam a f (N + 1) with
      | none => .infiniteOrbit
      | some cs => .finiteOrbit cs

/-- The new executable solver refines the previous one on every input. -/
theorem forget_check (qs : List Place) (lam a f : FractionData) :
    (check qs lam a f).forget = RationalExecutable.check qs lam a f := by
  unfold check RationalExecutable.check
  cases hg : RationalGlobalInput.check qs lam a f with
  | invalidInput => rfl
  | zeroOrbit => rfl
  | incompleteCover => rfl
  | obstruction => rfl
  | bound N =>
      cases hp : prefixCoefficients lam a f (N + 1) with
      | none =>
          have hi := (prefixCoefficients_eq_none_iff lam a f (N + 1)).mp hp
          simp only [hp, Result.forget, hi, ite_true]
      | some cs =>
          have hi : RationalExecutable.prefixIndependent lam a f (N + 1) = false := by
            apply Bool.eq_false_iff.mpr
            intro ht
            have hn := (prefixCoefficients_eq_none_iff lam a f (N + 1)).mpr ht
            simp only [hp, Option.some_ne_none] at hn
          simp only [hp, Result.forget, hi, Bool.false_eq_true, ite_false]

theorem exists_coefficients_iff_finiteResult (qs : List Place) (lam a f : FractionData) :
    (∃ cs, check qs lam a f = .finiteOrbit cs) ↔
      RationalExecutable.check qs lam a f = .finiteOrbit := by
  rw [← forget_check]
  cases check qs lam a f <;> simp [Result.forget]

theorem check_eq_infiniteOrbit_iff (qs : List Place) (lam a f : FractionData) :
    check qs lam a f = .infiniteOrbit ↔
      RationalExecutable.check qs lam a f = .infiniteOrbit := by
  rw [← forget_check]
  cases check qs lam a f <;> simp [Result.forget]

theorem check_eq_invalidInput_iff (qs : List Place) (lam a f : FractionData) :
    check qs lam a f = .invalidInput ↔ ¬ (lam.Valid ∧ a.Valid ∧ f.Valid) := by
  rw [← RationalExecutable.check_eq_invalidInput_iff, ← forget_check]
  cases check qs lam a f <;> simp [Result.forget]

theorem check_eq_incompleteCover_iff (qs : List Place) (lam a f : FractionData) :
    check qs lam a f = .incompleteCover ↔
      RationalExecutable.check qs lam a f = .incompleteCover := by
  rw [← forget_check]
  cases check qs lam a f <;> simp [Result.forget]

@[simp] theorem polynomialOfList_one : polynomialOfList [1] = (1 : ℚ[X]) :=
  ExecutablePolynomial.one_eq

noncomputable section

local instance decisionAnnihilatorRatFuncRationalAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

open Closure.CyclicOperators

/-- Every positive answer contains an actual nonzero annihilating polynomial.
No extra validity or coverage assumption is required of the caller. -/
theorem check_eq_finiteOrbit_sound (qs : List Place) (lam a f : FractionData)
    (cs : List ℚ) (h : check qs lam a f = .finiteOrbit cs) :
    polynomialOfList cs ≠ 0 ∧
      Polynomial.aeval (RationalDifferential.differentialOperator ℚ lam.value a.value)
        (polynomialOfList cs) f.value = 0 := by
  unfold check at h
  cases hg : RationalGlobalInput.check qs lam a f with
  | invalidInput => simp [hg] at h
  | incompleteCover => simp [hg] at h
  | obstruction => simp [hg] at h
  | zeroOrbit =>
      simp only [hg, Result.finiteOrbit.injEq] at h
      subst cs
      have hz := RationalGlobalInput.check_eq_zeroOrbit_value_eq_zero qs lam a f hg
      simp [hz]
  | bound N =>
      simp only [hg] at h
      cases hp : prefixCoefficients lam a f (N + 1) with
      | none => simp [hp] at h
      | some ds =>
          simp only [hp, Result.finiteOrbit.injEq] at h
          subst cs
          obtain ⟨hl, ha, hf, _, _, _⟩ :=
            (RationalGlobalInput.check_eq_bound_iff qs lam a f N).mp hg
          exact prefixCoefficients_some_sound lam a f
            ((FractionData.isValid_iff lam).mp hl) ((FractionData.isValid_iff a).mp ha)
            ((FractionData.isValid_iff f).mp hf) (N + 1) ds hp

theorem check_eq_finiteOrbit_finiteDimensional (qs : List Place) (lam a f : FractionData)
    (cs : List ℚ) (h : check qs lam a f = .finiteOrbit cs) :
    FiniteDimensional ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) := by
  obtain ⟨hp, hz⟩ := check_eq_finiteOrbit_sound qs lam a f cs h
  exact cyclicSpan_finiteDimensional_of_aeval_eq_zero _ _ (polynomialOfList cs) hp hz

theorem check_eq_infiniteOrbit_sound (qs : List Place) (lam a f : FractionData)
    (h : check qs lam a f = .infiniteOrbit) :
    ¬ FiniteDimensional ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) :=
  RationalExecutable.check_eq_infiniteOrbit_sound qs lam a f
    ((check_eq_infiniteOrbit_iff qs lam a f).mp h)

/-- A valid complete input always returns a polynomial or an infinite-orbit answer. -/
theorem check_decisive_of_valid_cover (qs : List Place) (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid)
    (hc : RationalInputCover.covers qs (RationalInputSupport.denominator lam a f) = true) :
    (∃ cs, check qs lam a f = .finiteOrbit cs) ∨ check qs lam a f = .infiniteOrbit := by
  rcases RationalExecutable.check_decisive_of_valid_cover qs lam a f hl ha hf hc with hy | hn
  · exact Or.inl ((exists_coefficients_iff_finiteResult qs lam a f).mpr hy)
  · exact Or.inr ((check_eq_infiniteOrbit_iff qs lam a f).mpr hn)

theorem exists_coefficients_iff_finiteDimensional (qs : List Place) (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid)
    (hc : RationalInputCover.covers qs (RationalInputSupport.denominator lam a f) = true) :
    (∃ cs, check qs lam a f = .finiteOrbit cs) ↔
      FiniteDimensional ℚ (cyclicSpan
        (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) :=
  (exists_coefficients_iff_finiteResult qs lam a f).trans
    (RationalExecutable.check_eq_finiteOrbit_iff_finiteDimensional qs lam a f hl ha hf hc)

theorem exists_coefficients_iff_annihilator (qs : List Place) (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid)
    (hc : RationalInputCover.covers qs (RationalInputSupport.denominator lam a f) = true) :
    (∃ cs, check qs lam a f = .finiteOrbit cs) ↔
      ∃ p : ℚ[X], p ≠ 0 ∧ Polynomial.aeval
        (RationalDifferential.differentialOperator ℚ lam.value a.value) p f.value = 0 :=
  (exists_coefficients_iff_finiteResult qs lam a f).trans
    (RationalExecutable.check_eq_finiteOrbit_iff_annihilator qs lam a f hl ha hf hc)

theorem check_eq_infiniteOrbit_iff_powers_independent (qs : List Place)
    (lam a f : FractionData) (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid)
    (hc : RationalInputCover.covers qs (RationalInputSupport.denominator lam a f) = true) :
    check qs lam a f = .infiniteOrbit ↔
      LinearIndependent ℚ (fun n : ℕ =>
        (RationalDifferential.differentialOperator ℚ lam.value a.value ^ n) f.value) :=
  (check_eq_infiniteOrbit_iff qs lam a f).trans
    (RationalExecutable.check_eq_infiniteOrbit_iff_powers_independent qs lam a f hl ha hf hc)

/-- In the bound branch, the returned witness has degree at most that bound. -/
theorem check_bound_degree_le (qs : List Place) (lam a f : FractionData)
    (N : ℕ) (hN : RationalGlobalInput.check qs lam a f = .bound N)
    (cs : List ℚ) (h : check qs lam a f = .finiteOrbit cs) :
    (polynomialOfList cs).natDegree ≤ N := by
  simp only [check, hN] at h
  cases hp : prefixCoefficients lam a f (N + 1) with
  | none => simp [hp] at h
  | some ds =>
      simp only [hp, Result.finiteOrbit.injEq] at h
      subst cs
      exact Nat.lt_succ_iff.mp
        (prefixCoefficients_natDegree_lt lam a f (N + 1) (Nat.zero_lt_succ N) ds hp)

theorem exists_decisive_cover (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) :
    ∃ qs : List Place, (∃ cs, check qs lam a f = .finiteOrbit cs) ∨
      check qs lam a f = .infiniteOrbit := by
  obtain ⟨qs, hc⟩ := RationalGlobalInput.completeCover_exists lam a f hl ha hf
  exact ⟨qs, check_decisive_of_valid_cover qs lam a f hl ha hf hc⟩

end
end Closure.RationalAnnihilator
