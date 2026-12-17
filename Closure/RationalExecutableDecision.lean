module

public import Closure.RationalExecutablePrefix
public import Closure.RationalGlobalInput

@[expose] public section

/-!
# A terminating executable decision from a verified finite-place cover

Stage 18 computes a finite horizon or a local obstruction. The exact finite
prefix test now resolves the horizon branch. Malformed fractions and an
incomplete supplied cover remain distinct from mathematical negative answers.
Factor discovery and extraction of an annihilating polynomial are separate.
-/

namespace Closure.RationalExecutable

open Polynomial
open Closure.RationalInfinityInput (FractionData)
open Closure.RationalFiniteInput (Place)

inductive Result where
  | invalidInput
  | incompleteCover
  | finiteOrbit
  | infiniteOrbit
  deriving Repr, DecidableEq

/-- A total exact decision for valid rational input with a complete supplied
place list. All completeness and validity checks are performed internally. -/
def check (qs : List Place) (lam a f : FractionData) : Result :=
  match RationalGlobalInput.check qs lam a f with
  | .invalidInput => .invalidInput
  | .zeroOrbit => .finiteOrbit
  | .incompleteCover => .incompleteCover
  | .obstruction => .infiniteOrbit
  | .bound N =>
      if prefixIndependent lam a f (N + 1) then .infiniteOrbit else .finiteOrbit

theorem check_eq_finiteOrbit_iff (qs : List Place) (lam a f : FractionData) :
    check qs lam a f = .finiteOrbit ↔
      RationalGlobalInput.check qs lam a f = .zeroOrbit ∨
        ∃ N, RationalGlobalInput.check qs lam a f = .bound N ∧
          prefixIndependent lam a f (N + 1) = false := by
  unfold check
  cases hg : RationalGlobalInput.check qs lam a f <;> simp

theorem check_eq_infiniteOrbit_iff (qs : List Place) (lam a f : FractionData) :
    check qs lam a f = .infiniteOrbit ↔
      RationalGlobalInput.check qs lam a f = .obstruction ∨
        ∃ N, RationalGlobalInput.check qs lam a f = .bound N ∧
          prefixIndependent lam a f (N + 1) = true := by
  unfold check
  cases hg : RationalGlobalInput.check qs lam a f <;> simp

theorem check_eq_invalidInput_iff (qs : List Place) (lam a f : FractionData) :
    check qs lam a f = .invalidInput ↔ ¬ (lam.Valid ∧ a.Valid ∧ f.Valid) := by
  rw [← RationalGlobalInput.check_eq_invalidInput_iff qs lam a f]
  unfold check
  cases hg : RationalGlobalInput.check qs lam a f <;> simp
  split_ifs <;> simp

theorem check_eq_incompleteCover_iff (qs : List Place) (lam a f : FractionData) :
    check qs lam a f = .incompleteCover ↔
      RationalGlobalInput.check qs lam a f = .incompleteCover := by
  unfold check
  cases hg : RationalGlobalInput.check qs lam a f <;> simp
  split_ifs <;> simp

noncomputable section
local instance decisionRatFuncRationalAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

open Closure.CyclicOperators

/-- A positive executable result proves finite-dimensionality of the actual
cyclic space, without extra assumptions on validity or cover completeness. -/
theorem check_eq_finiteOrbit_sound (qs : List Place) (lam a f : FractionData)
    (hcheck : check qs lam a f = .finiteOrbit) :
    FiniteDimensional ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) := by
  rcases (check_eq_finiteOrbit_iff qs lam a f).mp hcheck with hz | ⟨N, hN, hdep⟩
  · exact RationalGlobalInput.check_eq_zeroOrbit_finite qs lam a f hz
  · obtain ⟨hl, ha, hf, _, _, _⟩ :=
      (RationalGlobalInput.check_eq_bound_iff qs lam a f N).mp hN
    exact (RationalGlobalInput.finiteDimensional_iff_prefix_dependent_of_check
      qs lam a f N hN).mpr
      ((prefixIndependent_eq_false_iff lam a f
        ((FractionData.isValid_iff lam).mp hl) ((FractionData.isValid_iff a).mp ha)
        ((FractionData.isValid_iff f).mp hf) (N + 1)).mp hdep)

/-- A negative executable result proves infinite-dimensionality of the actual
cyclic space. It is never used for missing input-factor certificates. -/
theorem check_eq_infiniteOrbit_sound (qs : List Place) (lam a f : FractionData)
    (hcheck : check qs lam a f = .infiniteOrbit) :
    ¬ FiniteDimensional ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) := by
  rcases (check_eq_infiniteOrbit_iff qs lam a f).mp hcheck with ho | ⟨N, hN, hind⟩
  · exact RationalGlobalInput.check_eq_obstruction_infinite qs lam a f ho
  · obtain ⟨hl, ha, hf, _, _, _⟩ :=
      (RationalGlobalInput.check_eq_bound_iff qs lam a f N).mp hN
    have hli := (prefixIndependent_eq_true_iff lam a f
      ((FractionData.isValid_iff lam).mp hl) ((FractionData.isValid_iff a).mp ha)
      ((FractionData.isValid_iff f).mp hf) (N + 1)).mp hind
    intro hfin
    exact (RationalGlobalInput.finiteDimensional_iff_prefix_dependent_of_check
      qs lam a f N hN).mp hfin hli

theorem check_eq_incompleteCover_not_covered (qs : List Place) (lam a f : FractionData)
    (hcheck : check qs lam a f = .incompleteCover) :
    ¬ RationalInputCover.Covered qs (RationalInputSupport.denominator lam a f) :=
  RationalGlobalInput.check_eq_incompleteCover_not_covered qs lam a f
    ((check_eq_incompleteCover_iff qs lam a f).mp hcheck)

/-- Correct fractions and a complete verified list always lead to a final
yes/no result. The program has no search or timeout branch. -/
theorem check_decisive_of_valid_cover (qs : List Place) (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid)
    (hc : RationalInputCover.covers qs (RationalInputSupport.denominator lam a f) = true) :
    check qs lam a f = .finiteOrbit ∨ check qs lam a f = .infiniteOrbit := by
  cases hcheck : check qs lam a f with
  | invalidInput =>
      exact False.elim ((check_eq_invalidInput_iff qs lam a f).mp hcheck ⟨hl, ha, hf⟩)
  | incompleteCover =>
      exact False.elim (check_eq_incompleteCover_not_covered qs lam a f hcheck
        (RationalInputCover.covered_of_covers qs _ hc))
  | finiteOrbit => exact Or.inl rfl
  | infiniteOrbit => exact Or.inr rfl

/-- The verified executable finite-orbit criterion. The supplied place list
is finite, and its completeness is checked by the displayed Boolean. -/
theorem check_eq_finiteOrbit_iff_finiteDimensional (qs : List Place) (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid)
    (hc : RationalInputCover.covers qs (RationalInputSupport.denominator lam a f) = true) :
    check qs lam a f = .finiteOrbit ↔
      FiniteDimensional ℚ (cyclicSpan
        (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) := by
  constructor
  · exact check_eq_finiteOrbit_sound qs lam a f
  · intro hfin
    rcases check_decisive_of_valid_cover qs lam a f hl ha hf hc with hyes | hno
    · exact hyes
    · exact False.elim (check_eq_infiniteOrbit_sound qs lam a f hno hfin)

theorem check_eq_infiniteOrbit_iff_not_finiteDimensional (qs : List Place)
    (lam a f : FractionData) (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid)
    (hc : RationalInputCover.covers qs (RationalInputSupport.denominator lam a f) = true) :
    check qs lam a f = .infiniteOrbit ↔
      ¬ FiniteDimensional ℚ (cyclicSpan
        (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) := by
  constructor
  · exact check_eq_infiniteOrbit_sound qs lam a f
  · intro hnot
    rcases check_decisive_of_valid_cover qs lam a f hl ha hf hc with hyes | hno
    · exact False.elim (hnot (check_eq_finiteOrbit_sound qs lam a f hyes))
    · exact hno

theorem check_eq_finiteOrbit_iff_annihilator (qs : List Place) (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid)
    (hc : RationalInputCover.covers qs (RationalInputSupport.denominator lam a f) = true) :
    check qs lam a f = .finiteOrbit ↔
      ∃ p : ℚ[X], p ≠ 0 ∧ Polynomial.aeval
        (RationalDifferential.differentialOperator ℚ lam.value a.value) p f.value = 0 :=
  (check_eq_finiteOrbit_iff_finiteDimensional qs lam a f hl ha hf hc).trans
    (cyclicSpan_finiteDimensional_iff_exists_annihilating_polynomial _ _)

theorem check_eq_infiniteOrbit_iff_powers_independent (qs : List Place)
    (lam a f : FractionData) (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid)
    (hc : RationalInputCover.covers qs (RationalInputSupport.denominator lam a f) = true) :
    check qs lam a f = .infiniteOrbit ↔
      LinearIndependent ℚ (fun n : ℕ =>
        (RationalDifferential.differentialOperator ℚ lam.value a.value ^ n) f.value) :=
  (check_eq_infiniteOrbit_iff_not_finiteDimensional qs lam a f hl ha hf hc).trans
    (cyclicSpan_not_finiteDimensional_iff_linearIndependent _ _)

/-- Every valid rational input has some finite supplied certificate for which
the executable checker returns a final answer. Factor discovery is not computed here. -/
theorem exists_decisive_cover (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) :
    ∃ qs : List Place, check qs lam a f = .finiteOrbit ∨ check qs lam a f = .infiniteOrbit := by
  obtain ⟨qs, hc⟩ := RationalGlobalInput.completeCover_exists lam a f hl ha hf
  exact ⟨qs, check_decisive_of_valid_cover qs lam a f hl ha hf hc⟩

end
end Closure.RationalExecutable
