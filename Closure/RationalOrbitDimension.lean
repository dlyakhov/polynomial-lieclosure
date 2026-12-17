module

public import Closure.RationalMinimalAnnihilator

@[expose] public section

/-!
# A solver returning a minimal polynomial and the exact cyclic dimension

The executable addition reads the degree of the already returned polynomial.
It performs no second search for a relation or a rank. Its correctness follows
from the minimality and dimension theorems for that same coefficient list.
-/

namespace Closure.RationalMinimal

open Polynomial
open Closure.RationalInfinityInput (FractionData polynomialOfList)
open Closure.RationalFiniteInput (Place)

/-- A finite answer now contains both a minimal relation and an exact dimension. -/
inductive Result where
  | invalidInput
  | incompleteCover
  | finiteOrbit (coefficients : List ℚ) (dimension : ℕ)
  | infiniteOrbit
  deriving Repr, DecidableEq

/-- Read the degree of the represented polynomial, ignoring trailing zeros. -/
def Result.ofAnnihilator : RationalAnnihilator.Result → Result
  | .invalidInput => .invalidInput
  | .incompleteCover => .incompleteCover
  | .finiteOrbit cs => .finiteOrbit cs (polynomialOfList cs).natDegree
  | .infiniteOrbit => .infiniteOrbit

/-- Forget the dimension while retaining the actual coefficient list. -/
def Result.forget : Result → RationalAnnihilator.Result
  | .invalidInput => .invalidInput
  | .incompleteCover => .incompleteCover
  | .finiteOrbit cs _ => .finiteOrbit cs
  | .infiniteOrbit => .infiniteOrbit

/-- Execute the previous solver once and attach its now-proved exact dimension. -/
def check (qs : List Place) (lam a f : FractionData) : Result :=
  Result.ofAnnihilator (RationalAnnihilator.check qs lam a f)

theorem forget_check (qs : List Place) (lam a f : FractionData) :
    (check qs lam a f).forget = RationalAnnihilator.check qs lam a f := by
  unfold check
  cases RationalAnnihilator.check qs lam a f <;> rfl

/-- Exact correspondence with the previous executable result. -/
theorem check_eq_finiteOrbit_iff (qs : List Place) (lam a f : FractionData)
    (cs : List ℚ) (d : ℕ) :
    check qs lam a f = .finiteOrbit cs d ↔
      RationalAnnihilator.check qs lam a f = .finiteOrbit cs ∧
        d = (polynomialOfList cs).natDegree := by
  unfold check
  cases RationalAnnihilator.check qs lam a f <;>
    simp [Result.ofAnnihilator, eq_comm]
  intro hcs
  subst cs
  rfl

/-- Attaching the dimension neither loses nor creates a finite-orbit answer. -/
theorem exists_finiteOrbit_iff (qs : List Place) (lam a f : FractionData) :
    (∃ cs d, check qs lam a f = .finiteOrbit cs d) ↔
      ∃ cs, RationalAnnihilator.check qs lam a f = .finiteOrbit cs := by
  constructor
  · rintro ⟨cs, d, h⟩
    exact ⟨cs, ((check_eq_finiteOrbit_iff qs lam a f cs d).mp h).1⟩
  · rintro ⟨cs, h⟩
    exact ⟨cs, (polynomialOfList cs).natDegree,
      (check_eq_finiteOrbit_iff qs lam a f cs _).mpr ⟨h, rfl⟩⟩

theorem check_eq_infiniteOrbit_iff (qs : List Place) (lam a f : FractionData) :
    check qs lam a f = .infiniteOrbit ↔
      RationalAnnihilator.check qs lam a f = .infiniteOrbit := by
  unfold check
  cases RationalAnnihilator.check qs lam a f <;> simp [Result.ofAnnihilator]

theorem check_eq_invalidInput_iff (qs : List Place) (lam a f : FractionData) :
    check qs lam a f = .invalidInput ↔ ¬ (lam.Valid ∧ a.Valid ∧ f.Valid) := by
  rw [← RationalAnnihilator.check_eq_invalidInput_iff qs lam a f]
  unfold check
  cases RationalAnnihilator.check qs lam a f <;> simp [Result.ofAnnihilator]

theorem check_eq_incompleteCover_iff (qs : List Place) (lam a f : FractionData) :
    check qs lam a f = .incompleteCover ↔
      RationalAnnihilator.check qs lam a f = .incompleteCover := by
  unfold check
  cases RationalAnnihilator.check qs lam a f <;> simp [Result.ofAnnihilator]

noncomputable section

local instance dimensionResultRatFuncAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

open Closure.CyclicOperators

/-- A positive answer supplies a monic annihilator of the exact original orbit. -/
theorem finiteOrbit_monic_annihilator (qs : List Place) (lam a f : FractionData)
    (cs : List ℚ) (d : ℕ) (h : check qs lam a f = .finiteOrbit cs d) :
    (polynomialOfList cs).Monic ∧
      Polynomial.aeval (RationalDifferential.differentialOperator ℚ lam.value a.value)
        (polynomialOfList cs) f.value = 0 := by
  have hold := ((check_eq_finiteOrbit_iff qs lam a f cs d).mp h).1
  exact ⟨check_eq_finiteOrbit_monic qs lam a f cs hold,
    (RationalAnnihilator.check_eq_finiteOrbit_sound qs lam a f cs hold).2⟩

theorem finiteOrbit_minimal_degree (qs : List Place) (lam a f : FractionData)
    (cs : List ℚ) (d : ℕ) (h : check qs lam a f = .finiteOrbit cs d)
    (q : ℚ[X]) (hq : q ≠ 0)
    (hqv : Polynomial.aeval
      (RationalDifferential.differentialOperator ℚ lam.value a.value) q f.value = 0) :
    d ≤ q.natDegree := by
  obtain ⟨hold, hd⟩ := (check_eq_finiteOrbit_iff qs lam a f cs d).mp h
  rw [hd]
  exact check_eq_finiteOrbit_minimal_degree qs lam a f cs hold q hq hqv

/-- The reported number is a true finite dimension, not finrank's fallback
value for an infinite-dimensional space. -/
theorem finiteOrbit_dimension (qs : List Place) (lam a f : FractionData)
    (cs : List ℚ) (d : ℕ) (h : check qs lam a f = .finiteOrbit cs d) :
    FiniteDimensional ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) ∧
      Module.finrank ℚ (cyclicSpan
        (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) = d := by
  obtain ⟨hold, hd⟩ := (check_eq_finiteOrbit_iff qs lam a f cs d).mp h
  exact ⟨RationalAnnihilator.check_eq_finiteOrbit_finiteDimensional qs lam a f cs hold,
    (check_eq_finiteOrbit_finrank qs lam a f cs hold).trans hd.symm⟩

theorem finiteOrbit_annihilator_iff_dvd (qs : List Place) (lam a f : FractionData)
    (cs : List ℚ) (d : ℕ) (h : check qs lam a f = .finiteOrbit cs d) (q : ℚ[X]) :
    Polynomial.aeval (RationalDifferential.differentialOperator ℚ lam.value a.value)
      q f.value = 0 ↔ polynomialOfList cs ∣ q :=
  check_eq_finiteOrbit_annihilator_iff_dvd qs lam a f cs
    ((check_eq_finiteOrbit_iff qs lam a f cs d).mp h).1 q

theorem finiteOrbit_unique (qs : List Place) (lam a f : FractionData)
    (cs : List ℚ) (d : ℕ) (h : check qs lam a f = .finiteOrbit cs d)
    (q : ℚ[X]) (hq : q.Monic)
    (hqv : Polynomial.aeval
      (RationalDifferential.differentialOperator ℚ lam.value a.value) q f.value = 0)
    (hdeg : q.natDegree ≤ d) : q = polynomialOfList cs := by
  obtain ⟨hold, hd⟩ := (check_eq_finiteOrbit_iff qs lam a f cs d).mp h
  exact check_eq_finiteOrbit_unique qs lam a f cs hold q hq hqv (hdeg.trans hd.le)

/-- Valid inputs with a checked complete place cover always give a decisive answer. -/
theorem check_decisive_of_valid_cover (qs : List Place) (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid)
    (hc : RationalInputCover.covers qs (RationalInputSupport.denominator lam a f) = true) :
    (∃ cs d, check qs lam a f = .finiteOrbit cs d) ∨
      check qs lam a f = .infiniteOrbit := by
  rcases RationalAnnihilator.check_decisive_of_valid_cover qs lam a f hl ha hf hc with
    ⟨cs, hs⟩ | hi
  · exact Or.inl ⟨cs, (polynomialOfList cs).natDegree,
      (check_eq_finiteOrbit_iff qs lam a f cs _).mpr ⟨hs, rfl⟩⟩
  · exact Or.inr ((check_eq_infiniteOrbit_iff qs lam a f).mpr hi)

theorem infiniteOrbit_sound (qs : List Place) (lam a f : FractionData)
    (h : check qs lam a f = .infiniteOrbit) :
    ¬ FiniteDimensional ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) :=
  RationalAnnihilator.check_eq_infiniteOrbit_sound qs lam a f
    ((check_eq_infiniteOrbit_iff qs lam a f).mp h)

/-- The new API retains completeness for the mathematical finite-orbit problem. -/
theorem exists_finiteOrbit_iff_finiteDimensional (qs : List Place)
    (lam a f : FractionData) (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid)
    (hc : RationalInputCover.covers qs (RationalInputSupport.denominator lam a f) = true) :
    (∃ cs d, check qs lam a f = .finiteOrbit cs d) ↔
      FiniteDimensional ℚ (cyclicSpan
        (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) :=
  (exists_finiteOrbit_iff qs lam a f).trans
    (RationalAnnihilator.exists_coefficients_iff_finiteDimensional qs lam a f hl ha hf hc)

/-- The existence of an annihilator is equivalent to a decisive positive answer. -/
theorem exists_finiteOrbit_iff_annihilator (qs : List Place)
    (lam a f : FractionData) (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid)
    (hc : RationalInputCover.covers qs (RationalInputSupport.denominator lam a f) = true) :
    (∃ cs d, check qs lam a f = .finiteOrbit cs d) ↔
      ∃ p : ℚ[X], p ≠ 0 ∧ Polynomial.aeval
        (RationalDifferential.differentialOperator ℚ lam.value a.value) p f.value = 0 :=
  (exists_finiteOrbit_iff qs lam a f).trans
    (RationalAnnihilator.exists_coefficients_iff_annihilator qs lam a f hl ha hf hc)

/-- A complete valid input is negative exactly when all orbit powers are independent. -/
theorem check_eq_infiniteOrbit_iff_powers_independent (qs : List Place)
    (lam a f : FractionData) (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid)
    (hc : RationalInputCover.covers qs (RationalInputSupport.denominator lam a f) = true) :
    check qs lam a f = .infiniteOrbit ↔
      LinearIndependent ℚ (fun n : ℕ =>
        (RationalDifferential.differentialOperator ℚ lam.value a.value ^ n) f.value) :=
  (check_eq_infiniteOrbit_iff qs lam a f).trans
    (RationalAnnihilator.check_eq_infiniteOrbit_iff_powers_independent qs lam a f hl ha hf hc)

/-- A suitable finite certified cover exists for every valid triple of fractions.
This is an existence theorem, not an executable factor-discovery procedure. -/
theorem exists_decisive_cover (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) :
    ∃ qs : List Place, (∃ cs d, check qs lam a f = .finiteOrbit cs d) ∨
      check qs lam a f = .infiniteOrbit := by
  obtain ⟨qs, hc⟩ := RationalGlobalInput.completeCover_exists lam a f hl ha hf
  exact ⟨qs, check_decisive_of_valid_cover qs lam a f hl ha hf hc⟩

end
end Closure.RationalMinimal
