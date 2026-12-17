module

public import Closure.RationalFiniteInput
public import Closure.RationalInputCover
public import Closure.RationalInputSupport
public import Closure.RationalListBound

@[expose] public section

/-!
# Executable assembly of a rational differential-orbit dimension bound

The list of certified irreducible places is supplied by the caller. Its
completeness is checked on the raw input denominators. Repeated and extra
places are allowed. A successful result is a conditional dimension bound,
not a decision that the orbit is finite-dimensional.
-/

namespace Closure.RationalGlobalInput

open Polynomial
open Closure.RationalInfinityInput (FractionData)
open Closure.RationalFiniteInput (Place)

/-- All supplied places pass their terminating local integer-root tests. -/
def finitePass (qs : List Place) (lam a f : FractionData) : Bool :=
  qs.all (fun q => (RationalFiniteInput.poleBound q lam a f).isSome)

/-- The computed local bounds; the default is used only before the pass check. -/
def finiteBounds (qs : List Place) (lam a f : FractionData) : List (Place × ℕ) :=
  qs.map (fun q => (q, (RationalFiniteInput.poleBound q lam a f).getD 0))

/-- Compute the window dimension without expanding its denominator product. -/
def assembledBound (qs : List Place) (lam a f : FractionData) (Binf : ℕ) : ℕ :=
  RationalListBound.degreeBound (finiteBounds qs lam a f) + Binf + 1

theorem assembledBound_eq_natDegree (qs : List Place) (lam a f : FractionData) (Binf : ℕ) :
    assembledBound qs lam a f Binf =
      (RationalListBound.denominator (finiteBounds qs lam a f)).natDegree + Binf + 1 := by
  rw [RationalListBound.denominator_natDegree]
  rfl

theorem assembledBound_pos (qs : List Place) (lam a f : FractionData) (Binf : ℕ) :
    0 < assembledBound qs lam a f Binf := Nat.zero_lt_succ _

/-- Local tests assembled before validity and coverage are checked. -/
def bound (qs : List Place) (lam a f : FractionData) : Option ℕ :=
  if finitePass qs lam a f then
    (RationalInfinityInput.poleBound lam a f).map (assembledBound qs lam a f)
  else none

inductive Result where
  | invalidInput
  | zeroOrbit
  | incompleteCover
  | obstruction
  | bound (N : ℕ)
  deriving Repr, DecidableEq

/-- A total executable checker. A missing factor is an incomplete cover,
not an assertion about infinite-dimensionality. -/
def check (qs : List Place) (lam a f : FractionData) : Result :=
  if lam.isValid = true ∧ a.isValid = true ∧ f.isValid = true then
    if f.isZero then .zeroOrbit else
      if RationalInputCover.covers qs (RationalInputSupport.denominator lam a f) then
        match bound qs lam a f with
        | none => .obstruction
        | some N => .bound N
      else .incompleteCover
  else .invalidInput

theorem finitePass_iff (qs : List Place) (lam a f : FractionData) :
    finitePass qs lam a f = true ↔
      ∀ q ∈ qs, (RationalFiniteInput.poleBound q lam a f).isSome = true := by
  simp only [finitePass, List.all_eq_true]

theorem mem_finiteBounds_iff (qs : List Place) (lam a f : FractionData)
    (e : Place × ℕ) : e ∈ finiteBounds qs lam a f ↔
      ∃ q ∈ qs, (q, (RationalFiniteInput.poleBound q lam a f).getD 0) = e := by
  simp only [finiteBounds, List.mem_map]

theorem finiteBounds_local_bound (qs : List Place) (lam a f : FractionData)
    (hpass : finitePass qs lam a f = true)
    (e : Place × ℕ) (he : e ∈ finiteBounds qs lam a f) :
    RationalFiniteInput.poleBound e.1 lam a f = some e.2 := by
  obtain ⟨q, hq, rfl⟩ := (mem_finiteBounds_iff qs lam a f e).mp he
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp ((finitePass_iff qs lam a f).mp hpass q hq)
  simp only [hB, Option.getD_some]

theorem bound_eq_some_iff (qs : List Place) (lam a f : FractionData) (N : ℕ) :
    bound qs lam a f = some N ↔
      finitePass qs lam a f = true ∧
        ∃ Binf, RationalInfinityInput.poleBound lam a f = some Binf ∧
          assembledBound qs lam a f Binf = N := by
  unfold bound
  split_ifs with h <;> simp [h, Option.map_eq_some_iff]

theorem bound_eq_none_iff (qs : List Place) (lam a f : FractionData) :
    bound qs lam a f = none ↔
      finitePass qs lam a f = false ∨ RationalInfinityInput.poleBound lam a f = none := by
  unfold bound
  cases finitePass qs lam a f <;> simp

theorem check_eq_bound_iff (qs : List Place) (lam a f : FractionData) (N : ℕ) :
    check qs lam a f = .bound N ↔
      lam.isValid = true ∧ a.isValid = true ∧ f.isValid = true ∧
        f.isZero = false ∧
          RationalInputCover.covers qs (RationalInputSupport.denominator lam a f) = true ∧
            bound qs lam a f = some N := by
  unfold check
  split_ifs with hv hz hc <;> cases hb : bound qs lam a f <;> simp_all

theorem check_eq_obstruction_iff (qs : List Place) (lam a f : FractionData) :
    check qs lam a f = .obstruction ↔
      lam.isValid = true ∧ a.isValid = true ∧ f.isValid = true ∧
        f.isZero = false ∧
          RationalInputCover.covers qs (RationalInputSupport.denominator lam a f) = true ∧
            bound qs lam a f = none := by
  unfold check
  split_ifs with hv hz hc <;> cases hb : bound qs lam a f <;> simp_all

theorem check_eq_zeroOrbit_iff (qs : List Place) (lam a f : FractionData) :
    check qs lam a f = .zeroOrbit ↔
      lam.isValid = true ∧ a.isValid = true ∧ f.isValid = true ∧ f.isZero = true := by
  unfold check
  split_ifs with hv hz hc <;> cases hb : bound qs lam a f <;> simp_all

theorem check_eq_incompleteCover_iff (qs : List Place) (lam a f : FractionData) :
    check qs lam a f = .incompleteCover ↔
      lam.isValid = true ∧ a.isValid = true ∧ f.isValid = true ∧
        f.isZero = false ∧
          RationalInputCover.covers qs (RationalInputSupport.denominator lam a f) = false := by
  unfold check
  split_ifs with hv hz hc <;> cases hb : bound qs lam a f <;> simp_all

theorem check_eq_invalidInput_iff (qs : List Place) (lam a f : FractionData) :
    check qs lam a f = .invalidInput ↔ ¬ (lam.Valid ∧ a.Valid ∧ f.Valid) := by
  rw [← FractionData.isValid_iff, ← FractionData.isValid_iff, ← FractionData.isValid_iff]
  unfold check
  split_ifs with hv hz hc <;> cases hb : bound qs lam a f <;> simp_all

end Closure.RationalGlobalInput
