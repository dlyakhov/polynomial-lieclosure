module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic

@[expose] public section

/-!
# An executable integer-root test for one rational affine expression

This is the arithmetic test used at infinity. Both the returned root and
the negative result have proved specifications. There is no integer search
and no noncomputable definition in this module.
-/

namespace Closure.RationalScalarIntegerRoot

def IntegerRoot (alpha beta : ℚ) (s : ℤ) : Prop :=
  alpha * (s : ℚ) + beta = 0

def candidate (alpha beta : ℚ) : ℚ := -beta / alpha

theorem integerRoot_iff_eq_candidate (alpha beta : ℚ) (ha : alpha ≠ 0) (s : ℤ) :
    IntegerRoot alpha beta s ↔ (s : ℚ) = candidate alpha beta := by
  unfold IntegerRoot candidate
  rw [eq_div_iff ha]
  constructor <;> intro h <;> linarith

theorem exists_integerRoot_iff (alpha beta : ℚ) (ha : alpha ≠ 0) :
    (∃ s : ℤ, IntegerRoot alpha beta s) ↔ (candidate alpha beta).den = 1 := by
  constructor
  · rintro ⟨s, hs⟩
    rw [← (integerRoot_iff_eq_candidate alpha beta ha s).mp hs]
    exact Rat.den_intCast s
  · intro hd
    exact ⟨(candidate alpha beta).num,
      (integerRoot_iff_eq_candidate alpha beta ha _).mpr
        (Rat.coe_int_num_of_den_eq_one hd)⟩

/-- Total rational arithmetic test, including the zero affine expression. -/
def find (alpha beta : ℚ) : Option ℤ :=
  if alpha = 0 then
    if beta = 0 then some 0 else none
  else if (candidate alpha beta).den = 1 then
    some (candidate alpha beta).num
  else none

theorem find_eq_some_sound (alpha beta : ℚ) (s : ℤ)
    (hs : find alpha beta = some s) : IntegerRoot alpha beta s := by
  unfold find at hs
  split_ifs at hs with ha hb hd
  · simp [IntegerRoot, ha, hb]
  · have heq : (candidate alpha beta).num = s := Option.some.inj hs
    subst s
    exact (integerRoot_iff_eq_candidate alpha beta ha _).mpr
      (Rat.coe_int_num_of_den_eq_one hd)

theorem find_isSome_iff (alpha beta : ℚ) :
    (find alpha beta).isSome = true ↔ ∃ s : ℤ, IntegerRoot alpha beta s := by
  unfold find
  split_ifs with ha hb hd
  · simp [IntegerRoot, ha, hb]
  · simp [IntegerRoot, ha, hb]
  · simp only [Option.isSome_some, true_iff]
    exact (exists_integerRoot_iff alpha beta ha).mpr hd
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact fun h => hd ((exists_integerRoot_iff alpha beta ha).mp h)

theorem find_eq_none_iff (alpha beta : ℚ) :
    find alpha beta = none ↔ ∀ s : ℤ, ¬ IntegerRoot alpha beta s := by
  rw [← not_exists, ← find_isSome_iff]
  cases find alpha beta <;> simp

theorem integerRoot_unique (alpha beta : ℚ) (ha : alpha ≠ 0) (s t : ℤ)
    (hs : IntegerRoot alpha beta s) (ht : IntegerRoot alpha beta t) : s = t := by
  exact_mod_cast ((integerRoot_iff_eq_candidate alpha beta ha s).mp hs).trans
    ((integerRoot_iff_eq_candidate alpha beta ha t).mp ht).symm

end Closure.RationalScalarIntegerRoot
