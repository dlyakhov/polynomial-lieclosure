module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic

@[expose] public section

/-!
# An exact integer-root test for a rational polynomial pencil

Given `A B : ℚ[X]`, this file decides whether `(s : ℚ) • A + B = 0`
for some integer `s`.  It is an arithmetic component for indicial equations:
the identification of a particular pencil with a local differential operator
is a separate mathematical obligation.
-/

open Polynomial

namespace Closure.RationalResidueRoot

/-- The integer pencil equation. -/
def IntegerRoot (A B : ℚ[X]) (s : ℤ) : Prop := (s : ℚ) • A + B = 0

/-- The only possible rational root, read from one nonzero coefficient of `A`. -/
def candidate (A B : ℚ[X]) (i : ℕ) : ℚ := -B.coeff i / A.coeff i

theorem rational_root_eq_candidate (A B : ℚ[X]) (i : ℕ)
    (hA : A.coeff i ≠ 0) (c : ℚ) (hc : c • A + B = 0) :
    c = candidate A B i := by
  have h := congrArg (fun p : ℚ[X] => p.coeff i) hc
  simp only [coeff_add, coeff_smul, coeff_zero, smul_eq_mul] at h
  apply (eq_div_iff hA).2
  linarith

theorem integer_root_eq_candidate (A B : ℚ[X]) (i : ℕ)
    (hA : A.coeff i ≠ 0) (s : ℤ) (hs : IntegerRoot A B s) :
    (s : ℚ) = candidate A B i :=
  rational_root_eq_candidate A B i hA s hs

/-- A complete test, using only exact rational arithmetic and polynomial equality. -/
theorem exists_integerRoot_iff (A B : ℚ[X]) (i : ℕ) (hA : A.coeff i ≠ 0) :
    (∃ s : ℤ, IntegerRoot A B s) ↔
      (candidate A B i).den = 1 ∧ candidate A B i • A + B = 0 := by
  constructor
  · rintro ⟨s, hs⟩
    have hc := integer_root_eq_candidate A B i hA s hs
    rw [← hc]
    exact ⟨Rat.den_intCast s, hs⟩
  · rintro ⟨hd, heq⟩
    refine ⟨(candidate A B i).num, ?_⟩
    unfold IntegerRoot
    rw [Rat.coe_int_num_of_den_eq_one hd]
    exact heq

theorem integerRoot_unique (A B : ℚ[X]) (i : ℕ) (hA : A.coeff i ≠ 0)
    (s t : ℤ) (hs : IntegerRoot A B s) (ht : IntegerRoot A B t) : s = t := by
  exact_mod_cast (integer_root_eq_candidate A B i hA s hs).trans
    (integer_root_eq_candidate A B i hA t ht).symm

theorem integerRoot_candidate_num (A B : ℚ[X]) (i : ℕ)
    (hd : (candidate A B i).den = 1) (heq : candidate A B i • A + B = 0) :
    IntegerRoot A B (candidate A B i).num := by
  unfold IntegerRoot
  rw [Rat.coe_int_num_of_den_eq_one hd]
  exact heq

/-- A finite coefficient test that uses no noncomputable polynomial operations. -/
def pencilTest (A B : ℚ[X]) (c : ℚ) : Bool :=
  (List.range (max A.natDegree B.natDegree + 1)).all
    (fun i => decide (c * A.coeff i + B.coeff i = 0))

theorem pencilTest_iff (A B : ℚ[X]) (c : ℚ) :
    pencilTest A B c = true ↔ c • A + B = 0 := by
  simp only [pencilTest, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h
    apply Polynomial.ext
    intro i
    simp only [coeff_add, coeff_smul, coeff_zero, smul_eq_mul]
    by_cases hi : i < max A.natDegree B.natDegree + 1
    · exact h i hi
    · have hAi : A.natDegree < i := by omega
      have hBi : B.natDegree < i := by omega
      simp [coeff_eq_zero_of_natDegree_lt hAi, coeff_eq_zero_of_natDegree_lt hBi]
  · intro h i hi
    have hc := congrArg (fun p : ℚ[X] => p.coeff i) h
    simpa only [coeff_add, coeff_smul, coeff_zero, smul_eq_mul] using hc

/-- An executable zero test for the supplied polynomial coefficient data. -/
def zeroTest (A : ℚ[X]) : Bool :=
  (List.range (A.natDegree + 1)).all (fun i => decide (A.coeff i = 0))

theorem zeroTest_iff (A : ℚ[X]) : zeroTest A = true ↔ A = 0 := by
  simp only [zeroTest, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h
    apply Polynomial.ext
    intro i
    rw [coeff_zero]
    by_cases hi : i < A.natDegree + 1
    · exact h i hi
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rintro rfl
    simp

/-- The test at a supplied coefficient.  Completeness requires that coefficient
of `A` to be nonzero. -/
def rootAt (A B : ℚ[X]) (i : ℕ) : Option ℤ :=
  if (candidate A B i).den = 1 ∧ pencilTest A B (candidate A B i) = true then
    some (candidate A B i).num
  else none

theorem rootAt_eq_some_sound (A B : ℚ[X]) (i : ℕ) (s : ℤ)
    (hs : rootAt A B i = some s) : IntegerRoot A B s := by
  unfold rootAt at hs
  split_ifs at hs with h
  have heq : (candidate A B i).num = s := Option.some.inj hs
  subst s
  exact integerRoot_candidate_num A B i h.1 ((pencilTest_iff A B _).mp h.2)

theorem rootAt_isSome_iff (A B : ℚ[X]) (i : ℕ) (hA : A.coeff i ≠ 0) :
    (rootAt A B i).isSome = true ↔ ∃ s : ℤ, IntegerRoot A B s := by
  rw [exists_integerRoot_iff A B i hA]
  unfold rootAt
  split_ifs with h
  · simp only [Option.isSome_some, true_iff]
    exact ⟨h.1, (pencilTest_iff A B _).mp h.2⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    simpa only [pencilTest_iff] using h

/-- A total executable decision procedure, including the zero pencil. -/
def findIntegerRoot (A B : ℚ[X]) : Option ℤ :=
  if zeroTest A then
    if zeroTest B then some 0 else none
  else rootAt A B A.natDegree

theorem findIntegerRoot_eq_some_sound (A B : ℚ[X]) (s : ℤ)
    (hs : findIntegerRoot A B = some s) : IntegerRoot A B s := by
  unfold findIntegerRoot at hs
  split_ifs at hs with hA hB
  · have hAz : A = 0 := (zeroTest_iff A).mp hA
    have hBz : B = 0 := (zeroTest_iff B).mp hB
    subst A B
    simp [IntegerRoot]
  · exact rootAt_eq_some_sound A B A.natDegree s hs

theorem findIntegerRoot_isSome_iff (A B : ℚ[X]) :
    (findIntegerRoot A B).isSome = true ↔ ∃ s : ℤ, IntegerRoot A B s := by
  unfold findIntegerRoot
  split_ifs with hA hB
  · have hAz : A = 0 := (zeroTest_iff A).mp hA
    have hBz : B = 0 := (zeroTest_iff B).mp hB
    subst A B
    simp [IntegerRoot]
  · have hAz : A = 0 := (zeroTest_iff A).mp hA
    have hBz : B ≠ 0 := fun h => hB ((zeroTest_iff B).mpr h)
    subst A
    simp [IntegerRoot, hBz]
  · have hAz : A ≠ 0 := fun h => hA ((zeroTest_iff A).mpr h)
    exact rootAt_isSome_iff A B A.natDegree (leadingCoeff_ne_zero.mpr hAz)

theorem findIntegerRoot_eq_none_iff (A B : ℚ[X]) :
    findIntegerRoot A B = none ↔ ¬ ∃ s : ℤ, IntegerRoot A B s := by
  rw [← findIntegerRoot_isSome_iff]
  cases findIntegerRoot A B <;> simp

end Closure.RationalResidueRoot
