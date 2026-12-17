module

public import Closure.PlaneC1CombinationCompleteness
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
The formal core of Stage37E. A finite adaptive tree of zero/nonzero tests
covers every parameter point, including all exceptional branches. Tests are
functions, so polynomial evaluation is a special case without a representation
assumption. The scalar lemmas explain positive integral ratio fibers and the
finite-image resonance obstruction.

This file does not formalize Groebner elimination, saturation, Chevalley's
theorem, or the Python point sampler. Concrete input-specific infinitude
certificates continue to use the Stage37C bridge.
-/
namespace Closure.Plane.C1.PointStratification

noncomputable section

universe u

/-- A constructible cell after evaluating its equality and inequality tests. -/
structure Cell (α : Type u) where
  equalities : List (α → ℂ)
  inequalities : List (α → ℂ)

/-- The point satisfies every accumulated zero and nonzero condition. -/
def Cell.Holds {α : Type u} (C : Cell α) (x : α) : Prop :=
  (∀ f ∈ C.equalities, f x = 0) ∧ (∀ f ∈ C.inequalities, f x ≠ 0)

def Cell.zeroChild {α : Type u} (C : Cell α) (p : α → ℂ) : Cell α :=
  ⟨p :: C.equalities, C.inequalities⟩

def Cell.nonzeroChild {α : Type u} (C : Cell α) (p : α → ℂ) : Cell α :=
  ⟨C.equalities, p :: C.inequalities⟩

theorem zero_child_holds {α : Type u} (C : Cell α) (p : α → ℂ) (x : α) :
    (C.zeroChild p).Holds x ↔ C.Holds x ∧ p x = 0 := by
  constructor
  · intro h
    refine ⟨⟨?_, h.2⟩, h.1 p (by simp [Cell.zeroChild])⟩
    intro f hf
    exact h.1 f (by simpa [Cell.zeroChild] using List.mem_cons_of_mem p hf)
  · rintro ⟨h, hp⟩
    refine ⟨?_, h.2⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hp
    · exact h.1 f hf

theorem nonzero_child_holds {α : Type u} (C : Cell α) (p : α → ℂ) (x : α) :
    (C.nonzeroChild p).Holds x ↔ C.Holds x ∧ p x ≠ 0 := by
  constructor
  · intro h
    refine ⟨⟨h.1, ?_⟩, h.2 p (by simp [Cell.nonzeroChild])⟩
    intro f hf
    exact h.2 f (by simpa [Cell.nonzeroChild] using List.mem_cons_of_mem p hf)
  · rintro ⟨h, hp⟩
    refine ⟨h.1, ?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hp
    · exact h.2 f hf

theorem children_cover {α : Type u} (C : Cell α) (p : α → ℂ) (x : α) :
    C.Holds x ↔ (C.zeroChild p).Holds x ∨ (C.nonzeroChild p).Holds x := by
  rw [zero_child_holds, nonzero_child_holds]
  by_cases hp : p x = 0 <;> simp [hp]

theorem children_disjoint {α : Type u} (C : Cell α) (p : α → ℂ) (x : α) :
    ¬ ((C.zeroChild p).Holds x ∧ (C.nonzeroChild p).Holds x) := by
  rintro ⟨hz, hn⟩
  exact ((nonzero_child_holds C p x).mp hn).2
    ((zero_child_holds C p x).mp hz).2

/-- Different branches may choose different later pivot tests. -/
inductive Plan (α : Type u) where
  | leaf : Plan α
  | split (test : α → ℂ) (onZero onNonzero : Plan α) : Plan α

/-- All leaves, carrying the equalities and inequalities along their paths. -/
def Plan.cells {α : Type u} : Plan α → Cell α → List (Cell α)
  | .leaf, C => [C]
  | .split p left right, C =>
      left.cells (C.zeroChild p) ++ right.cells (C.nonzeroChild p)

/-- Finite adaptive splitting preserves the exact set of parameter points. -/
theorem cells_cover {α : Type u} (tree : Plan α) (C : Cell α) (x : α) :
    (∃ D ∈ tree.cells C, D.Holds x) ↔ C.Holds x := by
  induction tree generalizing C with
  | leaf =>
      simp [Plan.cells]
  | split p left right ihl ihr =>
      constructor
      · rintro ⟨D, hD, hx⟩
        rcases List.mem_append.mp hD with hD | hD
        · have h := (ihl (C.zeroChild p)).mp ⟨D, hD, hx⟩
          exact ((zero_child_holds C p x).mp h).1
        · have h := (ihr (C.nonzeroChild p)).mp ⟨D, hD, hx⟩
          exact ((nonzero_child_holds C p x).mp h).1
      · intro h
        rcases (children_cover C p x).mp h with hz | hn
        · obtain ⟨D, hD, hx⟩ := (ihl (C.zeroChild p)).mpr hz
          exact ⟨D, List.mem_append.mpr (Or.inl hD), hx⟩
        · obtain ⟨D, hD, hx⟩ := (ihr (C.nonzeroChild p)).mpr hn
          exact ⟨D, List.mem_append.mpr (Or.inr hD), hx⟩

/-- The exceptional scalar values are exactly the nonpositive integers. -/
def Forbidden (q : ℂ) : Prop := ∃ j : ℕ, q = -(j : ℂ)

def Nonresonant (k l : ℂ) : Prop := ∀ j : ℕ, k + (j : ℂ) * l ≠ 0

theorem nonresonant_zero_iff (k : ℂ) : Nonresonant k 0 ↔ k ≠ 0 := by
  simp [Nonresonant]

theorem nonresonant_ratio_iff (k l : ℂ) (hl : l ≠ 0) :
    Nonresonant k l ↔ ¬ Forbidden (k / l) := by
  constructor
  · intro h
    rintro ⟨j, hj⟩
    have hk : k = -(j : ℂ) * l := (div_eq_iff hl).mp hj
    apply h j
    rw [hk]
    ring
  · intro h j hz
    apply h
    refine ⟨j, (div_eq_iff hl).mpr ?_⟩
    linear_combination hz

/-- Every positive integral ratio fiber avoids all natural resonances. -/
theorem nonresonant_of_positive_ratio (k l : ℂ) (hl : l ≠ 0)
    (n : ℕ) (hn : 0 < n) (hq : k / l = (n : ℂ)) : Nonresonant k l := by
  apply (nonresonant_ratio_iff k l hl).mpr
  rintro ⟨j, hj⟩
  have he : (n : ℂ) = -(j : ℂ) := hq.symm.trans hj
  have hz : ((n + j : ℕ) : ℂ) = 0 := by
    rw [Nat.cast_add, he]
    ring
  exact (Nat.cast_ne_zero.mpr (by omega : n + j ≠ 0)) hz

/-- Polynomial whose roots are a supplied finite list of resonances. -/
def resonancePolynomial : List ℕ → Polynomial ℂ
  | [] => 1
  | j :: js => (Polynomial.X + Polynomial.C (j : ℂ)) * resonancePolynomial js

theorem eval_resonancePolynomial_zero_iff (js : List ℕ) (q : ℂ) :
    (resonancePolynomial js).eval q = 0 ↔ ∃ j ∈ js, q = -(j : ℂ) := by
  induction js with
  | nil => simp [resonancePolynomial]
  | cons j js ih =>
      rw [resonancePolynomial, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, ih]
      constructor
      · rintro (h | ⟨k, hk, hq⟩)
        · exact ⟨j, by simp, eq_neg_of_add_eq_zero_left h⟩
        · exact ⟨k, List.mem_cons_of_mem j hk, hq⟩
      · rintro ⟨k, hk, hq⟩
        rcases List.mem_cons.mp hk with rfl | hk
        · left
          rw [hq]
          ring
        · exact Or.inr ⟨k, hk, hq⟩

/-- A finite image contained in these roots cannot yield a C1 ratio. -/
theorem not_nonresonant_of_resonance_polynomial (k l : ℂ) (hl : l ≠ 0)
    (js : List ℕ) (hroot : (resonancePolynomial js).eval (k / l) = 0) :
    ¬ Nonresonant k l := by
  intro h
  obtain ⟨j, _, hj⟩ := (eval_resonancePolynomial_zero_iff js (k / l)).mp hroot
  exact ((nonresonant_ratio_iff k l hl).mp h) ⟨j, hj⟩

/-- An annihilating polynomial excluding every resonance proves nonresonance.
The exclusion premise remains explicit; no elimination oracle is assumed. -/
theorem nonresonant_of_annihilator (k l : ℂ) (hl : l ≠ 0)
    (f : Polynomial ℂ) (hroot : f.eval (k / l) = 0)
    (hexcl : ∀ j : ℕ, f.eval (-(j : ℂ)) ≠ 0) : Nonresonant k l := by
  apply (nonresonant_ratio_iff k l hl).mpr
  rintro ⟨j, hj⟩
  exact hexcl j (by simpa only [hj] using hroot)

/-- Direct bridge from a selected positive ratio fiber to the symbol witness. -/
theorem symbol_witness_of_positive_ratio (A B : Closure.Plane.Symbol)
    (hb : ¬ Closure.Plane.Symbol.BracketZero A B)
    (hl : Closure.Plane.Symbol.lambda A ≠ 0)
    (n : ℕ) (hn : 0 < n)
    (hq : Closure.Plane.Symbol.kappa A B / Closure.Plane.Symbol.lambda A = (n : ℂ)) :
    Closure.Plane.Symbol.Witness A B := by
  exact ⟨hb, nonresonant_of_positive_ratio _ _ hl n hn hq⟩

end
end Closure.Plane.C1.PointStratification
