module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Leading coefficients of brackets of formal line fields

The coefficient bracket is the actual formal-vector-field bracket
`f * g' - g * f'`. Distinct positive orders give a nonzero leading term.
-/

namespace Closure.FormalLine

noncomputable section

open PowerSeries

variable {F : Type*} [Field F]

def bracket (f g : PowerSeries F) : PowerSeries F :=
  f * derivative g - g * derivative f

def BracketClosed (W : Submodule F (PowerSeries F)) : Prop :=
  ∀ f ∈ W, ∀ g ∈ W, bracket f g ∈ W

def VanishesBelow (f : PowerSeries F) (n : ℕ) : Prop :=
  ∀ i < n, coeff i f = 0

def HasOrder (f : PowerSeries F) (n : ℕ) : Prop :=
  coeff n f ≠ 0 ∧ VanishesBelow f n

theorem HasOrder.ne_zero {f : PowerSeries F} {n : ℕ} (h : HasOrder f n) : f ≠ 0 := by
  intro hf
  exact h.1 (by simp [hf])

theorem exists_hasOrder {f : PowerSeries F} (hf : f ≠ 0) :
    ∃ n, HasOrder f n :=
  ⟨f.order.toNat, coeff_order hf, fun i hi => coeff_of_lt_order_toNat i hi⟩

theorem HasOrder.unique {f : PowerSeries F} {m n : ℕ}
    (hm : HasOrder f m) (hn : HasOrder f n) : m = n := by
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact hm.1 (hn.2 m hlt)
  · exact hn.1 (hm.2 n hgt)

theorem VanishesBelow.mul {f g : PowerSeries F} {p q : ℕ}
    (hf : VanishesBelow f p) (hg : VanishesBelow g q) :
    VanishesBelow (f*g) (p+q) := by
  intro n hn
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ hij
  have hij' : i+j=n := Finset.mem_antidiagonal.mp hij
  by_cases hi : i < p
  · simp [hf i hi]
  · have hj : j < q := by omega
    simp [hg j hj]

theorem coeff_mul_leading {f g : PowerSeries F} {p q : ℕ}
    (hf : VanishesBelow f p) (hg : VanishesBelow g q) :
    coeff (p+q) (f*g) = coeff p f * coeff q g := by
  rw [coeff_mul]
  apply Finset.sum_eq_single (p,q)
  · rintro ⟨i,j⟩ hij hne
    have hij' : i+j=p+q := Finset.mem_antidiagonal.mp hij
    have hne' : ¬(i=p ∧ j=q) := by
      rintro ⟨hi,hj⟩
      exact hne (Prod.ext hi hj)
    by_cases hi : i < p
    · simp [hf i hi]
    · have hj : j < q := by omega
      simp [hg j hj]
  · intro h
    exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))

theorem VanishesBelow.derivative {f : PowerSeries F} {n : ℕ}
    (hf : VanishesBelow f n) : VanishesBelow (derivative f) (n-1) := by
  intro i hi
  rw [coeff_derivative, hf (i+1) (by omega), zero_mul]

theorem bracket_leading {f g : PowerSeries F} {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hf : VanishesBelow f p) (hg : VanishesBelow g q) :
    coeff (p+q-1) (bracket f g) =
      ((q : F)-(p : F)) * coeff p f * coeff q g := by
  have he₁ : p+q-1=p+(q-1) := by omega
  have he₂ : p+q-1=q+(p-1) := by omega
  have hpc : ((p-1 : ℕ) : F)+1=(p:F) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      congrArg (fun m : ℕ => (m : F)) (Nat.sub_add_cancel hp)
  have hqc : ((q-1 : ℕ) : F)+1=(q:F) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      congrArg (fun m : ℕ => (m : F)) (Nat.sub_add_cancel hq)
  have hl : coeff (p+q-1) (f*derivative g) =
      coeff p f * (coeff q g * (q : F)) := by
    rw [he₁, coeff_mul_leading hf hg.derivative, coeff_derivative,
      Nat.sub_add_cancel hq, hqc]
  have hr : coeff (p+q-1) (g*derivative f) =
      coeff q g * (coeff p f * (p : F)) := by
    rw [he₂, coeff_mul_leading hg hf.derivative, coeff_derivative,
      Nat.sub_add_cancel hp, hpc]
  rw [bracket, map_sub, hl, hr]
  ring

theorem bracket_vanishesBelow {f g : PowerSeries F} {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hf : VanishesBelow f p) (hg : VanishesBelow g q) :
    VanishesBelow (bracket f g) (p+q-1) := by
  intro n hn
  rw [bracket, map_sub]
  have hl := hf.mul hg.derivative
  have hr := hg.mul hf.derivative
  rw [hl n (by omega), hr n (by omega), sub_self]

theorem bracket_hasOrder [CharZero F] {f g : PowerSeries F} {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p < q) (hf : HasOrder f p) (hg : HasOrder g q) :
    HasOrder (bracket f g) (p+q-1) := by
  have hq : 1 ≤ q := by omega
  constructor
  · rw [bracket_leading hp hq hf.2 hg.2]
    have hdiff : (q : F)-(p : F) ≠ 0 := by
      apply sub_ne_zero.mpr
      exact_mod_cast (Nat.ne_of_gt hpq)
    exact mul_ne_zero (mul_ne_zero hdiff hf.1) hg.1
  · exact bracket_vanishesBelow hp hq hf.2 hg.2

end
end Closure.FormalLine
