module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Elementary coefficient calculations for the planar lowest-symbol bracket. -/

namespace Closure.Plane

open Polynomial

def VanishesBelow (p : Polynomial ℂ) (n : ℕ) : Prop :=
  ∀ i : ℕ, i < n → p.coeff i = 0

namespace VanishesBelow

theorem sub {p q : Polynomial ℂ} {n : ℕ}
    (hp : VanishesBelow p n) (hq : VanishesBelow q n) :
    VanishesBelow (p - q) n := by
  intro i hi
  simp only [coeff_sub, hp i hi, hq i hi, sub_self]

theorem add {p q : Polynomial ℂ} {n : ℕ}
    (hp : VanishesBelow p n) (hq : VanishesBelow q n) :
    VanishesBelow (p + q) n := by
  intro i hi
  simp only [coeff_add, hp i hi, hq i hi, add_zero]

theorem C_mul {p : Polynomial ℂ} {n : ℕ}
    (hp : VanishesBelow p n) (a : ℂ) :
    VanishesBelow (C a * p) n := by
  intro i hi
  simp only [coeff_C_mul, hp i hi, mul_zero]

theorem mul {p q : Polynomial ℂ} {n m : ℕ}
    (hp : VanishesBelow p n) (hq : VanishesBelow q m) :
    VanishesBelow (p * q) (n + m) := by
  intro i hi
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨a, b⟩ hab
  have hab' : a + b = i := Finset.mem_antidiagonal.mp hab
  by_cases ha : a < n
  · simp only [hp a ha, zero_mul]
  · have hb : b < m := by omega
    simp only [hq b hb, mul_zero]

theorem coeff_mul {p q : Polynomial ℂ} {n m : ℕ}
    (hp : VanishesBelow p n) (hq : VanishesBelow q m) :
    (p * q).coeff (n + m) = p.coeff n * q.coeff m := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (n, m) ?_ ?_
  · rintro ⟨a, b⟩ hab hne
    have hab' : a + b = n + m := Finset.mem_antidiagonal.mp hab
    by_cases ha : a < n
    · simp only [hp a ha, zero_mul]
    · have hb : b < m := by
        by_contra hn
        have ha' : a = n := by omega
        have hb' : b = m := by omega
        exact hne (Prod.ext ha' hb')
      simp only [hq b hb, mul_zero]
  · intro h
    exact (h (Finset.mem_antidiagonal.mpr rfl)).elim

end VanishesBelow

noncomputable def eulerDerivative (p : Polynomial ℂ) : Polynomial ℂ := X * p.derivative

theorem coeff_eulerDerivative (p : Polynomial ℂ) (n : ℕ) :
    (eulerDerivative p).coeff n = (n : ℂ) * p.coeff n := by
  cases n with
  | zero => simp [eulerDerivative]
  | succ n =>
    simp [eulerDerivative, coeff_X_mul, coeff_derivative, mul_comm]

theorem VanishesBelow.euler {p : Polynomial ℂ} {n : ℕ}
    (hp : VanishesBelow p n) : VanishesBelow (eulerDerivative p) n := by
  intro i hi
  rw [coeff_eulerDerivative, hp i hi, mul_zero]

end Closure.Plane
