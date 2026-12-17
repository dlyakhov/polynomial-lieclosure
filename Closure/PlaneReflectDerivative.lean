module

public import Closure.PlanePolynomialJets
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Euler differentiation and the polynomial coordinate inversion -/

namespace Closure.Plane

open Polynomial

theorem reflect_euler (p : Polynomial ℂ) (N : ℕ) (hp : p.natDegree ≤ N) :
    reflect N (eulerDerivative p) =
      C (N : ℂ) * reflect N p - eulerDerivative (reflect N p) := by
  ext i
  simp only [coeff_reflect, coeff_eulerDerivative, coeff_sub, coeff_C_mul]
  by_cases hi : i ≤ N
  · rw [revAt_le hi]
    rw [Nat.cast_sub hi]
    ring
  · have hz : p.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [revAt_eq_self_of_lt (by omega), hz]
    ring

theorem X_mul_reflect_euler (p : Polynomial ℂ) (N : ℕ) (hp : p.natDegree ≤ N) :
    X * reflect N (eulerDerivative p) = reflect N p.derivative := by
  ext i
  cases i with
  | zero =>
    have hz : p.coeff (N + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [coeff_reflect, coeff_derivative, hz]
  | succ i =>
    simp only [coeff_X_mul, coeff_reflect, coeff_eulerDerivative, coeff_derivative]
    by_cases hi : i + 1 ≤ N
    · have hi' : i ≤ N := by omega
      rw [revAt_le hi', revAt_le hi]
      have hn : N - (i + 1) + 1 = N - i := by omega
      rw [hn]
      have hc : ((N - (i + 1) : ℕ) : ℂ) + 1 = ((N - i : ℕ) : ℂ) := by
        exact_mod_cast hn
      rw [← hc]
      ring
    · have hlarge : N < i + 1 := by omega
      rw [revAt_eq_self_of_lt hlarge]
      have hz : p.coeff (i + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hz, zero_mul]
      by_cases heq : i = N
      · subst i
        simp [revAt_le]
      · have hilarge : N < i := by omega
        rw [revAt_eq_self_of_lt hilarge]
        have hz' : p.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hz', mul_zero]

theorem reflect_derivative_transform (p : Polynomial ℂ) (N : ℕ)
    (hp : p.natDegree ≤ N) :
    X ^ 2 * (reflect N p).derivative =
      C (N : ℂ) * X * reflect N p - reflect N p.derivative := by
  have he := congrArg (fun q : Polynomial ℂ => X * q) (reflect_euler p N hp)
  rw [X_mul_reflect_euler p N hp] at he
  unfold eulerDerivative at he
  linear_combination he

end Closure.Plane
