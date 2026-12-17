module

public import Mathlib.Tactic
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

/-! Stage38C: the algebraic uniqueness calculation underlying restriction
at a transverse line. The coefficient derivation may be arbitrary. -/
namespace Closure.PlanarTransversalUniqueness
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The coefficient at n of a product is its zero-th left coefficient
 times the n-th right coefficient whenever the lower right coefficients vanish. -/
theorem coeff_mul_of_below (p q : Polynomial K) (n : ℕ)
    (h : ∀ i < n, q.coeff i = 0) :
    (p*q).coeff n = p.coeff 0 * q.coeff n := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (0,n) ?_ ?_
  · rintro ⟨a,b⟩ hab hn
    have hab' : a+b=n := Finset.mem_antidiagonal.mp hab
    have hb : b<n := by
      by_contra hh
      have ha : a=0 := by omega
      have he : b=n := by omega
      exact hn (Prod.ext ha he)
    rw [h b hb,mul_zero]
  · intro hn
    exact (hn (Finset.mem_antidiagonal.mpr (Nat.zero_add n))).elim

/-- If the right factor vanishes through n, so does the product's n-th coefficient. -/
theorem coeff_mul_zero_of_through (p q : Polynomial K) (n : ℕ)
    (h : ∀ i ≤ n, q.coeff i = 0) : (p*q).coeff n = 0 := by
  rw [coeff_mul_of_below p q n (fun i hi => h i hi.le),h n le_rfl,mul_zero]

/-- Formal uniqueness of a polynomial solution of a first-order equation
with invertible normal leading coefficient at zero. Here G is a coefficientwise
operator on F, and it suffices that it sends zero coefficients to zero. -/
theorem polynomial_zero_of_transverse_equation
    (P Q C F G : Polynomial K)
    (hP : P.coeff 0 ≠ 0) (hF : F.coeff 0 = 0)
    (hG : ∀ n, F.coeff n = 0 → G.coeff n = 0)
    (he : P * F.derivative = Q * G + C * F) : F = 0 := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact hF
    | succ n =>
      have hz : ∀ i ≤ n, F.coeff i = 0 := fun i hi => ih i (Nat.lt_succ_of_le hi)
      have hg : ∀ i ≤ n, G.coeff i = 0 := fun i hi => hG i (hz i hi)
      have hd : ∀ i < n, F.derivative.coeff i = 0 := by
        intro i hi
        rw [Polynomial.coeff_derivative,hz (i+1) (by omega),zero_mul]
      have hc := congrArg (fun f : Polynomial K => f.coeff n) he
      rw [Polynomial.coeff_add,coeff_mul_zero_of_through Q G n hg,
        coeff_mul_zero_of_through C F n hz,add_zero,
        coeff_mul_of_below P F.derivative n hd,Polynomial.coeff_derivative] at hc
      have hn : ((n+1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hP)).resolve_right
        (by simpa only [Nat.cast_add, Nat.cast_one] using hn)

end
end Closure.PlanarTransversalUniqueness
