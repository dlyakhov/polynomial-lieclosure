module

public import Closure.LaurentIndicial

@[expose] public section

/-!
# Principal coefficients of powers at a support bound

These elementary Laurent identities are used to change from the local
parameter `X-c` to an arbitrary irreducible polynomial with a simple root.
-/

namespace Closure.RationalFiniteIndicial

noncomputable section

open Closure.LaurentIndicial

variable {k : Type*} [Field k]

theorem supportedFrom_one : SupportedFrom (1 : LaurentSeries k) 0 := by
  simpa using supportedFrom_order (1 : LaurentSeries k)

theorem supportedFrom_pow (f : LaurentSeries k) (s : ℤ)
    (hf : SupportedFrom f s) (n : ℕ) :
    SupportedFrom (f ^ n) ((n : ℤ) * s) := by
  induction n with
  | zero => simpa using (supportedFrom_one (k := k))
  | succ n ih =>
      have hsum : ((n + 1 : ℕ) : ℤ) * s = (n : ℤ) * s + s := by push_cast; ring
      rw [pow_succ, hsum]
      exact supportedFrom_mul _ _ _ _ ih hf

theorem coeff_pow_at_bound (f : LaurentSeries k) (s : ℤ)
    (hf : SupportedFrom f s) (n : ℕ) :
    (f ^ n).coeff ((n : ℤ) * s) = f.coeff s ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hsum : ((n + 1 : ℕ) : ℤ) * s = (n : ℤ) * s + s := by push_cast; ring
      rw [pow_succ, hsum, coeff_mul_at_bounds _ _ _ _ (supportedFrom_pow f s hf n) hf,
        ih, pow_succ]

end
end Closure.RationalFiniteIndicial
