module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

@[expose] public section

/-!
# Orders at an arbitrary irreducible polynomial

The order is defined from the normalized numerator and denominator.  The
denominator estimate uses their coprimality.  For a separable irreducible
polynomial, its multiplicity is also exactly the root multiplicity at any
of its roots in any field extension.
-/

namespace Closure.RationalPrimeOrder

noncomputable section

open Polynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The totalized order at `q`; only its values on nonzero functions are
used as a valuation. -/
def primeOrder (q : k[X]) (f : RatFunc k) : ℤ :=
  (multiplicity q f.num : ℤ) - (multiplicity q f.denom : ℤ)

@[simp] theorem primeOrder_zero (q : k[X]) : primeOrder q (0 : RatFunc k) = 0 := by
  simp [primeOrder, RatFunc.num_zero, RatFunc.denom_zero,
    multiplicity_one_right]

/-- If an irreducible divides the denominator, coprimality forces its
numerator multiplicity to vanish. -/
theorem numerator_multiplicity_eq_zero_of_dvd_denom
    (q : k[X]) (hq : Irreducible q) (f : RatFunc k) (hd : q ∣ f.denom) :
    multiplicity q f.num = 0 := by
  apply multiplicity_eq_zero_of_not_dvd
  intro hn
  exact hq.not_isUnit (f.isCoprime_num_denom.isUnit_of_dvd' hn hd)

/-- A lower order bound is an upper bound for the multiplicity in the
denominator.  This statement includes the zero rational function. -/
theorem denom_multiplicity_le_of_order_ge
    (q : k[X]) (hq : Irreducible q) (f : RatFunc k) (B : ℕ)
    (horder : -(B : ℤ) ≤ primeOrder q f) :
    multiplicity q f.denom ≤ B := by
  by_cases hd : q ∣ f.denom
  · have hn := numerator_multiplicity_eq_zero_of_dvd_denom q hq f hd
    unfold primeOrder at horder
    rw [hn] at horder
    omega
  · rw [multiplicity_eq_zero_of_not_dvd hd]
    exact Nat.zero_le B

/-- Conversely, a denominator multiplicity bound gives the corresponding
lower bound for the rational order. -/
theorem order_ge_of_denom_multiplicity_le
    (q : k[X]) (f : RatFunc k) (B : ℕ)
    (h : multiplicity q f.denom ≤ B) :
    -(B : ℤ) ≤ primeOrder q f := by
  unfold primeOrder
  omega

theorem order_ge_iff_denom_multiplicity_le
    (q : k[X]) (hq : Irreducible q) (f : RatFunc k) (B : ℕ) :
    -(B : ℤ) ≤ primeOrder q f ↔ multiplicity q f.denom ≤ B :=
  ⟨denom_multiplicity_le_of_order_ge q hq f B,
    order_ge_of_denom_multiplicity_le q f B⟩

theorem rootMultiplicity_pow (p : K[X]) (c : K) (hp : p ≠ 0) (n : ℕ) :
    (p ^ n).rootMultiplicity c = n * p.rootMultiplicity c := by
  induction n with
  | zero => rw [pow_zero, ← C_1, rootMultiplicity_C]; simp
  | succ n ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp), ih]
      simp [Nat.succ_mul]

/-- At a simple root of an irreducible polynomial, the multiplicity of any
polynomial over the base field is exactly the multiplicity of that irreducible
factor.  The field extension need not split the other factors. -/
theorem rootMultiplicity_map_eq_multiplicity
    (q : k[X]) (hq : Irreducible q) (hsep : q.Separable)
    (c : K) (hc : Polynomial.aeval c q = 0) (p : k[X]) :
    (p.map (algebraMap k K)).rootMultiplicity c = multiplicity q p := by
  by_cases hp : p = 0
  · simp [hp]
  have hmap : Function.Injective (algebraMap k K) := (algebraMap k K).injective
  have hqmap : q.map (algebraMap k K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hmap).mpr hq.ne_zero
  have hqroot : (q.map (algebraMap k K)).IsRoot c := by
    simpa only [IsRoot, eval_map, ← aeval_def] using hc
  have hqmult : (q.map (algebraMap k K)).rootMultiplicity c = 1 := by
    have hpos := (rootMultiplicity_pos hqmap).mpr hqroot
    have hle := rootMultiplicity_le_one_of_separable (hsep.map (f := algebraMap k K)) c
    omega
  have hfin : FiniteMultiplicity q p :=
    FiniteMultiplicity.of_not_isUnit hq.not_isUnit hp
  obtain ⟨u, hpu, hqu⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have hu : u ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hpu
    exact hp hpu
  have humap : u.map (algebraMap k K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hmap).mpr hu
  have huroot : ¬(u.map (algebraMap k K)).IsRoot c := by
    intro hz
    apply hqu
    apply (hq.dvd_iff_aeval_eq_zero hc).mp
    simpa only [IsRoot, eval_map, ← aeval_def] using hz
  conv_lhs => rw [hpu, Polynomial.map_mul, Polynomial.map_pow]
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hqmap) humap),
    rootMultiplicity_pow _ _ hqmap, hqmult, rootMultiplicity_eq_zero huroot]
  simp

theorem rootMultiplicity_map_eq_multiplicity_charZero [CharZero k]
    (q : k[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (p : k[X]) :
    (p.map (algebraMap k K)).rootMultiplicity c = multiplicity q p :=
  rootMultiplicity_map_eq_multiplicity q hq hq.separable c hc p

end
end Closure.RationalPrimeOrder
