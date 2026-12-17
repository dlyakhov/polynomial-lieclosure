module

public import Closure.RationalInfinityBound

@[expose] public section

/-!
# The actual indicial coefficients at infinity from rational leading terms

The coefficients of the Laurent indicial pencil are proved equal to finite
expressions in the normalized numerators and denominators.  No identification
of a leading Laurent coefficient is an assumption of the final formula.
-/

namespace Closure.RationalInfinityIndicial

noncomputable section
open Polynomial
open scoped LaurentSeries PowerSeries
open Closure.RationalInfinity

variable {k : Type*} [Field k]

/-- The leading coefficient of a rational function in the original coordinate. -/
def leadingRatio (f : RatFunc k) : k := f.num.leadingCoeff / f.denom.leadingCoeff

@[simp] theorem leadingRatio_zero : leadingRatio (0 : RatFunc k) = 0 := by
  simp [leadingRatio]

theorem leadingRatio_ne_zero (f : RatFunc k) (hf : f ≠ 0) : leadingRatio f ≠ 0 :=
  div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hf))
    (Polynomial.leadingCoeff_ne_zero.mpr f.denom_ne_zero)

/-- Division of Laurent series divides their leading coefficients. -/
theorem laurent_leadingCoeff_div (f g : LaurentSeries k) :
    (f / g).leadingCoeff = f.leadingCoeff / g.leadingCoeff := by
  by_cases hg : g = 0
  · simp [hg]
  · apply (eq_div_iff (HahnSeries.leadingCoeff_ne_zero.mpr hg)).mpr
    rw [← HahnSeries.leadingCoeff_mul, div_mul_cancel₀ _ hg]

theorem leadingCoeff_expansion_reverse (p : k[X]) :
    (RationalLaurent.expansion k (algebraMap k[X] (RatFunc k) p.reverse)).leadingCoeff =
      p.leadingCoeff := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [HahnSeries.leadingCoeff_eq, order_expansion_reverse k p hp,
      RationalLaurent.expansion_polynomial]
    change ((p.reverse : k⟦X⟧) : LaurentSeries k).coeff ((0 : ℕ) : ℤ) = _
    rw [LaurentSeries.coeff_coe_powerSeries, Polynomial.coeff_coe,
      Polynomial.coeff_zero_reverse]

theorem leadingCoeff_expansionAtInfinity_polynomial (p : k[X]) :
    (expansionAtInfinity k (algebraMap k[X] (RatFunc k) p)).leadingCoeff =
      p.leadingCoeff := by
  change (RationalLaurent.expansion k
    (inversion k (algebraMap k[X] (RatFunc k) p))).leadingCoeff = _
  rw [inversion_polynomial_reverse, map_div₀, map_pow, laurent_leadingCoeff_div,
    leadingCoeff_expansion_reverse, expansion_X, HahnSeries.single_pow,
    HahnSeries.leadingCoeff_of_single]
  simp

/-- The actual Laurent leading coefficient equals the rational leading ratio. -/
theorem leadingCoeff_expansionAtInfinity (f : RatFunc k) :
    (expansionAtInfinity k f).leadingCoeff = leadingRatio f := by
  calc
    (expansionAtInfinity k f).leadingCoeff =
        (expansionAtInfinity k (algebraMap k[X] (RatFunc k) f.num) /
          expansionAtInfinity k (algebraMap k[X] (RatFunc k) f.denom)).leadingCoeff := by
      rw [← map_div₀, RatFunc.num_div_denom]
    _ = leadingRatio f := by
      rw [laurent_leadingCoeff_div, leadingCoeff_expansionAtInfinity_polynomial,
        leadingCoeff_expansionAtInfinity_polynomial]
      rfl

/-- This identity also covers zero, whose totalized degree and leading ratio are zero. -/
theorem coeff_expansionAtInfinity (f : RatFunc k) :
    (expansionAtInfinity k f).coeff (-f.intDegree) = leadingRatio f := by
  rw [← order_expansionAtInfinity k f, ← HahnSeries.leadingCoeff_eq,
    leadingCoeff_expansionAtInfinity]

theorem leadingCoeff_expansion_infinityLambda (lam : RatFunc k) :
    (RationalLaurent.expansion k (infinityLambda k lam)).leadingCoeff = -leadingRatio lam := by
  rw [infinityLambda, map_mul, map_neg, map_pow, HahnSeries.leadingCoeff_mul,
    HahnSeries.leadingCoeff_neg, expansion_X, HahnSeries.single_pow,
    HahnSeries.leadingCoeff_of_single]
  simp only [one_pow, neg_one_mul]
  change -(expansionAtInfinity k lam).leadingCoeff = -leadingRatio lam
  rw [leadingCoeff_expansionAtInfinity]

theorem coeff_expansion_infinityLambda (lam : RatFunc k) :
    (RationalLaurent.expansion k (infinityLambda k lam)).coeff (2 - lam.intDegree) =
      -leadingRatio lam := by
  by_cases hl : lam = 0
  · simp [hl, infinityLambda]
  · rw [← order_expansion_infinityLambda k lam hl, ← HahnSeries.leadingCoeff_eq,
      leadingCoeff_expansion_infinityLambda]

/-- The finite expression for the derivative part of the indicial pencil. -/
def alpha (lam a : RatFunc k) : k := by
  classical
  exact if lam ≠ 0 ∧ lam.intDegree = depthAtInfinity lam a + 1 then
    -leadingRatio lam else 0

/-- The finite expression for the multiplication part of the indicial pencil. -/
def beta (lam a : RatFunc k) : k := by
  classical
  exact if a ≠ 0 ∧ a.intDegree = depthAtInfinity lam a then leadingRatio a else 0

theorem lambda_degree_le (lam a : RatFunc k) (hl : lam ≠ 0) :
    lam.intDegree - 1 ≤ depthAtInfinity lam a := by
  classical
  rw [depthAtInfinity_eq_degrees]
  simp only [hl, ite_false]
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem a_degree_le (lam a : RatFunc k) (ha : a ≠ 0) :
    a.intDegree ≤ depthAtInfinity lam a := by
  classical
  rw [depthAtInfinity_eq_degrees]
  simp only [ha, ite_false]
  exact (le_max_right _ _).trans (le_max_right _ _)

theorem alpha_eq_laurent_coefficient (lam a : RatFunc k) :
    alpha lam a = (RationalLaurent.expansion k (infinityLambda k lam)).coeff
      (1 - depthAtInfinity lam a) := by
  classical
  by_cases hl : lam = 0
  · simp [alpha, hl, infinityLambda]
  · by_cases hd : lam.intDegree = depthAtInfinity lam a + 1
    · simp only [alpha, hl, ne_eq, not_false_eq_true, hd, and_self, ite_true]
      have hidx : 1 - depthAtInfinity lam a = 2 - lam.intDegree := by omega
      rw [hidx, coeff_expansion_infinityLambda]
    · simp only [alpha, hl, ne_eq, not_false_eq_true, hd, and_false, ite_false]
      symm
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [order_expansion_infinityLambda k lam hl]
      have hle := lambda_degree_le lam a hl
      omega

theorem beta_eq_laurent_coefficient (lam a : RatFunc k) :
    beta lam a = (expansionAtInfinity k a).coeff (-depthAtInfinity lam a) := by
  classical
  by_cases ha : a = 0
  · simp [beta, ha]
  · by_cases hd : a.intDegree = depthAtInfinity lam a
    · simp only [beta, ha, ne_eq, not_false_eq_true, hd, and_self, ite_true]
      rw [← hd, coeff_expansionAtInfinity]
    · simp only [beta, ha, ne_eq, not_false_eq_true, hd, and_false, ite_false]
      symm
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [order_expansionAtInfinity]
      have hle := a_degree_le lam a ha
      omega

/-- The indicial expression of the genuine transformed operator is exactly
this explicit linear pencil. -/
theorem indicialAtInfinity_eq (lam a : RatFunc k) (s : ℤ) :
    indicialAtInfinity lam a s = alpha lam a * (s : k) + beta lam a := by
  rw [alpha_eq_laurent_coefficient, beta_eq_laurent_coefficient]
  rfl

/-- At a singular infinity, the actual principal coefficients cannot both vanish. -/
theorem principal_not_both_zero (lam a : RatFunc k)
    (hr : 0 < depthAtInfinity lam a) : alpha lam a ≠ 0 ∨ beta lam a ≠ 0 := by
  rw [alpha_eq_laurent_coefficient, beta_eq_laurent_coefficient]
  exact LaurentIndicial.indicial_coefficients_not_both_zero
    (RationalLaurent.expansion k (infinityLambda k lam)) (expansionAtInfinity k a) hr

theorem alpha_ne_zero_of_integer_root (lam a : RatFunc k)
    (hr : 0 < depthAtInfinity lam a) (s : ℤ)
    (hs : indicialAtInfinity lam a s = 0) : alpha lam a ≠ 0 := by
  rcases principal_not_both_zero lam a hr with hα | hβ
  · exact hα
  · intro hz
    rw [indicialAtInfinity_eq, hz, zero_mul, zero_add] at hs
    exact hβ hs

/-- With a nonzero derivative coefficient the rational candidate is unique. -/
theorem integer_root_iff_eq_ratio (lam a : RatFunc k) (hα : alpha lam a ≠ 0) (s : ℤ) :
    indicialAtInfinity lam a s = 0 ↔ (s : k) = -beta lam a / alpha lam a := by
  rw [indicialAtInfinity_eq, eq_div_iff hα]
  constructor
  · intro h
    rw [mul_comm]
    exact eq_neg_of_add_eq_zero_left h
  · intro h
    rw [mul_comm] at h
    rw [h, neg_add_cancel]

/-- A complete arithmetic root test for the actual indicial polynomial at
infinity over the rational coefficient field. -/
theorem exists_integer_root_iff (lam a : RatFunc ℚ)
    (hr : 0 < depthAtInfinity lam a) :
    (∃ s : ℤ, indicialAtInfinity lam a s = 0) ↔
      alpha lam a ≠ 0 ∧ (-beta lam a / alpha lam a).den = 1 := by
  constructor
  · rintro ⟨s, hs⟩
    have hα := alpha_ne_zero_of_integer_root lam a hr s hs
    refine ⟨hα, ?_⟩
    have hv := (integer_root_iff_eq_ratio lam a hα s).mp hs
    rw [← hv, Rat.den_intCast]
  · rintro ⟨hα, hd⟩
    refine ⟨(-beta lam a / alpha lam a).num, ?_⟩
    apply (integer_root_iff_eq_ratio lam a hα _).mpr
    exact Rat.coe_int_num_of_den_eq_one hd

/-- If the finite test succeeds, its returned numerator is an actual root. -/
theorem candidate_num_is_root (lam a : RatFunc ℚ) (hα : alpha lam a ≠ 0)
    (hd : (-beta lam a / alpha lam a).den = 1) :
    indicialAtInfinity lam a (-beta lam a / alpha lam a).num = 0 :=
  (integer_root_iff_eq_ratio lam a hα _).mpr (Rat.coe_int_num_of_den_eq_one hd)

end
end Closure.RationalInfinityIndicial
