module

public import Closure.RationalPrimeOrder
public import Closure.RationalFinitePoint
public import Closure.RationalScalarExtension

@[expose] public section

/-!
# The irreducible-factor order equals a genuine Laurent order

An arbitrary irreducible polynomial is treated by taking one of its roots
in a field extension.  The root multiplicity calculation is independent of
the choice of root.  No local expansion or multiplicity identity is assumed.
-/

namespace Closure.RationalPrimeOrder

noncomputable section

open Polynomial
open scoped LaurentSeries PowerSeries

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem order_polynomial_laurent (p : k[X]) (hp : p ≠ 0) :
    ((p : k⟦X⟧) : LaurentSeries k).order = (p.natTrailingDegree : ℤ) := by
  have hc : (((p : k⟦X⟧) : LaurentSeries k)).coeff (p.natTrailingDegree : ℤ) ≠ 0 := by
    rw [LaurentSeries.coeff_coe_powerSeries, Polynomial.coeff_coe]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp
  apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc)
  apply (HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero hc)).mpr
  intro n hn
  by_cases hn0 : n < 0
  · rw [PowerSeries.coeff_coe, ite_eq_left hn0]
  · have hn0' : 0 ≤ n := le_of_not_gt hn0
    have hnat : n = (n.toNat : ℤ) := (Int.toNat_of_nonneg hn0').symm
    rw [hnat, LaurentSeries.coeff_coe_powerSeries, Polynomial.coeff_coe]
    apply Polynomial.coeff_eq_zero_of_lt_natTrailingDegree
    omega

theorem order_expansionAt_polynomial (c : k) (p : k[X]) (hp : p ≠ 0) :
    (RationalFinitePoint.expansionAt c (algebraMap k[X] (RatFunc k) p)).order =
      (p.rootMultiplicity c : ℤ) := by
  rw [RationalFinitePoint.expansionAt_polynomial, order_polynomial_laurent _
    (Polynomial.comp_X_add_C_eq_zero_iff.not.mpr hp)]
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree]

theorem order_expansionAt_quotient (c : k) (p d : k[X]) (hp : p ≠ 0) (hd : d ≠ 0) :
    (RationalFinitePoint.expansionAt c
      (algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) d)).order =
      (p.rootMultiplicity c : ℤ) - (d.rootMultiplicity c : ℤ) := by
  rw [map_div₀, RationalInfinity.order_div k _ _
    (RationalFinitePoint.expansionAt_ne_zero c _ (RatFunc.algebraMap_ne_zero hp))
    (RationalFinitePoint.expansionAt_ne_zero c _ (RatFunc.algebraMap_ne_zero hd)),
    order_expansionAt_polynomial c p hp, order_expansionAt_polynomial c d hd]

theorem order_expansionAt_num_denom (c : k) (f : RatFunc k) (hf : f ≠ 0) :
    (RationalFinitePoint.expansionAt c f).order =
      (f.num.rootMultiplicity c : ℤ) - (f.denom.rootMultiplicity c : ℤ) := by
  conv_lhs => rw [← f.num_div_denom]
  exact order_expansionAt_quotient c f.num f.denom (RatFunc.num_ne_zero hf) f.denom_ne_zero

/-- The genuine Laurent expansion at any root of a separable irreducible
factor has exactly the rational order defined by that factor. -/
theorem order_expansionAt_embed_eq_primeOrder
    (q : k[X]) (hq : Irreducible q) (hsep : q.Separable)
    (c : K) (hc : Polynomial.aeval c q = 0) (f : RatFunc k) :
    (RationalFinitePoint.expansionAt c
      (RationalScalarExtension.embed (algebraMap k K) f)).order = primeOrder q f := by
  by_cases hf : f = 0
  · simp [hf]
  have hn : f.num.map (algebraMap k K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap k K).injective).mpr (RatFunc.num_ne_zero hf)
  have hd : f.denom.map (algebraMap k K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap k K).injective).mpr f.denom_ne_zero
  calc
    (RationalFinitePoint.expansionAt c
        (RationalScalarExtension.embed (algebraMap k K) f)).order =
        (RationalFinitePoint.expansionAt c
          (algebraMap K[X] (RatFunc K) (f.num.map (algebraMap k K)) /
           algebraMap K[X] (RatFunc K) (f.denom.map (algebraMap k K)))).order := by
      conv_lhs => rw [← f.num_div_denom, map_div₀,
        RationalScalarExtension.embed_polynomial, RationalScalarExtension.embed_polynomial]
    _ = ((f.num.map (algebraMap k K)).rootMultiplicity c : ℤ) -
          ((f.denom.map (algebraMap k K)).rootMultiplicity c : ℤ) :=
      order_expansionAt_quotient c _ _ hn hd
    _ = primeOrder q f := by
      rw [rootMultiplicity_map_eq_multiplicity q hq hsep c hc,
        rootMultiplicity_map_eq_multiplicity q hq hsep c hc]
      rfl

theorem order_expansionAt_embed_eq_primeOrder_charZero [CharZero k]
    (q : k[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (f : RatFunc k) :
    (RationalFinitePoint.expansionAt c
      (RationalScalarExtension.embed (algebraMap k K) f)).order = primeOrder q f :=
  order_expansionAt_embed_eq_primeOrder q hq hq.separable c hc f

/-- A proved Laurent lower bound gives an actual denominator bound over
the original coefficient field, including the zero function. -/
theorem denom_multiplicity_le_of_supportedFrom [CharZero k]
    (q : k[X]) (hq : Irreducible q) (c : K) (hc : Polynomial.aeval c q = 0)
    (f : RatFunc k) (B : ℕ)
    (hbound : LaurentIndicial.SupportedFrom
      (RationalFinitePoint.expansionAt c
        (RationalScalarExtension.embed (algebraMap k K) f)) (-(B : ℤ))) :
    multiplicity q f.denom ≤ B := by
  by_cases hf : f = 0
  · simp [hf]
  have hembed : RationalScalarExtension.embed (algebraMap k K) f ≠ 0 :=
    (map_ne_zero (RationalScalarExtension.embed (algebraMap k K))).mpr hf
  have hexp := RationalFinitePoint.expansionAt_ne_zero c _ hembed
  have horder := (LaurentIndicial.supportedFrom_iff_le_order _ hexp (-(B : ℤ))).mp hbound
  rw [order_expansionAt_embed_eq_primeOrder_charZero q hq c hc f] at horder
  exact denom_multiplicity_le_of_order_ge q hq f B horder

end
end Closure.RationalPrimeOrder
