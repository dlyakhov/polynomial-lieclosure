module

public import Closure.RationalPrimeOrderLaurent

@[expose] public section

/-!
# Exact residues of regular rational functions at an irreducible polynomial

The coefficient of degree zero in the genuine Laurent expansion equals the
quotient of the evaluations of the normalized numerator and denominator.
Regularity is proved equivalent to nondivisibility of the denominator by the
irreducible polynomial. The statements include the zero rational function.
-/

namespace Closure.RationalRegularResidue

noncomputable section
open Polynomial
open Closure.RationalPrimeOrder
open scoped LaurentSeries PowerSeries

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A polynomial denominator not divisible by `q` cannot vanish at a root of `q`. -/
theorem aeval_ne_zero_of_not_dvd (q : k[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (p : k[X]) (hp : ¬ q ∣ p) :
    Polynomial.aeval c p ≠ 0 :=
  fun h => hp ((hq.dvd_iff_aeval_eq_zero hc).mp h)

/-- Nonnegative rational order is exactly absence of `q` in the normalized
denominator; this includes zero. -/
theorem order_nonneg_iff_not_dvd_denom (q : k[X]) (hq : Irreducible q) (f : RatFunc k) :
    0 ≤ primeOrder q f ↔ ¬ q ∣ f.denom := by
  have hfin : FiniteMultiplicity q f.denom :=
    FiniteMultiplicity.of_not_isUnit hq.not_isUnit f.denom_ne_zero
  have h := order_ge_iff_denom_multiplicity_le q hq f 0
  simpa only [Nat.cast_zero, neg_zero, Nat.le_zero, multiplicity_eq_zero hfin] using h

/-- The genuine local expansion of a polynomial has no negative exponents. -/
theorem supportedFrom_expansion_polynomial (c : K) (p : k[X]) :
    LaurentIndicial.SupportedFrom
      (RationalFinitePoint.expansionAt c
        (RationalScalarExtension.embed (algebraMap k K)
          (algebraMap k[X] (RatFunc k) p))) 0 := by
  rw [RationalScalarExtension.embed_polynomial, RationalFinitePoint.expansionAt_polynomial]
  intro n hn
  rw [PowerSeries.coeff_coe, ite_eq_left hn]

/-- Evaluation at the chosen root is the coefficient of degree zero in the
actual shifted Laurent expansion of a polynomial. -/
theorem coeff_zero_expansion_polynomial (c : K) (p : k[X]) :
    (RationalFinitePoint.expansionAt c
      (RationalScalarExtension.embed (algebraMap k K)
        (algebraMap k[X] (RatFunc k) p))).coeff 0 = Polynomial.aeval c p := by
  rw [RationalScalarExtension.embed_polynomial, RationalFinitePoint.expansionAt_polynomial]
  change (((p.map (algebraMap k K)).comp (Polynomial.X + Polynomial.C c) : K⟦X⟧) :
    LaurentSeries K).coeff ((0 : ℕ) : ℤ) = _
  rw [LaurentSeries.coeff_coe_powerSeries, Polynomial.coeff_coe,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add,
    Polynomial.eval_map, Polynomial.aeval_def]

section CharZero
variable [CharZero k]

/-- A regular normalized denominator gives a nonnegative Laurent support bound. -/
theorem supportedFrom_of_not_dvd_denom (q : k[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (f : RatFunc k) (hd : ¬ q ∣ f.denom) :
    LaurentIndicial.SupportedFrom
      (RationalFinitePoint.expansionAt c
        (RationalScalarExtension.embed (algebraMap k K) f)) 0 := by
  by_cases hf : f = 0
  · subst f
    simpa using (LaurentIndicial.supportedFrom_zero (k := K) 0)
  have he : RationalScalarExtension.embed (algebraMap k K) f ≠ 0 :=
    (_root_.map_ne_zero (RationalScalarExtension.embed (algebraMap k K))).mpr hf
  apply (LaurentIndicial.supportedFrom_iff_le_order _
    (RationalFinitePoint.expansionAt_ne_zero c _ he) 0).mpr
  rw [order_expansionAt_embed_eq_primeOrder_charZero q hq c hc f]
  exact (order_nonneg_iff_not_dvd_denom q hq f).mpr hd

/-- A nonnegative genuine Laurent support bound forces denominator regularity. -/
theorem not_dvd_denom_of_supportedFrom (q : k[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (f : RatFunc k)
    (hs : LaurentIndicial.SupportedFrom
      (RationalFinitePoint.expansionAt c
        (RationalScalarExtension.embed (algebraMap k K) f)) 0) :
    ¬ q ∣ f.denom := by
  have hm := denom_multiplicity_le_of_supportedFrom q hq c hc f 0 (by simpa using hs)
  have hfin : FiniteMultiplicity q f.denom :=
    FiniteMultiplicity.of_not_isUnit hq.not_isUnit f.denom_ne_zero
  exact (multiplicity_eq_zero hfin).mp (Nat.eq_zero_of_le_zero hm)

theorem supportedFrom_iff_not_dvd_denom (q : k[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (f : RatFunc k) :
    LaurentIndicial.SupportedFrom
      (RationalFinitePoint.expansionAt c
        (RationalScalarExtension.embed (algebraMap k K) f)) 0 ↔ ¬ q ∣ f.denom :=
  ⟨not_dvd_denom_of_supportedFrom q hq c hc f,
    supportedFrom_of_not_dvd_denom q hq c hc f⟩

/-- The residue of a regular rational function is evaluated from its actual
normalized numerator and denominator. No residue formula is postulated. -/
theorem coeff_zero_expansion_of_not_dvd_denom (q : k[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (f : RatFunc k) (hd : ¬ q ∣ f.denom) :
    (RationalFinitePoint.expansionAt c
      (RationalScalarExtension.embed (algebraMap k K) f)).coeff 0 =
      Polynomial.aeval c f.num / Polynomial.aeval c f.denom := by
  have hD : Polynomial.aeval c f.denom ≠ 0 :=
    aeval_ne_zero_of_not_dvd q hq c hc f.denom hd
  have hid : f * algebraMap k[X] (RatFunc k) f.denom =
      algebraMap k[X] (RatFunc k) f.num :=
    (eq_div_iff (RatFunc.algebraMap_ne_zero f.denom_ne_zero)).mp f.num_div_denom.symm
  have hmul := congrArg (fun r : RatFunc k =>
    (RationalFinitePoint.expansionAt c
      (RationalScalarExtension.embed (algebraMap k K) r)).coeff 0) hid
  simp only [map_mul] at hmul
  have hcoeff := LaurentIndicial.coeff_mul_at_bounds
    (RationalFinitePoint.expansionAt c
      (RationalScalarExtension.embed (algebraMap k K) f))
    (RationalFinitePoint.expansionAt c
      (RationalScalarExtension.embed (algebraMap k K)
        (algebraMap k[X] (RatFunc k) f.denom))) 0 0
    (supportedFrom_of_not_dvd_denom q hq c hc f hd)
    (supportedFrom_expansion_polynomial c f.denom)
  simp only [zero_add, coeff_zero_expansion_polynomial] at hcoeff
  rw [hcoeff, coeff_zero_expansion_polynomial] at hmul
  exact (eq_div_iff hD).mpr hmul

/-- The same residue formula applies directly to a proved Laurent support bound. -/
theorem coeff_zero_expansion_of_supportedFrom (q : k[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (f : RatFunc k)
    (hs : LaurentIndicial.SupportedFrom
      (RationalFinitePoint.expansionAt c
        (RationalScalarExtension.embed (algebraMap k K) f)) 0) :
    (RationalFinitePoint.expansionAt c
      (RationalScalarExtension.embed (algebraMap k K) f)).coeff 0 =
      Polynomial.aeval c f.num / Polynomial.aeval c f.denom :=
  coeff_zero_expansion_of_not_dvd_denom q hq c hc f
    (not_dvd_denom_of_supportedFrom q hq c hc f hs)

end CharZero
end
end Closure.RationalRegularResidue
