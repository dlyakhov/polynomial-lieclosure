module

public import Closure.RationalFiniteIndicialLaurent
public import Closure.RationalRegularResidue
public import Closure.RationalPrimeOrderLocalOrbit
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section

/-!
# Actual finite-place indicial coefficients from regular rational functions

Let `q` be an irreducible polynomial, `c` one of its roots, and `r > 0` the
singularity depth. The regular fractions

`q^(r-1) * lambda * q'` and `q^r * a`

have residues equal to the actual Laurent indicial coefficients multiplied
by the same nonzero factor `q'(c)^r`. Thus changing the local parameter from
`X-c` to `q` preserves precisely the integer roots of the indicial equation.
-/

namespace Closure.RationalFiniteIndicial

noncomputable section

open Polynomial Closure.LaurentIndicial Closure.RationalPrimeLocalOrbit
open scoped LaurentSeries PowerSeries

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Genuine expansion after extension of the coefficient field and translation. -/
def expansion (c : K) : RatFunc k →+* LaurentSeries K :=
  (RationalFinitePoint.expansionAt c).toRingHom.comp
    (RationalScalarExtension.embed (algebraMap k K))

/-- The first regular fraction whose residue represents the derivative term. -/
def scaledDerivative (q : k[X]) (lam : RatFunc k) (r : ℕ) : RatFunc k :=
  (algebraMap k[X] (RatFunc k) q) ^ (r - 1) * lam *
    algebraMap k[X] (RatFunc k) q.derivative

/-- The second regular fraction whose residue represents multiplication. -/
def scaledMultiplier (q : k[X]) (a : RatFunc k) (r : ℕ) : RatFunc k :=
  (algebraMap k[X] (RatFunc k) q) ^ r * a

theorem coeff_zero_expansion_polynomial (c : K) (p : k[X]) :
    (expansion c (algebraMap k[X] (RatFunc k) p)).coeff 0 = Polynomial.aeval c p :=
  RationalRegularResidue.coeff_zero_expansion_polynomial c p

theorem coeff_one_expansion_polynomial (c : K) (p : k[X]) :
    (expansion c (algebraMap k[X] (RatFunc k) p)).coeff 1 =
      Polynomial.aeval c p.derivative := by
  change (RationalFinitePoint.expansionAt c
    (RationalScalarExtension.embed (algebraMap k K)
      (algebraMap k[X] (RatFunc k) p))).coeff 1 = _
  rw [RationalScalarExtension.embed_polynomial, RationalFinitePoint.expansionAt_polynomial]
  change (((p.map (algebraMap k K)).comp (Polynomial.X + Polynomial.C c) : K⟦X⟧) :
    LaurentSeries K).coeff ((1 : ℕ) : ℤ) = _
  rw [LaurentSeries.coeff_coe_powerSeries, Polynomial.coeff_coe]
  change (Polynomial.taylor c (p.map (algebraMap k K))).coeff 1 = _
  rw [Polynomial.taylor_coeff_one, Polynomial.derivative_map, Polynomial.eval_map]
  rfl

theorem polynomial_supportedFrom_one (q : k[X]) (c : K)
    (hc : Polynomial.aeval c q = 0) :
    SupportedFrom (expansion c (algebraMap k[X] (RatFunc k) q)) 1 := by
  intro n hn
  by_cases hn0 : n < 0
  · exact RationalRegularResidue.supportedFrom_expansion_polynomial c q n hn0
  · have hnz : n = 0 := by omega
    rw [hnz, coeff_zero_expansion_polynomial, hc]

variable [CharZero k]

theorem derivative_at_root_ne_zero (q : k[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) :
    Polynomial.aeval c q.derivative ≠ 0 :=
  hq.separable.aeval_derivative_ne_zero hc

theorem common_factor_ne_zero (q : k[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (r : ℕ) :
    Polynomial.aeval c q.derivative ^ r ≠ 0 :=
  pow_ne_zero r (derivative_at_root_ne_zero q hq c hc)

theorem lambda_supportedFrom_at_depth (q : k[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (lam a : RatFunc k) :
    SupportedFrom (expansion c lam) (1 - depth q lam a) := by
  have h := LaurentIndicial.lambda_supportedFrom_depth (expansion c lam) (expansion c a)
  change SupportedFrom (expansion c lam)
    (1 - RationalFinitePoint.depthAt c
      (RationalScalarExtension.embed (algebraMap k K) lam)
      (RationalScalarExtension.embed (algebraMap k K) a)) at h
  rwa [depthAt_embed_eq_depth q hq c hc] at h

theorem multiplier_supportedFrom_at_depth (q : k[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (lam a : RatFunc k) :
    SupportedFrom (expansion c a) (-depth q lam a) := by
  have h := LaurentIndicial.a_supportedFrom_depth (expansion c lam) (expansion c a)
  change SupportedFrom (expansion c a)
    (-RationalFinitePoint.depthAt c
      (RationalScalarExtension.embed (algebraMap k K) lam)
      (RationalScalarExtension.embed (algebraMap k K) a)) at h
  rwa [depthAt_embed_eq_depth q hq c hc] at h

theorem scaledDerivative_supportedFrom (q : k[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (lam a : RatFunc k)
    (r : ℕ) (hr : 0 < r) (hdepth : (r : ℤ) = depth q lam a) :
    SupportedFrom (expansion c (scaledDerivative q lam r)) 0 := by
  have hqpow := supportedFrom_pow (expansion c (algebraMap k[X] (RatFunc k) q)) 1
    (polynomial_supportedFrom_one q c hc) (r - 1)
  simp only [mul_one] at hqpow
  have hlam := lambda_supportedFrom_at_depth q hq c hc lam a
  rw [← hdepth] at hlam
  have hm := supportedFrom_mul _ _ _ _ hqpow hlam
  have hs : ((r - 1 : ℕ) : ℤ) + (1 - (r : ℤ)) = 0 := by omega
  rw [hs] at hm
  have hd : SupportedFrom (expansion c (algebraMap k[X] (RatFunc k) q.derivative)) 0 :=
    RationalRegularResidue.supportedFrom_expansion_polynomial c q.derivative
  have h := supportedFrom_mul _ _ 0 0 hm hd
  simpa only [scaledDerivative, map_mul, map_pow, zero_add] using h

theorem scaledMultiplier_supportedFrom (q : k[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (lam a : RatFunc k)
    (r : ℕ) (_hr : 0 < r) (hdepth : (r : ℤ) = depth q lam a) :
    SupportedFrom (expansion c (scaledMultiplier q a r)) 0 := by
  have hqpow := supportedFrom_pow (expansion c (algebraMap k[X] (RatFunc k) q)) 1
    (polynomial_supportedFrom_one q c hc) r
  simp only [mul_one] at hqpow
  have ha := multiplier_supportedFrom_at_depth q hq c hc lam a
  rw [← hdepth] at ha
  have h := supportedFrom_mul _ _ _ _ hqpow ha
  simpa only [scaledMultiplier, map_mul, map_pow, add_neg_cancel] using h

theorem coeff_zero_scaledDerivative (q : k[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (lam a : RatFunc k)
    (r : ℕ) (hr : 0 < r) (hdepth : (r : ℤ) = depth q lam a) :
    (expansion c (scaledDerivative q lam r)).coeff 0 =
      Polynomial.aeval c q.derivative ^ r *
        (expansion c lam).coeff (1 - depth q lam a) := by
  let Q := expansion c (algebraMap k[X] (RatFunc k) q)
  have hQ : SupportedFrom Q 1 := polynomial_supportedFrom_one q c hc
  have hQpow : SupportedFrom (Q ^ (r - 1)) ((r - 1 : ℕ) : ℤ) := by
    simpa only [mul_one] using supportedFrom_pow Q 1 hQ (r - 1)
  have hlam := lambda_supportedFrom_at_depth q hq c hc lam a
  rw [← hdepth] at hlam
  have hs : ((r - 1 : ℕ) : ℤ) + (1 - (r : ℤ)) = 0 := by omega
  have hp := supportedFrom_mul _ _ _ _ hQpow hlam
  rw [hs] at hp
  have hfirst := coeff_mul_at_bounds _ _ _ _ hQpow hlam
  rw [hs] at hfirst
  have hpow := coeff_pow_at_bound Q 1 hQ (r - 1)
  simp only [mul_one] at hpow
  rw [hpow] at hfirst
  have hd : SupportedFrom (expansion c (algebraMap k[X] (RatFunc k) q.derivative)) 0 :=
    RationalRegularResidue.supportedFrom_expansion_polynomial c q.derivative
  have hsecond := coeff_mul_at_bounds _ _ 0 0 hp hd
  simp only [zero_add] at hsecond
  change (Q ^ (r - 1) * expansion c lam *
    expansion c (algebraMap k[X] (RatFunc k) q.derivative)).coeff 0 = _ at hsecond
  rw [hfirst, coeff_zero_expansion_polynomial, show Q.coeff 1 =
    Polynomial.aeval c q.derivative from coeff_one_expansion_polynomial c q] at hsecond
  have hrpow : r - 1 + 1 = r := by omega
  calc
    (expansion c (scaledDerivative q lam r)).coeff 0 =
        (Polynomial.aeval c q.derivative ^ (r - 1) *
          (expansion c lam).coeff (1 - (r : ℤ))) * Polynomial.aeval c q.derivative := by
      simpa only [scaledDerivative, map_mul, map_pow, Q] using hsecond
    _ = Polynomial.aeval c q.derivative ^ r *
        (expansion c lam).coeff (1 - depth q lam a) := by
      have hpwr := congrArg (fun n : ℕ => Polynomial.aeval c q.derivative ^ n) hrpow
      rw [pow_succ] at hpwr
      rw [← hdepth, ← hpwr]
      ring

theorem coeff_zero_scaledMultiplier (q : k[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (lam a : RatFunc k)
    (r : ℕ) (_hr : 0 < r) (hdepth : (r : ℤ) = depth q lam a) :
    (expansion c (scaledMultiplier q a r)).coeff 0 =
      Polynomial.aeval c q.derivative ^ r *
        (expansion c a).coeff (-depth q lam a) := by
  let Q := expansion c (algebraMap k[X] (RatFunc k) q)
  have hQ : SupportedFrom Q 1 := polynomial_supportedFrom_one q c hc
  have hQpow : SupportedFrom (Q ^ r) (r : ℤ) := by
    simpa only [mul_one] using supportedFrom_pow Q 1 hQ r
  have ha := multiplier_supportedFrom_at_depth q hq c hc lam a
  rw [← hdepth] at ha
  have h := coeff_mul_at_bounds _ _ _ _ hQpow ha
  simp only [add_neg_cancel] at h
  have hp := coeff_pow_at_bound Q 1 hQ r
  simp only [mul_one] at hp
  rw [hp, show Q.coeff 1 = Polynomial.aeval c q.derivative from
    coeff_one_expansion_polynomial c q, hdepth] at h
  simpa only [scaledMultiplier, map_mul, map_pow, Q] using h

theorem scaled_pencil_eq_factor_mul_indicial (q : k[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (lam a : RatFunc k)
    (r : ℕ) (hr : 0 < r) (hdepth : (r : ℤ) = depth q lam a) (s : ℤ) :
    (expansion c (scaledDerivative q lam r)).coeff 0 * (s : K) +
      (expansion c (scaledMultiplier q a r)).coeff 0 =
      Polynomial.aeval c q.derivative ^ r * indicialAtRoot c lam a s := by
  rw [coeff_zero_scaledDerivative q hq c hc lam a r hr hdepth,
    coeff_zero_scaledMultiplier q hq c hc lam a r hr hdepth]
  have hind : indicialAtRoot c lam a s =
      (expansion c lam).coeff (1 - depth q lam a) * (s : K) +
      (expansion c a).coeff (-depth q lam a) := by
    unfold indicialAtRoot RationalFinitePoint.indicialAt RationalLocalOrbit.indicialAtZero
      LaurentIndicial.indicial
    change (expansion c lam).coeff (1 - RationalFinitePoint.depthAt c
      (RationalScalarExtension.embed (algebraMap k K) lam)
      (RationalScalarExtension.embed (algebraMap k K) a)) * (s : K) +
      (expansion c a).coeff (-RationalFinitePoint.depthAt c
      (RationalScalarExtension.embed (algebraMap k K) lam)
      (RationalScalarExtension.embed (algebraMap k K) a)) = _
    rw [depthAt_embed_eq_depth q hq c hc]
  rw [hind]
  ring

/-- The regular rational residues have exactly the integer roots of the
actual Laurent indicial expression; the common factor is proved nonzero. -/
theorem scaled_pencil_zero_iff_indicial (q : k[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (lam a : RatFunc k)
    (r : ℕ) (hr : 0 < r) (hdepth : (r : ℤ) = depth q lam a) (s : ℤ) :
    (expansion c (scaledDerivative q lam r)).coeff 0 * (s : K) +
      (expansion c (scaledMultiplier q a r)).coeff 0 = 0 ↔
      indicialAtRoot c lam a s = 0 := by
  rw [scaled_pencil_eq_factor_mul_indicial q hq c hc lam a r hr hdepth,
    mul_eq_zero, or_iff_right (common_factor_ne_zero q hq c hc r)]

end
end Closure.RationalFiniteIndicial
