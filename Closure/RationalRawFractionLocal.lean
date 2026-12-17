module

public import Closure.RationalRegularResidue
public import Closure.RationalFiniteIndicial
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-!
# Local orders and residues from unreduced rational input fractions

The numerator and denominator are arbitrary polynomials. No coprimality or
normalized representation is assumed. Orders are obtained from the actual
Laurent expansion, and regular residues are read directly from these supplied
polynomials. The factor-extraction formulas below isolate powers of a single
irreducible without requiring a global rational-function normalization.
-/

namespace Closure.RationalRawFractionLocal

noncomputable section
open Polynomial Closure.RationalPrimeOrder Closure.RationalFiniteIndicial

/-- The rational function represented by the supplied, possibly unreduced fraction. -/
def value (n d : ℚ[X]) : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ) n / algebraMap ℚ[X] (RatFunc ℚ) d

@[simp] theorem value_zero (d : ℚ[X]) : value 0 d = 0 := by
  simp [value]

theorem value_ne_zero (n d : ℚ[X]) (hn : n ≠ 0) (hd : d ≠ 0) : value n d ≠ 0 :=
  div_ne_zero (RatFunc.algebraMap_ne_zero hn) (RatFunc.algebraMap_ne_zero hd)

section Root
variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The order formula for an unreduced fraction, proved at any root of `q`. -/
theorem primeOrder_value_at_root (q : ℚ[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (n d : ℚ[X]) (hn : n ≠ 0) (hd : d ≠ 0) :
    primeOrder q (value n d) = (multiplicity q n : ℤ) - (multiplicity q d : ℤ) := by
  calc
    primeOrder q (value n d) = (expansion c (value n d)).order :=
      (order_expansionAt_embed_eq_primeOrder_charZero q hq c hc _).symm
    _ = ((n.map (algebraMap ℚ K)).rootMultiplicity c : ℤ) -
        ((d.map (algebraMap ℚ K)).rootMultiplicity c : ℤ) := by
      change (RationalFinitePoint.expansionAt c
        (RationalScalarExtension.embed (algebraMap ℚ K) (value n d))).order = _
      rw [value, map_div₀, RationalScalarExtension.embed_polynomial,
        RationalScalarExtension.embed_polynomial]
      exact order_expansionAt_quotient c _ _
        ((Polynomial.map_ne_zero_iff (algebraMap ℚ K).injective).mpr hn)
        ((Polynomial.map_ne_zero_iff (algebraMap ℚ K).injective).mpr hd)
    _ = (multiplicity q n : ℤ) - (multiplicity q d : ℤ) := by
      rw [rootMultiplicity_map_eq_multiplicity_charZero q hq c hc,
        rootMultiplicity_map_eq_multiplicity_charZero q hq c hc]

/-- Regularity of the supplied denominator implies regularity of the represented value. -/
theorem not_dvd_value_denom (q n d : ℚ[X]) (hqd : ¬ q ∣ d) :
    ¬ q ∣ (value n d).denom := by
  intro h
  exact hqd (h.trans (RatFunc.denom_div_dvd n d))

/-- A supplied denominator not divisible by `q` gives a nonnegative expansion,
even if numerator and denominator share other factors. -/
theorem supportedFrom_value (q : ℚ[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (n d : ℚ[X]) (hqd : ¬ q ∣ d) :
    LaurentIndicial.SupportedFrom (expansion c (value n d)) 0 :=
  RationalRegularResidue.supportedFrom_of_not_dvd_denom q hq c hc _
    (not_dvd_value_denom q n d hqd)

/-- The constant coefficient is evaluated from the unreduced input fraction;
no normalization of `RatFunc` is needed in this identity. -/
theorem coeff_zero_value (q : ℚ[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (n d : ℚ[X]) (hqd : ¬ q ∣ d) :
    (expansion c (value n d)).coeff 0 = Polynomial.aeval c n / Polynomial.aeval c d := by
  have hd : d ≠ 0 := by
    intro h
    exact hqd (h ▸ dvd_zero q)
  have hD := RationalRegularResidue.aeval_ne_zero_of_not_dvd q hq c hc d hqd
  have hid : value n d * algebraMap ℚ[X] (RatFunc ℚ) d =
      algebraMap ℚ[X] (RatFunc ℚ) n :=
    div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hd)
  have hmul := congrArg (fun f : RatFunc ℚ => (expansion c f).coeff 0) hid
  rw [map_mul] at hmul
  have hcoeff := LaurentIndicial.coeff_mul_at_bounds
    (expansion c (value n d)) (expansion c (algebraMap ℚ[X] (RatFunc ℚ) d)) 0 0
    (supportedFrom_value q hq c hc n d hqd)
    (RationalRegularResidue.supportedFrom_expansion_polynomial c d)
  simp only [zero_add, coeff_zero_expansion_polynomial] at hcoeff
  rw [hcoeff, coeff_zero_expansion_polynomial] at hmul
  exact (eq_div_iff hD).mpr hmul

end Root

/-- The order of an unreduced fraction is the difference of the two supplied
polynomial multiplicities. A root field is only used inside the proof. -/
theorem primeOrder_value (q : ℚ[X]) (hq : Irreducible q)
    (n d : ℚ[X]) (hn : n ≠ 0) (hd : d ≠ 0) :
    primeOrder q (value n d) = (multiplicity q n : ℤ) - (multiplicity q d : ℤ) := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ) q hq.degree_pos.ne'
  exact primeOrder_value_at_root q hq c hc n d hn hd

/-- The pole multiplicity of a normalized rational denominator is the negative
part of its order, including the zero rational function. -/
theorem denom_multiplicity_eq_neg_primeOrder_toNat (q : ℚ[X]) (hq : Irreducible q)
    (f : RatFunc ℚ) : multiplicity q f.denom = (-primeOrder q f).toNat := by
  by_cases hd : q ∣ f.denom
  · have hn := numerator_multiplicity_eq_zero_of_dvd_denom q hq f hd
    simp [primeOrder, hn]
  · have hd0 := multiplicity_eq_zero_of_not_dvd hd
    simp [primeOrder, hd0]

/-- Isolating powers of a single polynomial gives the scaled value directly.
No coprimality of the supplied fractions is required, and the numerator may
be zero. The exponent inequality is the only condition needed to use a
natural polynomial power rather than an inverse power. -/
theorem value_scale_of_factorizations (q : ℚ[X]) (hq : q ≠ 0)
    (n d u v : ℚ[X]) (m j k : ℕ)
    (hn : n = q ^ m * u) (hd : d = q ^ j * v) (hj : j ≤ k + m) :
    value (q ^ (k + m - j) * u) v =
      (algebraMap ℚ[X] (RatFunc ℚ) q) ^ k * value n d := by
  have hqmap : algebraMap ℚ[X] (RatFunc ℚ) q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have hpow : (algebraMap ℚ[X] (RatFunc ℚ) q) ^ k *
      ((algebraMap ℚ[X] (RatFunc ℚ) q) ^ m * algebraMap ℚ[X] (RatFunc ℚ) u) =
      (algebraMap ℚ[X] (RatFunc ℚ) q) ^ j *
        ((algebraMap ℚ[X] (RatFunc ℚ) q) ^ (k + m - j) *
          algebraMap ℚ[X] (RatFunc ℚ) u) := by
    rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]
    congr 2
    omega
  simp only [value, hn, hd, map_mul, map_pow]
  rw [← mul_div_assoc, hpow, mul_div_mul_left _ _ (pow_ne_zero j hqmap)]

/-- Multiplication by a polynomial can be performed on the raw numerator. -/
theorem value_mul_polynomial (n d p : ℚ[X]) :
    value (n * p) d = value n d * algebraMap ℚ[X] (RatFunc ℚ) p := by
  simp only [value, map_mul]
  ring

/-- The derivative coefficient obtained after stripping powers of `q` equals
the actual scaled rational coefficient used by Stage 16. -/
theorem value_scaledDerivative_of_factorizations (q : ℚ[X]) (hq : q ≠ 0)
    (n d u v : ℚ[X]) (m j r : ℕ)
    (hn : n = q ^ m * u) (hd : d = q ^ j * v) (hj : j ≤ r - 1 + m) :
    value (q ^ (r - 1 + m - j) * u * q.derivative) v =
      scaledDerivative q (value n d) r := by
  rw [value_mul_polynomial, value_scale_of_factorizations q hq n d u v m j (r-1) hn hd hj]
  rfl

/-- The multiplier coefficient obeys the same factor-extraction identity. -/
theorem value_scaledMultiplier_of_factorizations (q : ℚ[X]) (hq : q ≠ 0)
    (n d u v : ℚ[X]) (m j r : ℕ)
    (hn : n = q ^ m * u) (hd : d = q ^ j * v) (hj : j ≤ r + m) :
    value (q ^ (r + m - j) * u) v = scaledMultiplier q (value n d) r :=
  value_scale_of_factorizations q hq n d u v m j r hn hd hj

end
end Closure.RationalRawFractionLocal
