module

public import Closure.ExecutablePolynomialMultiplicity
public import Closure.RationalFinitePlace
public import Closure.RationalRawFractionLocal

@[expose] public section

/-!
# Executable local data from unreduced rational fractions

Only powers of the specified irreducible are removed. No global gcd,
factorization, or normalization of a rational function is performed.
The executable data are proved to represent the actual scaled coefficients.
-/

namespace Closure.RationalFiniteInput

open Polynomial
open Closure.RationalInfinityInput

/-- The totalized order of the represented fraction at the supplied place. -/
def localOrder (q : Place) (f : FractionData) : ℤ :=
  if f.isZero then 0 else
    ((ExecutablePolynomialMultiplicity.strip q.polynomial f.numerator).1 : ℤ) -
      ((ExecutablePolynomialMultiplicity.strip q.polynomial f.denominator).1 : ℤ)

/-- The true denominator pole multiplicity, computed without a global gcd. -/
def seedPole (q : Place) (f : FractionData) : ℕ := (-localOrder q f).toNat

/-- Executable singularity depth from the two coefficient orders. -/
def depth (q : Place) (lam a : FractionData) : ℤ :=
  max 0 (max (if lam.isZero then 0 else 1 - localOrder q lam)
    (if a.isZero then 0 else -localOrder q a))

/-- Raw fraction representing q^(r-1) lambda q' at a positive local depth. -/
def scaledDerivativeData (q : Place) (lam : FractionData) (r : ℕ) : FractionData :=
  let n := ExecutablePolynomialMultiplicity.strip q.polynomial lam.numerator
  let d := ExecutablePolynomialMultiplicity.strip q.polynomial lam.denominator
  ⟨ExecutablePolynomial.mul (ExecutablePolynomial.mul (ExecutablePolynomial.pow q.polynomial (r - 1 + n.1 - d.1)) n.2)
      (ExecutablePolynomial.derivative q.polynomial), d.2⟩

/-- Raw fraction representing q^r a at a positive local depth. -/
def scaledMultiplierData (q : Place) (a : FractionData) (r : ℕ) : FractionData :=
  let n := ExecutablePolynomialMultiplicity.strip q.polynomial a.numerator
  let d := ExecutablePolynomialMultiplicity.strip q.polynomial a.denominator
  ⟨ExecutablePolynomial.mul (ExecutablePolynomial.pow q.polynomial (r + n.1 - d.1)) n.2, d.2⟩

theorem localOrder_eq_counts (q : Place) (f : FractionData) (hn : f.numerator ≠ 0) :
    localOrder q f = ((ExecutablePolynomialMultiplicity.strip q.polynomial f.numerator).1 : ℤ) -
      ((ExecutablePolynomialMultiplicity.strip q.polynomial f.denominator).1 : ℤ) := by
  have hz : f.isZero = false := Bool.eq_false_iff.mpr
    (fun h => hn ((FractionData.isZero_iff_numerator f).mp h))
  simp [localOrder, hz]

theorem localOrder_eq_value (q : Place) (f : FractionData) (hf : f.Valid) :
    localOrder q f = RationalPrimeOrder.primeOrder q.polynomial f.value := by
  by_cases hn : f.numerator = 0
  · have hz := (FractionData.isZero_iff_numerator f).mpr hn
    have hv := (FractionData.value_eq_zero_iff f hf).mpr hn
    simp [localOrder, hz, hv]
  · rw [localOrder_eq_counts q f hn,
      ExecutablePolynomialMultiplicity.strip_multiplicity q.polynomial f.numerator q.monic q.natDegree_pos,
      ExecutablePolynomialMultiplicity.strip_multiplicity q.polynomial f.denominator q.monic q.natDegree_pos]
    exact (RationalRawFractionLocal.primeOrder_value q.polynomial q.irreducible
      f.numerator f.denominator hn hf).symm

theorem seedPole_eq_value (q : Place) (f : FractionData) (hf : f.Valid) :
    seedPole q f = multiplicity q.polynomial f.value.denom := by
  rw [seedPole, localOrder_eq_value q f hf]
  exact (RationalRawFractionLocal.denom_multiplicity_eq_neg_primeOrder_toNat q.polynomial q.irreducible f.value).symm

theorem depth_nonneg (q : Place) (lam a : FractionData) : 0 ≤ depth q lam a :=
  le_max_left _ _

theorem depth_eq_value (q : Place) (lam a : FractionData)
    (hl : lam.Valid) (ha : a.Valid) :
    depth q lam a = RationalPrimeLocalOrbit.depth q.polynomial lam.value a.value := by
  classical
  simp only [depth, RationalPrimeLocalOrbit.depth,
    FractionData.isZero_iff_value lam hl, FractionData.isZero_iff_value a ha,
    localOrder_eq_value q lam hl, localOrder_eq_value q a ha]

theorem scaledDerivativeData_denominator (q : Place) (lam : FractionData) (r : ℕ) :
    (scaledDerivativeData q lam r).denominator =
      (ExecutablePolynomialMultiplicity.strip q.polynomial lam.denominator).2 := rfl

theorem scaledMultiplierData_denominator (q : Place) (a : FractionData) (r : ℕ) :
    (scaledMultiplierData q a r).denominator =
      (ExecutablePolynomialMultiplicity.strip q.polynomial a.denominator).2 := rfl

theorem scaledDerivativeData_regular (q : Place) (lam : FractionData)
    (hl : lam.Valid) (r : ℕ) :
    ¬ q.polynomial ∣ (scaledDerivativeData q lam r).denominator :=
  ExecutablePolynomialMultiplicity.strip_remainder_not_dvd q.polynomial lam.denominator q.monic q.natDegree_pos hl

theorem scaledMultiplierData_regular (q : Place) (a : FractionData)
    (ha : a.Valid) (r : ℕ) :
    ¬ q.polynomial ∣ (scaledMultiplierData q a r).denominator :=
  ExecutablePolynomialMultiplicity.strip_remainder_not_dvd q.polynomial a.denominator q.monic q.natDegree_pos ha

theorem scaledDerivativeData_valid (q : Place) (lam : FractionData)
    (hl : lam.Valid) (r : ℕ) : (scaledDerivativeData q lam r).Valid :=
  ExecutablePolynomialMultiplicity.strip_remainder_ne_zero q.polynomial lam.denominator hl

theorem scaledMultiplierData_valid (q : Place) (a : FractionData)
    (ha : a.Valid) (r : ℕ) : (scaledMultiplierData q a r).Valid :=
  ExecutablePolynomialMultiplicity.strip_remainder_ne_zero q.polynomial a.denominator ha

theorem scaledDerivativeData_value (q : Place) (lam a : FractionData)
    (r : ℕ) (hr : 0 < r) (hdepth : (r : ℤ) = depth q lam a) :
    (scaledDerivativeData q lam r).value =
      RationalFiniteIndicial.scaledDerivative q.polynomial lam.value r := by
  by_cases hn : lam.numerator = 0
  · simp [scaledDerivativeData, hn, ExecutablePolynomialMultiplicity.strip_zero, FractionData.value,
      RationalFiniteIndicial.scaledDerivative]
  · have hz : lam.isZero = false := Bool.eq_false_iff.mpr
      (fun h => hn ((FractionData.isZero_iff_numerator lam).mp h))
    have hle : 1 - localOrder q lam ≤ depth q lam a := by
      unfold depth
      simp only [hz, Bool.false_eq_true, ite_false]
      exact (le_max_left _ _).trans (le_max_right _ _)
    rw [← hdepth, localOrder_eq_counts q lam hn] at hle
    have hj : (ExecutablePolynomialMultiplicity.strip q.polynomial lam.denominator).1 ≤
        r - 1 + (ExecutablePolynomialMultiplicity.strip q.polynomial lam.numerator).1 := by omega
    change RationalRawFractionLocal.value
      (ExecutablePolynomial.mul (ExecutablePolynomial.mul (ExecutablePolynomial.pow q.polynomial
        (r - 1 + (ExecutablePolynomialMultiplicity.strip q.polynomial lam.numerator).1 -
          (ExecutablePolynomialMultiplicity.strip q.polynomial lam.denominator).1))
        (ExecutablePolynomialMultiplicity.strip q.polynomial lam.numerator).2) (ExecutablePolynomial.derivative q.polynomial))
      (ExecutablePolynomialMultiplicity.strip q.polynomial lam.denominator).2 = _
    simp only [ExecutablePolynomial.mul_eq, ExecutablePolynomial.pow_eq, ExecutablePolynomial.derivative_eq]
    exact RationalRawFractionLocal.value_scaledDerivative_of_factorizations q.polynomial q.irreducible.ne_zero
      lam.numerator lam.denominator _ _ _ _ r
      (ExecutablePolynomialMultiplicity.strip_factorization q.polynomial lam.numerator)
      (ExecutablePolynomialMultiplicity.strip_factorization q.polynomial lam.denominator) hj

theorem scaledMultiplierData_value (q : Place) (lam a : FractionData)
    (r : ℕ) (hdepth : (r : ℤ) = depth q lam a) :
    (scaledMultiplierData q a r).value =
      RationalFiniteIndicial.scaledMultiplier q.polynomial a.value r := by
  by_cases hn : a.numerator = 0
  · simp [scaledMultiplierData, hn, ExecutablePolynomialMultiplicity.strip_zero, FractionData.value,
      RationalFiniteIndicial.scaledMultiplier]
  · have hz : a.isZero = false := Bool.eq_false_iff.mpr
      (fun h => hn ((FractionData.isZero_iff_numerator a).mp h))
    have hle : -localOrder q a ≤ depth q lam a := by
      unfold depth
      simp only [hz, Bool.false_eq_true, ite_false]
      exact (le_max_right _ _).trans (le_max_right _ _)
    rw [← hdepth, localOrder_eq_counts q a hn] at hle
    have hj : (ExecutablePolynomialMultiplicity.strip q.polynomial a.denominator).1 ≤
        r + (ExecutablePolynomialMultiplicity.strip q.polynomial a.numerator).1 := by omega
    change RationalRawFractionLocal.value
      (ExecutablePolynomial.mul (ExecutablePolynomial.pow q.polynomial
        (r + (ExecutablePolynomialMultiplicity.strip q.polynomial a.numerator).1 -
          (ExecutablePolynomialMultiplicity.strip q.polynomial a.denominator).1))
        (ExecutablePolynomialMultiplicity.strip q.polynomial a.numerator).2)
      (ExecutablePolynomialMultiplicity.strip q.polynomial a.denominator).2 = _
    simp only [ExecutablePolynomial.mul_eq, ExecutablePolynomial.pow_eq]
    exact RationalRawFractionLocal.value_scaledMultiplier_of_factorizations q.polynomial q.irreducible.ne_zero
      a.numerator a.denominator _ _ _ _ r
      (ExecutablePolynomialMultiplicity.strip_factorization q.polynomial a.numerator)
      (ExecutablePolynomialMultiplicity.strip_factorization q.polynomial a.denominator) hj

end Closure.RationalFiniteInput
