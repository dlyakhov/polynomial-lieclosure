module

public import Closure.ExecutableRational
public import Closure.RationalInputSupport

@[expose] public section

/-!
# Differential iterates with a fixed denominator base

Repeated quotient-rule application can double the degree of an unreduced
denominator at every step. Here the denominator is a fixed input polynomial
`B` raised to `2*n+1`. The numerators satisfy a polynomial recurrence and
the semantic proof identifies its output with the same rational operator
powers. No gcd computation or unverified cancellation is used.
-/

namespace Closure.ExecutableRational

open Polynomial
open Closure.RationalInfinityInput (FractionData)

/-- The product of the three supplied denominators. -/
def fixedBase (lam a f : FractionData) : ℚ[X] :=
  RationalInputSupport.denominator lam a f

def fixedLambdaNumerator (lam a f : FractionData) : ℚ[X] :=
  ExecutablePolynomial.mul
    (ExecutablePolynomial.mul lam.numerator a.denominator) f.denominator

def fixedMultiplierNumerator (lam a f : FractionData) : ℚ[X] :=
  ExecutablePolynomial.mul
    (ExecutablePolynomial.mul a.numerator lam.denominator) f.denominator

def fixedSeedNumerator (lam a f : FractionData) : ℚ[X] :=
  ExecutablePolynomial.mul
    (ExecutablePolynomial.mul f.numerator lam.denominator) a.denominator

/-- The recurrence sends P/B^(m+1) to this numerator over B^(m+3). -/
def fixedNumeratorStep (B L A P : ℚ[X]) (m : ℕ) : ℚ[X] :=
  ExecutablePolynomial.add
    (ExecutablePolynomial.mul L
      (ExecutablePolynomial.sub
        (ExecutablePolynomial.mul B (ExecutablePolynomial.derivative P))
        (ExecutablePolynomial.mul
          (ExecutablePolynomial.mul (ExecutablePolynomial.monomial 0 ((m + 1 : ℕ) : ℚ)) P)
          (ExecutablePolynomial.derivative B))))
    (ExecutablePolynomial.mul (ExecutablePolynomial.mul A P) B)

def fixedNumerator (lam a f : FractionData) : ℕ → ℚ[X]
  | 0 => fixedSeedNumerator lam a f
  | n + 1 => fixedNumeratorStep (fixedBase lam a f)
      (fixedLambdaNumerator lam a f) (fixedMultiplierNumerator lam a f)
      (fixedNumerator lam a f n) (2 * n)

/-- Every denominator uses a power of the same fixed polynomial.
A zero result is stored as 0/1 by `ofPolynomials`. -/
def iterateFixed (lam a f : FractionData) (n : ℕ) : FractionData :=
  ofPolynomials (fixedNumerator lam a f n)
    (ExecutablePolynomial.pow (fixedBase lam a f) (2 * n + 1))

@[simp] theorem fixedBase_eq (lam a f : FractionData) :
    fixedBase lam a f = lam.denominator * a.denominator * f.denominator :=
  RationalInputSupport.denominator_eq lam a f

@[simp] theorem fixedLambdaNumerator_eq (lam a f : FractionData) :
    fixedLambdaNumerator lam a f = lam.numerator * a.denominator * f.denominator := by
  simp only [fixedLambdaNumerator, ExecutablePolynomial.mul_eq]

@[simp] theorem fixedMultiplierNumerator_eq (lam a f : FractionData) :
    fixedMultiplierNumerator lam a f = a.numerator * lam.denominator * f.denominator := by
  simp only [fixedMultiplierNumerator, ExecutablePolynomial.mul_eq]

@[simp] theorem fixedSeedNumerator_eq (lam a f : FractionData) :
    fixedSeedNumerator lam a f = f.numerator * lam.denominator * a.denominator := by
  simp only [fixedSeedNumerator, ExecutablePolynomial.mul_eq]

@[simp] theorem fixedNumeratorStep_eq (B L A P : ℚ[X]) (m : ℕ) :
    fixedNumeratorStep B L A P m =
      L * (B * P.derivative - C ((m + 1 : ℕ) : ℚ) * P * B.derivative) + A * P * B := by
  simp only [fixedNumeratorStep, ExecutablePolynomial.add_eq,
    ExecutablePolynomial.mul_eq, ExecutablePolynomial.sub_eq,
    ExecutablePolynomial.monomial_eq, ExecutablePolynomial.derivative_eq,
    Polynomial.monomial_zero_left]

theorem fixedBase_ne_zero (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) : fixedBase lam a f ≠ 0 :=
  RationalInputSupport.denominator_ne_zero lam a f hl ha hf

theorem iterateFixed_valid (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) (n : ℕ) :
    (iterateFixed lam a f n).Valid := by
  apply ofPolynomials_valid
  rw [ExecutablePolynomial.pow_eq]
  exact pow_ne_zero _ (fixedBase_ne_zero lam a f hl ha hf)

/-- The denominator degree is at most a linear function of the iteration
index; the zero-normalization branch can make it smaller. -/
theorem iterateFixed_denominator_natDegree_le (lam a f : FractionData) (n : ℕ) :
    (iterateFixed lam a f n).denominator.natDegree ≤
      (2 * n + 1) * (fixedBase lam a f).natDegree := by
  unfold iterateFixed ofPolynomials
  split_ifs
  · simp [zero]
  · simp only [ExecutablePolynomial.pow_eq, Polynomial.natDegree_pow]
    exact le_rfl

noncomputable section
local instance fixedRatFuncRationalAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

theorem fixedLambda_value (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) :
    algebraMap ℚ[X] (RatFunc ℚ) (fixedLambdaNumerator lam a f) /
      algebraMap ℚ[X] (RatFunc ℚ) (fixedBase lam a f) = lam.value := by
  have hl0 := RatFunc.algebraMap_ne_zero hl
  have ha0 := RatFunc.algebraMap_ne_zero ha
  have hf0 := RatFunc.algebraMap_ne_zero hf
  simp only [fixedLambdaNumerator_eq, fixedBase_eq, FractionData.value, map_mul]
  field_simp

theorem fixedMultiplier_value (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) :
    algebraMap ℚ[X] (RatFunc ℚ) (fixedMultiplierNumerator lam a f) /
      algebraMap ℚ[X] (RatFunc ℚ) (fixedBase lam a f) = a.value := by
  have hl0 := RatFunc.algebraMap_ne_zero hl
  have ha0 := RatFunc.algebraMap_ne_zero ha
  have hf0 := RatFunc.algebraMap_ne_zero hf
  simp only [fixedMultiplierNumerator_eq, fixedBase_eq, FractionData.value, map_mul]
  field_simp

theorem fixedSeed_value (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) :
    algebraMap ℚ[X] (RatFunc ℚ) (fixedSeedNumerator lam a f) /
      algebraMap ℚ[X] (RatFunc ℚ) (fixedBase lam a f) = f.value := by
  have hl0 := RatFunc.algebraMap_ne_zero hl
  have ha0 := RatFunc.algebraMap_ne_zero ha
  have hf0 := RatFunc.algebraMap_ne_zero hf
  simp only [fixedSeedNumerator_eq, fixedBase_eq, FractionData.value, map_mul]
  field_simp

/-- The recurrence follows from the quotient rule, with all denominator
cancellation justified by the displayed nonzero base assumption. -/
theorem fixedNumeratorStep_value (B L A P : ℚ[X]) (hB : B ≠ 0) (m : ℕ) :
    RationalDifferential.differentialOperator ℚ
      (algebraMap ℚ[X] (RatFunc ℚ) L / algebraMap ℚ[X] (RatFunc ℚ) B)
      (algebraMap ℚ[X] (RatFunc ℚ) A / algebraMap ℚ[X] (RatFunc ℚ) B)
      (algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) (B ^ (m + 1))) =
    algebraMap ℚ[X] (RatFunc ℚ) (fixedNumeratorStep B L A P m) /
      algebraMap ℚ[X] (RatFunc ℚ) (B ^ (m + 3)) := by
  have hb := RatFunc.algebraMap_ne_zero hB
  rw [RationalDifferential.differentialOperator_apply,
    RationalDifferential.derivative_polynomial_div, Polynomial.derivative_pow_succ,
    fixedNumeratorStep_eq]
  simp only [map_add, map_mul, map_sub, map_pow, map_natCast,
    Nat.cast_add, Nat.cast_one, map_one]
  simp only [pow_add, pow_one]
  field_simp

theorem fixedNumerator_value (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) (n : ℕ) :
    algebraMap ℚ[X] (RatFunc ℚ) (fixedNumerator lam a f n) /
      algebraMap ℚ[X] (RatFunc ℚ) ((fixedBase lam a f) ^ (2 * n + 1)) =
      (RationalDifferential.differentialOperator ℚ lam.value a.value ^ n) f.value := by
  induction n with
  | zero =>
      simpa only [fixedNumerator, Nat.mul_zero, Nat.zero_add, pow_one, pow_zero,
        Module.End.one_apply] using fixedSeed_value lam a f hl ha hf
  | succ n ih =>
      have hs := fixedNumeratorStep_value (fixedBase lam a f)
        (fixedLambdaNumerator lam a f) (fixedMultiplierNumerator lam a f)
        (fixedNumerator lam a f n) (fixedBase_ne_zero lam a f hl ha hf) (2 * n)
      rw [fixedLambda_value lam a f hl ha hf, fixedMultiplier_value lam a f hl ha hf,
        ih] at hs
      have hn : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
      rw [fixedNumerator, hn, ← hs, pow_succ', Module.End.mul_apply]

/-- The faster executable recurrence represents exactly the same powers as
the original rational differential operator. -/
theorem iterateFixed_value (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) (n : ℕ) :
    (iterateFixed lam a f n).value =
      (RationalDifferential.differentialOperator ℚ lam.value a.value ^ n) f.value := by
  rw [iterateFixed, ofPolynomials_value, ExecutablePolynomial.pow_eq]
  exact fixedNumerator_value lam a f hl ha hf n

end
end Closure.ExecutableRational
