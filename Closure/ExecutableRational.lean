module

public import Closure.ExecutablePolynomial
public import Closure.RationalDifferentialOperator

@[expose] public section

/-!
# Executable rational arithmetic and differential iterates

The representation is a pair of rational polynomials. Arithmetic does not
require a gcd or normalization of a nonzero fraction. A zero numerator is
stored as `0/1`, so an orbit that reaches zero stays small. All runtime
polynomial operations use the verified executable wrappers.
-/

namespace Closure.ExecutableRational

open Polynomial
open Closure.RationalInfinityInput (FractionData)

def zero : FractionData := ⟨ExecutablePolynomial.zero, ExecutablePolynomial.one⟩
def one : FractionData := ⟨ExecutablePolynomial.one, ExecutablePolynomial.one⟩

/-- Normalize only the zero numerator; no polynomial factorization is used. -/
def ofPolynomials (n d : ℚ[X]) : FractionData :=
  if RationalResidueRoot.zeroTest n then zero else ⟨n, d⟩

def add (f g : FractionData) : FractionData :=
  ofPolynomials
    (ExecutablePolynomial.add
      (ExecutablePolynomial.mul f.numerator g.denominator)
      (ExecutablePolynomial.mul g.numerator f.denominator))
    (ExecutablePolynomial.mul f.denominator g.denominator)

def sub (f g : FractionData) : FractionData :=
  ofPolynomials
    (ExecutablePolynomial.sub
      (ExecutablePolynomial.mul f.numerator g.denominator)
      (ExecutablePolynomial.mul g.numerator f.denominator))
    (ExecutablePolynomial.mul f.denominator g.denominator)

def mul (f g : FractionData) : FractionData :=
  ofPolynomials
    (ExecutablePolynomial.mul f.numerator g.numerator)
    (ExecutablePolynomial.mul f.denominator g.denominator)

/-- The numerator of the quotient rule, shared by differentiation and T. -/
def derivativeNumerator (f : FractionData) : ℚ[X] :=
  ExecutablePolynomial.sub
    (ExecutablePolynomial.mul f.denominator (ExecutablePolynomial.derivative f.numerator))
    (ExecutablePolynomial.mul f.numerator (ExecutablePolynomial.derivative f.denominator))

def derivative (f : FractionData) : FractionData :=
  ofPolynomials (derivativeNumerator f) (ExecutablePolynomial.pow f.denominator 2)

/-- Direct application of T: the common denominator uses the square, rather
than the cube, of the current denominator. -/
def applyOperatorRaw (lam a f : FractionData) : FractionData :=
  ofPolynomials
    (ExecutablePolynomial.add
      (ExecutablePolynomial.mul
        (ExecutablePolynomial.mul lam.numerator a.denominator) (derivativeNumerator f))
      (ExecutablePolynomial.mul
        (ExecutablePolynomial.mul a.numerator lam.denominator)
        (ExecutablePolynomial.mul f.numerator f.denominator)))
    (ExecutablePolynomial.mul
      (ExecutablePolynomial.mul lam.denominator a.denominator)
      (ExecutablePolynomial.pow f.denominator 2))

/-- Avoid polynomial arithmetic once the cyclic orbit reaches zero. -/
def applyOperator (lam a f : FractionData) : FractionData :=
  if f.isZero then zero else applyOperatorRaw lam a f

def iterate (lam a f : FractionData) : ℕ → FractionData
  | 0 => f
  | n + 1 => applyOperator lam a (iterate lam a f n)

@[simp] theorem zero_valid : zero.Valid := by
  simp [zero, FractionData.Valid]

@[simp] theorem one_valid : one.Valid := by
  simp [one, FractionData.Valid]

theorem ofPolynomials_valid (n d : ℚ[X]) (hd : d ≠ 0) :
    (ofPolynomials n d).Valid := by
  unfold ofPolynomials
  split_ifs
  · exact zero_valid
  · exact hd

theorem add_valid (f g : FractionData) (hf : f.Valid) (hg : g.Valid) :
    (add f g).Valid := by
  apply ofPolynomials_valid
  simpa only [ExecutablePolynomial.mul_eq] using mul_ne_zero hf hg

theorem sub_valid (f g : FractionData) (hf : f.Valid) (hg : g.Valid) :
    (sub f g).Valid := by
  apply ofPolynomials_valid
  simpa only [ExecutablePolynomial.mul_eq] using mul_ne_zero hf hg

theorem mul_valid (f g : FractionData) (hf : f.Valid) (hg : g.Valid) :
    (mul f g).Valid := by
  apply ofPolynomials_valid
  simpa only [ExecutablePolynomial.mul_eq] using mul_ne_zero hf hg

@[simp] theorem derivativeNumerator_eq (f : FractionData) :
    derivativeNumerator f =
      f.denominator * f.numerator.derivative - f.numerator * f.denominator.derivative := by
  simp only [derivativeNumerator, ExecutablePolynomial.sub_eq,
    ExecutablePolynomial.mul_eq, ExecutablePolynomial.derivative_eq]

theorem derivative_valid (f : FractionData) (hf : f.Valid) :
    (derivative f).Valid := by
  apply ofPolynomials_valid
  simpa only [ExecutablePolynomial.pow_eq] using pow_ne_zero 2 hf

theorem applyOperatorRaw_valid (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) :
    (applyOperatorRaw lam a f).Valid := by
  apply ofPolynomials_valid
  simpa only [ExecutablePolynomial.mul_eq, ExecutablePolynomial.pow_eq] using
    mul_ne_zero (mul_ne_zero hl ha) (pow_ne_zero 2 hf)

theorem applyOperator_valid (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) :
    (applyOperator lam a f).Valid := by
  unfold applyOperator
  split_ifs
  · exact zero_valid
  · exact applyOperatorRaw_valid lam a f hl ha hf

theorem iterate_valid (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) (n : ℕ) :
    (iterate lam a f n).Valid := by
  induction n with
  | zero => exact hf
  | succ n ih => exact applyOperator_valid lam a _ hl ha ih

noncomputable section

local instance ratFuncRationalAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

@[simp] theorem zero_value : zero.value = 0 := by
  simp [zero, FractionData.value]

@[simp] theorem one_value : one.value = 1 := by
  simp [one, FractionData.value]

theorem ofPolynomials_value (n d : ℚ[X]) :
    (ofPolynomials n d).value =
      algebraMap ℚ[X] (RatFunc ℚ) n / algebraMap ℚ[X] (RatFunc ℚ) d := by
  unfold ofPolynomials
  split_ifs with hz
  · rw [(RationalResidueRoot.zeroTest_iff n).mp hz]
    simp
  · rfl

theorem add_value (f g : FractionData) (hf : f.Valid) (hg : g.Valid) :
    (add f g).value = f.value + g.value := by
  have hd := RatFunc.algebraMap_ne_zero hf
  have he := RatFunc.algebraMap_ne_zero hg
  rw [add, ofPolynomials_value]
  simp only [ExecutablePolynomial.add_eq,
    ExecutablePolynomial.mul_eq, map_add, map_mul, FractionData.value]
  field_simp

theorem sub_value (f g : FractionData) (hf : f.Valid) (hg : g.Valid) :
    (sub f g).value = f.value - g.value := by
  have hd := RatFunc.algebraMap_ne_zero hf
  have he := RatFunc.algebraMap_ne_zero hg
  rw [sub, ofPolynomials_value]
  simp only [ExecutablePolynomial.sub_eq,
    ExecutablePolynomial.mul_eq, map_sub, map_mul, FractionData.value]
  field_simp

theorem mul_value (f g : FractionData) :
    (mul f g).value = f.value * g.value := by
  rw [mul, ofPolynomials_value]
  simp only [ExecutablePolynomial.mul_eq,
    map_mul, FractionData.value]
  exact (div_mul_div_comm _ _ _ _).symm

theorem derivative_value (f : FractionData) :
    (derivative f).value = RationalDifferential.derivative ℚ f.value := by
  rw [derivative, ofPolynomials_value, derivativeNumerator_eq,
    ExecutablePolynomial.pow_eq, FractionData.value,
    RationalDifferential.derivative_polynomial_div]

theorem applyOperatorRaw_value (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) :
    (applyOperatorRaw lam a f).value =
      RationalDifferential.differentialOperator ℚ lam.value a.value f.value := by
  have hl0 := RatFunc.algebraMap_ne_zero hl
  have ha0 := RatFunc.algebraMap_ne_zero ha
  have hf0 := RatFunc.algebraMap_ne_zero hf
  rw [applyOperatorRaw, ofPolynomials_value]
  simp only [ExecutablePolynomial.add_eq,
    ExecutablePolynomial.mul_eq, ExecutablePolynomial.pow_eq, derivativeNumerator_eq,
    RationalDifferential.differentialOperator_apply, FractionData.value,
    RationalDifferential.derivative_polynomial_div, map_add, map_mul, map_sub, map_pow]
  field_simp

theorem applyOperator_value (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) :
    (applyOperator lam a f).value =
      RationalDifferential.differentialOperator ℚ lam.value a.value f.value := by
  unfold applyOperator
  split_ifs with hz
  · have hzero := (FractionData.isZero_iff_value f hf).mp hz
    rw [hzero, map_zero, zero_value]
  · exact applyOperatorRaw_value lam a f hl ha hf

/-- The executable list recursion agrees with every power of the actual
linear differential operator on the rational function field. -/
theorem iterate_value (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) (n : ℕ) :
    (iterate lam a f n).value =
      (RationalDifferential.differentialOperator ℚ lam.value a.value ^ n) f.value := by
  induction n with
  | zero => simp only [iterate, pow_zero, Module.End.one_apply]
  | succ n ih =>
      rw [iterate, applyOperator_value lam a _ hl ha (iterate_valid lam a f hl ha hf n),
        ih, pow_succ', Module.End.mul_apply]

end
end Closure.ExecutableRational
