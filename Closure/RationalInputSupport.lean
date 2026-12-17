module

public import Closure.RationalInfinityInput
public import Closure.ExecutablePolynomial
public import Closure.RationalDenominatorAssembly

@[expose] public section

/-!
# Pole support from the supplied, possibly unreduced fractions

The executable product of the three raw denominators contains every finite
pole in the original rational cyclic space. Cancellation in the inputs can
only remove factors. No finite-dimensionality hypothesis is used here.
-/

namespace Closure.RationalInputSupport

open Polynomial
open Closure.RationalInfinityInput (FractionData)

/-- A computable polynomial containing every possible finite input pole. -/
def denominator (lam a f : FractionData) : ℚ[X] :=
  ExecutablePolynomial.mul
    (ExecutablePolynomial.mul lam.denominator a.denominator) f.denominator

@[simp] theorem denominator_eq (lam a f : FractionData) :
    denominator lam a f = lam.denominator * a.denominator * f.denominator := by
  simp only [denominator, ExecutablePolynomial.mul_eq]

theorem denominator_ne_zero (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) :
    denominator lam a f ≠ 0 := by
  rw [denominator_eq]
  exact mul_ne_zero (mul_ne_zero hl ha) hf

noncomputable section

local instance ratFuncRationalAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

open Closure.RationalPoleSupport Closure.CyclicOperators

/-- Reducing a supplied fraction never introduces a denominator factor. -/
theorem value_denom_dvd (f : FractionData) : f.value.denom ∣ f.denominator := by
  exact RatFunc.denom_div_dvd f.numerator f.denominator

/-- The normalized input denominator divides the executable raw product. -/
theorem inputDenominator_dvd (lam a f : FractionData) :
    inputDenominator lam.value a.value f.value ∣ denominator lam a f := by
  rw [inputDenominator, denominator_eq]
  exact mul_dvd_mul (mul_dvd_mul (value_denom_dvd lam) (value_denom_dvd a))
    (value_denom_dvd f)

/-- Every linear combination of iterates has finite pole support in the raw
input denominator. The orbit need not be finite-dimensional. -/
theorem supportedBy_of_mem_cyclicSpan (lam a f : FractionData) (g : RatFunc ℚ)
    (hg : g ∈ cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) :
    SupportedBy (denominator lam a f) g :=
  (RationalDenominatorAssembly.supportedBy_of_mem_cyclicSpan
    lam.value a.value f.value g hg).mono (inputDenominator_dvd lam a f)

/-- In particular, every irreducible factor in any cyclic denominator occurs
in the supplied denominator product. -/
theorem irreducible_dvd_denominator (lam a f : FractionData) (g : RatFunc ℚ)
    (hg : g ∈ cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value)
    (q : ℚ[X]) (hq : Irreducible q) (hdiv : q ∣ g.denom) :
    q ∣ denominator lam a f :=
  (supportedBy_of_mem_cyclicSpan lam a f g hg).irreducible_dvd hq hdiv

end
end Closure.RationalInputSupport
