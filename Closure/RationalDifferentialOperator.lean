module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section

/-!
# The derivative and first-order operators on the actual rational function field

The ordinary derivative is constructed on `RatFunc k` through the universal
property of localization and dual numbers. It agrees with polynomial
differentiation and satisfies the quotient rule. No derivation is postulated.
-/

namespace Closure.RationalDifferential

noncomputable section
open Polynomial

variable (k : Type*) [Field k]

/-- The standard embedding of polynomials into rational functions. -/
def polynomialEmbedding : k[X] →ₐ[k] RatFunc k :=
  IsScalarTower.toAlgHom k k[X] (RatFunc k)

theorem polynomialEmbedding_injective :
    Function.Injective (polynomialEmbedding k) :=
  RatFunc.algebraMap_injective k

/-- Substitute the dual number `X + ε` into a polynomial. -/
def polynomialDual : k[X] →ₐ[k] TrivSqZeroExt (RatFunc k) (RatFunc k) :=
  Polynomial.aeval (TrivSqZeroExt.inl (RatFunc.X : RatFunc k) +
    TrivSqZeroExt.inr 1)

theorem polynomialDual_fst (p : k[X]) :
    (polynomialDual k p).fst = polynomialEmbedding k p := by
  have he : (TrivSqZeroExt.fstHom k (RatFunc k) (RatFunc k)).comp
      (polynomialDual k) = polynomialEmbedding k := by
    apply Polynomial.algHom_ext
    change (polynomialDual k Polynomial.X).fst = _
    unfold polynomialDual
    rw [Polynomial.aeval_X]
    change (RatFunc.X : RatFunc k) + 0 = RatFunc.X
    exact add_zero _
  exact AlgHom.congr_fun he p

theorem polynomialDual_units (p : nonZeroDivisors k[X]) :
    IsUnit (polynomialDual k p) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, polynomialDual_fst]
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hp : (p : k[X]) = 0 := (polynomialEmbedding_injective k)
    (by simpa using hz)
  exact (nonZeroDivisors.ne_zero p.property) hp

/-- The polynomial dual-number map extends to the fraction field. -/
def rationalDual : RatFunc k →ₐ[k] TrivSqZeroExt (RatFunc k) (RatFunc k) :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors k[X]) (S := RatFunc k)
    (f := polynomialDual k) (polynomialDual_units k)

@[simp] theorem rationalDual_embedding (p : k[X]) :
    rationalDual k (polynomialEmbedding k p) = polynomialDual k p := by
  exact IsLocalization.lift_eq (M := nonZeroDivisors k[X]) (S := RatFunc k)
    (polynomialDual_units k) p

theorem rationalDual_fst (r : RatFunc k) : (rationalDual k r).fst = r := by
  have he : (TrivSqZeroExt.fstHom k (RatFunc k) (RatFunc k)).toRingHom.comp
      (rationalDual k).toRingHom = RingHom.id (RatFunc k) := by
    apply IsLocalization.ringHom_ext (M := nonZeroDivisors k[X])
    apply RingHom.ext
    intro p
    change (rationalDual k (polynomialEmbedding k p)).fst = polynomialEmbedding k p
    rw [rationalDual_embedding, polynomialDual_fst]
  exact RingHom.congr_fun he r

/-- The ordinary `k`-linear derivative of rational functions in one variable. -/
def derivative : Derivation k (RatFunc k) (RatFunc k) where
  toFun r := (rationalDual k r).snd
  map_add' r s := by simp
  map_smul' c r := by simp
  map_one_eq_zero' := by simp
  leibniz' r s := by
    simp [TrivSqZeroExt.snd_mul, rationalDual_fst, smul_eq_mul, mul_comm]

@[simp] theorem derivative_X : derivative k (RatFunc.X : RatFunc k) = 1 := by
  change (rationalDual k (polynomialEmbedding k Polynomial.X)).snd = _
  rw [rationalDual_embedding]
  unfold polynomialDual
  rw [Polynomial.aeval_X]
  simp

/-- Agreement with the formal derivative of a polynomial. -/
@[simp] theorem derivative_polynomial (p : k[X]) :
    derivative k (algebraMap k[X] (RatFunc k) p) =
      algebraMap k[X] (RatFunc k) p.derivative := by
  have h := (derivative k).map_aeval p (RatFunc.X : RatFunc k)
  simpa using h

@[simp] theorem derivative_C (c : k) : derivative k (RatFunc.C c) = 0 := by
  exact (derivative k).map_algebraMap c

/-- The usual quotient rule, valid also when the totalized denominator is zero. -/
theorem derivative_div (r s : RatFunc k) :
    derivative k (r / s) =
      (s * derivative k r - r * derivative k s) / s ^ 2 := by
  simpa only [smul_eq_mul, div_eq_mul_inv, inv_pow, mul_comm] using
    (derivative k).leibniz_div r s

/-- An explicit formula in terms of polynomial numerators and denominators. -/
theorem derivative_polynomial_div (p q : k[X]) :
    derivative k (algebraMap k[X] (RatFunc k) p /
      algebraMap k[X] (RatFunc k) q) =
      algebraMap k[X] (RatFunc k) (q * p.derivative - p * q.derivative) /
        algebraMap k[X] (RatFunc k) (q ^ 2) := by
  rw [derivative_div, derivative_polynomial, derivative_polynomial]
  simp only [map_sub, map_mul, map_pow]

/-- The derivative can be evaluated from the normalized numerator and
denominator supplied by `RatFunc`. -/
theorem derivative_num_denom (r : RatFunc k) :
    derivative k r =
      algebraMap k[X] (RatFunc k)
        (r.denom * r.num.derivative - r.num * r.denom.derivative) /
      algebraMap k[X] (RatFunc k) (r.denom ^ 2) := by
  calc
    derivative k r = derivative k
        (algebraMap k[X] (RatFunc k) r.num /
          algebraMap k[X] (RatFunc k) r.denom) :=
      congrArg (derivative k) (RatFunc.num_div_denom r).symm
    _ = _ := derivative_polynomial_div k r.num r.denom

/-- The constructed derivative is the unique `k`-derivation taking `X` to `1`. -/
theorem eq_derivative_of_map_X (D : Derivation k (RatFunc k) (RatFunc k))
    (hX : D (RatFunc.X : RatFunc k) = 1) : D = derivative k := by
  have hpoly (p : k[X]) : D (algebraMap k[X] (RatFunc k) p) =
      algebraMap k[X] (RatFunc k) p.derivative := by
    simpa [hX] using D.map_aeval p (RatFunc.X : RatFunc k)
  ext r
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective k[X] r
  rw [Derivation.leibniz_div, Derivation.leibniz_div, hpoly, hpoly,
    derivative_polynomial, derivative_polynomial]

/-- `λ d/dX + a`, as an actual `k`-linear endomorphism of `RatFunc k`. -/
def differentialOperator (lam a : RatFunc k) : Module.End k (RatFunc k) :=
  (LinearMap.mulLeft k lam).comp (derivative k).toLinearMap + LinearMap.mulLeft k a

@[simp] theorem differentialOperator_apply (lam a r : RatFunc k) :
    differentialOperator k lam a r = lam * derivative k r + a * r := rfl

end
end Closure.RationalDifferential
