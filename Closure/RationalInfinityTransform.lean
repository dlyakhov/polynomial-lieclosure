module

public import Closure.RationalLocalOrbit
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.FieldTheory.RatFunc.Degree

@[expose] public section

/-!
# The rational change of coordinate at infinity

Substitution `X ↦ X⁻¹` is constructed as an injective algebra homomorphism.
The derivative chain rule gives the transformed operator
`-X² * lambda(X⁻¹) * d/dX + a(X⁻¹)`. Consequently its expansion at zero is
the genuine expansion of the original operator at infinity.
-/

namespace Closure.RationalInfinity

noncomputable section
open Polynomial
open Closure.CyclicOperators
open scoped LaurentSeries PowerSeries

variable {k : Type*} [Field k]

/-- Substitute a transcendental rational function for the variable. -/
def substitute (u : RatFunc k) (hu : Transcendental k u) : RatFunc k →ₐ[k] RatFunc k :=
  RatFunc.liftAlgHom (Polynomial.aeval u)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (transcendental_iff_injective.mp hu))

@[simp] theorem substitute_polynomial (u : RatFunc k) (hu : Transcendental k u)
    (p : k[X]) : substitute u hu (algebraMap k[X] (RatFunc k) p) = Polynomial.aeval u p := by
  exact RatFunc.liftRingHom_algebraMap _ _ p

@[simp] theorem substitute_X (u : RatFunc k) (hu : Transcendental k u) :
    substitute u hu (RatFunc.X : RatFunc k) = u := by
  change substitute u hu (algebraMap k[X] (RatFunc k) Polynomial.X) = u
  rw [substitute_polynomial, Polynomial.aeval_X]

theorem derivative_substitute_polynomial (u : RatFunc k) (hu : Transcendental k u)
    (p : k[X]) :
    RationalDifferential.derivative k
        (substitute u hu (algebraMap k[X] (RatFunc k) p)) =
      substitute u hu (algebraMap k[X] (RatFunc k) p.derivative) *
        RationalDifferential.derivative k u := by
  rw [substitute_polynomial, substitute_polynomial, Derivation.map_aeval, smul_eq_mul]

/-- Rational chain rule for a transcendental substitution. -/
theorem derivative_substitute (u : RatFunc k) (hu : Transcendental k u) (f : RatFunc k) :
    RationalDifferential.derivative k (substitute u hu f) =
      substitute u hu (RationalDifferential.derivative k f) *
        RationalDifferential.derivative k u := by
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective k[X] f
  rw [map_div₀, RationalDifferential.derivative_div, RationalDifferential.derivative_div]
  simp only [map_div₀, map_sub, map_mul, map_pow, derivative_substitute_polynomial,
    RationalDifferential.derivative_polynomial]
  ring

theorem transcendental_inv_X : Transcendental k ((RatFunc.X : RatFunc k)⁻¹) := by
  rw [Transcendental, IsAlgebraic.inv_iff]
  exact RatFunc.transcendental_X

variable (k)

/-- The actual rational substitution `f(X) ↦ f(X⁻¹)`. -/
def inversion : RatFunc k →ₐ[k] RatFunc k :=
  substitute (RatFunc.X : RatFunc k)⁻¹ transcendental_inv_X

theorem inversion_injective : Function.Injective (inversion k) := (inversion k).injective

@[simp] theorem inversion_X : inversion k (RatFunc.X : RatFunc k) = RatFunc.X⁻¹ :=
  substitute_X _ _

theorem derivative_inversion (f : RatFunc k) :
    RationalDifferential.derivative k (inversion k f) =
      -((RatFunc.X : RatFunc k)⁻¹ ^ 2) *
        inversion k (RationalDifferential.derivative k f) := by
  rw [inversion, derivative_substitute, Derivation.leibniz_inv,
    RationalDifferential.derivative_X, smul_eq_mul, mul_one]
  ring

/-- The transformed coefficient of the derivative at infinity. -/
def infinityLambda (lam : RatFunc k) : RatFunc k :=
  -(RatFunc.X : RatFunc k) ^ 2 * inversion k lam

@[simp] theorem infinityLambda_eq_zero_iff (lam : RatFunc k) :
    infinityLambda k lam = 0 ↔ lam = 0 := by
  constructor
  · intro h
    change -(RatFunc.X : RatFunc k) ^ 2 * inversion k lam = 0 at h
    have hx : -(RatFunc.X : RatFunc k) ^ 2 ≠ 0 :=
      neg_ne_zero.mpr (pow_ne_zero _ RatFunc.X_ne_zero)
    have hi : inversion k lam = 0 := (mul_eq_zero.mp h).resolve_left hx
    apply inversion_injective k
    simpa using hi
  · intro h
    simp [infinityLambda,h]

theorem infinityLambda_ne_zero_iff (lam : RatFunc k) :
    infinityLambda k lam ≠ 0 ↔ lam ≠ 0 :=
  not_congr (infinityLambda_eq_zero_iff k lam)

/-- Inversion intertwines the original operator with the correctly scaled one. -/
theorem inversion_differentialOperator (lam a f : RatFunc k) :
    inversion k (RationalDifferential.differentialOperator k lam a f) =
      RationalDifferential.differentialOperator k (infinityLambda k lam)
        (inversion k a) (inversion k f) := by
  simp only [RationalDifferential.differentialOperator_apply, map_add, map_mul,
    derivative_inversion, infinityLambda]
  field_simp [RatFunc.X_ne_zero]

theorem inversion_differentialOperator_pow (lam a f : RatFunc k) (n : ℕ) :
    inversion k ((RationalDifferential.differentialOperator k lam a ^ n) f) =
      (RationalDifferential.differentialOperator k (infinityLambda k lam)
        (inversion k a) ^ n) (inversion k f) :=
  CyclicTransport.pow_intertwines (inversion k).toLinearMap _ _
    (inversion_differentialOperator k lam a) n f

/-- The inversion change of coordinate preserves the cyclic-orbit decision. -/
theorem cyclicSpan_finiteDimensional_iff_inversion (lam a f : RatFunc k) :
    FiniteDimensional k
      (cyclicSpan (RationalDifferential.differentialOperator k lam a) f) ↔
      FiniteDimensional k
        (cyclicSpan (RationalDifferential.differentialOperator k (infinityLambda k lam)
          (inversion k a)) (inversion k f)) :=
  CyclicTransport.cyclicSpan_finiteDimensional_iff (inversion k).toLinearMap
    (inversion_injective k) _ _ (inversion_differentialOperator k lam a) f

/-- The actual Laurent expansion at infinity. -/
def expansionAtInfinity : RatFunc k →ₐ[k] LaurentSeries k :=
  (RationalLaurent.expansion k).comp (inversion k)

theorem expansionAtInfinity_injective : Function.Injective (expansionAtInfinity k) :=
  (expansionAtInfinity k).injective

theorem expansionAtInfinity_ne_zero (f : RatFunc k) (hf : f ≠ 0) :
    expansionAtInfinity k f ≠ 0 := by
  intro hz
  apply hf
  apply expansionAtInfinity_injective k
  simpa using hz

theorem expansionAtInfinity_differentialOperator (lam a f : RatFunc k) :
    expansionAtInfinity k (RationalDifferential.differentialOperator k lam a f) =
      LaurentIndicial.differentialOperator
        (RationalLaurent.expansion k (infinityLambda k lam))
        (expansionAtInfinity k a) (expansionAtInfinity k f) := by
  change RationalLaurent.expansion k
    (inversion k (RationalDifferential.differentialOperator k lam a f)) = _
  rw [inversion_differentialOperator, RationalLaurent.expansion_differentialOperator]
  rfl

/-- Reversal gives a concrete numerator for polynomial substitution at infinity. -/
theorem inversion_polynomial_reverse (p : k[X]) :
    inversion k (algebraMap k[X] (RatFunc k) p) =
      algebraMap k[X] (RatFunc k) p.reverse / (RatFunc.X : RatFunc k) ^ p.natDegree := by
  let _ : Invertible ((RatFunc.X : RatFunc k)⁻¹) :=
    invertibleOfNonzero (inv_ne_zero RatFunc.X_ne_zero)
  have h := Polynomial.eval₂_reverse_mul_pow (algebraMap k (RatFunc k))
    ((RatFunc.X : RatFunc k)⁻¹) p
  simp only [invOf_eq_inv, inv_inv, ← Polynomial.aeval_def,
    RatFunc.aeval_X_left_eq_algebraMap] at h
  rw [inversion, substitute_polynomial]
  simpa only [div_eq_mul_inv, inv_pow] using h.symm

theorem expansion_X : RationalLaurent.expansion k (RatFunc.X : RatFunc k) =
    HahnSeries.single (1 : ℤ) 1 := RatFunc.coe_X

theorem order_div (f g : k⸨X⸩) (hf : f ≠ 0) (hg : g ≠ 0) :
    (f / g).order = f.order - g.order := by
  have h := HahnSeries.order_mul (div_ne_zero hf hg) hg
  rw [div_mul_cancel₀ f hg] at h
  omega

theorem order_expansion_reverse (p : k[X]) (hp : p ≠ 0) :
    (RationalLaurent.expansion k (algebraMap k[X] (RatFunc k) p.reverse)).order = 0 := by
  have hc : (RationalLaurent.expansion k
      (algebraMap k[X] (RatFunc k) p.reverse)).coeff 0 ≠ 0 := by
    rw [RationalLaurent.expansion_polynomial]
    change ((p.reverse : k⟦X⟧) : k⸨X⸩).coeff ((0 : ℕ) : ℤ) ≠ 0
    rw [LaurentSeries.coeff_coe_powerSeries, Polynomial.coeff_coe,
      Polynomial.coeff_zero_reverse]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
  apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc)
  apply (HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero hc)).mpr
  intro n hn
  rw [RationalLaurent.expansion_polynomial, PowerSeries.coeff_coe, ite_eq_left hn]

theorem order_expansionAtInfinity_polynomial (p : k[X]) (hp : p ≠ 0) :
    (expansionAtInfinity k (algebraMap k[X] (RatFunc k) p)).order =
      -(p.natDegree : ℤ) := by
  change (RationalLaurent.expansion k
    (inversion k (algebraMap k[X] (RatFunc k) p))).order = _
  rw [inversion_polynomial_reverse, map_div₀, map_pow]
  have hn : RationalLaurent.expansion k
      (algebraMap k[X] (RatFunc k) p.reverse) ≠ 0 := by
    apply RationalLocalOrbit.expansion_ne_zero
    exact RatFunc.algebraMap_ne_zero (fun hrev => hp (Polynomial.reverse_eq_zero.mp hrev))
  have hd : RationalLaurent.expansion k (RatFunc.X : RatFunc k) ^ p.natDegree ≠ 0 :=
    pow_ne_zero _ (RationalLocalOrbit.expansion_ne_zero _ RatFunc.X_ne_zero)
  rw [order_div k _ _ hn hd, order_expansion_reverse k p hp, expansion_X,
    HahnSeries.single_pow]
  simp [HahnSeries.order_single]

/-- Laurent order at infinity equals the negative degree of the rational function.
The identity also holds for zero, since both sides use totalized value `0`. -/
theorem order_expansionAtInfinity (f : RatFunc k) :
    (expansionAtInfinity k f).order = -f.intDegree := by
  by_cases hf : f = 0
  · simp [hf]
  have hn : expansionAtInfinity k (algebraMap k[X] (RatFunc k) f.num) ≠ 0 :=
    expansionAtInfinity_ne_zero k _ (RatFunc.algebraMap_ne_zero (RatFunc.num_ne_zero hf))
  have hd : expansionAtInfinity k (algebraMap k[X] (RatFunc k) f.denom) ≠ 0 :=
    expansionAtInfinity_ne_zero k _ (RatFunc.algebraMap_ne_zero f.denom_ne_zero)
  calc
    (expansionAtInfinity k f).order =
        (expansionAtInfinity k (algebraMap k[X] (RatFunc k) f.num) /
          expansionAtInfinity k (algebraMap k[X] (RatFunc k) f.denom)).order := by
      rw [← map_div₀, RatFunc.num_div_denom]
    _ = -(f.num.natDegree : ℤ) - -(f.denom.natDegree : ℤ) := by
      rw [order_div k _ _ hn hd, order_expansionAtInfinity_polynomial k _
        (RatFunc.num_ne_zero hf), order_expansionAtInfinity_polynomial k _ f.denom_ne_zero]
    _ = -f.intDegree := by unfold RatFunc.intDegree; ring

/-- The transformed derivative coefficient has the order computed from the
original rational degree. The nonzero hypothesis is essential here. -/
theorem order_expansion_infinityLambda (lam : RatFunc k) (hlam : lam ≠ 0) :
    (RationalLaurent.expansion k (infinityLambda k lam)).order =
      2 - lam.intDegree := by
  have hx : -(RationalLaurent.expansion k (RatFunc.X : RatFunc k) ^ 2) ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero _
      (RationalLocalOrbit.expansion_ne_zero _ RatFunc.X_ne_zero))
  have hi : RationalLaurent.expansion k (inversion k lam) ≠ 0 :=
    expansionAtInfinity_ne_zero k lam hlam
  have ho : (RationalLaurent.expansion k (inversion k lam)).order = -lam.intDegree :=
    order_expansionAtInfinity k lam
  rw [infinityLambda, map_mul, map_neg, map_pow, HahnSeries.order_mul hx hi,
    HahnSeries.order_neg, expansion_X, HahnSeries.single_pow, ho]
  simp [HahnSeries.order_single, sub_eq_add_neg]

end
end Closure.RationalInfinity
