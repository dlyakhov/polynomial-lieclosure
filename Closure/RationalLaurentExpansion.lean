module

public import Closure.RationalDifferentialOperator
public import Closure.LaurentIndicial
public import Closure.CyclicOrbitRelations
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section

/-!
# Compatibility of rational and Laurent differentiation

The coefficientwise derivative on Laurent series satisfies the product rule.
The standard embedding of `RatFunc k` into Laurent series therefore commutes
with the rational derivative constructed by localization.
-/

namespace Closure.RationalLaurent

noncomputable section
open scoped LaurentSeries PowerSeries RatFunc
open HahnSeries

variable {k : Type*} [Field k]

theorem derivative_coeff (f : k⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative k f).coeff n = ((n + 1 : ℤ) : k) * f.coeff (n + 1) := by
  simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff,
    Nat.cast_one, Ring.choose_one_right, zsmul_eq_mul]

theorem derivative_single_mul (m : ℤ) (c : k) (f : k⸨X⸩) :
    LaurentSeries.derivative k (single m c * f) =
      single (m - 1) ((m : k) * c) * f + single m c * LaurentSeries.derivative k f := by
  ext n
  simp only [derivative_coeff, coeff_single_mul, coeff_add]
  rw [show n - (m - 1) = n + 1 - m by omega,
    show n - m + 1 = n + 1 - m by omega]
  push_cast
  ring

theorem derivative_powerSeries (f : k⟦X⟧) :
    LaurentSeries.derivative k (f : k⸨X⸩) = (PowerSeries.derivative f : k⸨X⸩) := by
  ext n
  rw [derivative_coeff]
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega,
      LaurentSeries.coeff_coe_powerSeries,
      LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_derivative]
    push_cast
    ring
  · have hn' : n < 0 := lt_of_not_ge hn
    rw [PowerSeries.coeff_coe (PowerSeries.derivative f) n, ite_eq_left hn']
    by_cases hn1 : n + 1 = 0
    · simp [hn1]
    · have hn1' : n + 1 < 0 := by omega
      rw [PowerSeries.coeff_coe, ite_eq_left hn1', mul_zero]

theorem derivative_mul_factored (m n : ℤ) (f g : k⟦X⟧) :
    LaurentSeries.derivative k
      ((single m 1 * (f : k⸨X⸩)) * (single n 1 * (g : k⸨X⸩))) =
      (single m 1 * (f : k⸨X⸩)) *
        LaurentSeries.derivative k (single n 1 * (g : k⸨X⸩)) +
      (single n 1 * (g : k⸨X⸩)) *
        LaurentSeries.derivative k (single m 1 * (f : k⸨X⸩)) := by
  have hprod : (single m 1 * (f : k⸨X⸩)) * (single n 1 * (g : k⸨X⸩)) =
      single m 1 * (single n 1 * ((f * g : k⟦X⟧) : k⸨X⸩)) := by
    rw [PowerSeries.coe_mul]
    ring
  rw [hprod]
  simp only [derivative_single_mul]
  rw [derivative_powerSeries (f * g), Derivation.leibniz]
  simp only [derivative_powerSeries, smul_eq_mul,
    PowerSeries.coe_add, PowerSeries.coe_mul]
  ring

/-- Product rule for the coefficientwise Laurent derivative. -/
theorem derivative_mul (f g : k⸨X⸩) :
    LaurentSeries.derivative k (f * g) =
      f * LaurentSeries.derivative k g + g * LaurentSeries.derivative k f := by
  simpa only [LaurentSeries.single_order_mul_powerSeriesPart] using
    derivative_mul_factored f.order g.order f.powerSeriesPart g.powerSeriesPart

/-- The coefficientwise Laurent derivative, now bundled as a derivation. -/
def laurentDerivation : Derivation k k⸨X⸩ k⸨X⸩ where
  toFun f := LaurentSeries.derivative k f
  map_add' f g := map_add (LaurentSeries.derivative k) f g
  map_smul' c f := by
    ext n
    simp only [derivative_coeff, Algebra.smul_def,
      HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      ofPowerSeries_C, HahnSeries.C_apply, coeff_single_mul, sub_zero,
      coeff_smul, RingHom.id_apply]
    ring
  map_one_eq_zero' := by
    change LaurentSeries.derivative k (1 : k⸨X⸩) = 0
    have h := derivative_powerSeries (1 : k⟦X⟧)
    simpa only [PowerSeries.coe_one, Derivation.map_one_eq_zero,
      PowerSeries.coe_zero] using h
  leibniz' f g := by
    change LaurentSeries.derivative k (f * g) =
      f • LaurentSeries.derivative k g + g • LaurentSeries.derivative k f
    simpa only [smul_eq_mul] using derivative_mul f g

@[simp] theorem laurentDerivation_apply (f : k⸨X⸩) :
    laurentDerivation f = LaurentSeries.derivative k f := rfl

theorem derivative_div (f g : k⸨X⸩) :
    LaurentSeries.derivative k (f / g) =
      (g * LaurentSeries.derivative k f - f * LaurentSeries.derivative k g) / g ^ 2 := by
  simpa only [laurentDerivation_apply, smul_eq_mul, div_eq_mul_inv,
    inv_pow, mul_comm] using (laurentDerivation (k := k)).leibniz_div f g

variable (k)

/-- Expansion at `X = 0`, using the canonical rational-to-Laurent embedding. -/
def expansion : RatFunc k →ₐ[k] k⸨X⸩ where
  __ := algebraMap (RatFunc k) k⸨X⸩
  commutes' c := by
    change algebraMap (RatFunc k) k⸨X⸩
      (algebraMap (Polynomial k) (RatFunc k) (Polynomial.C c)) = _
    rw [← IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) k⸨X⸩]
    rw [Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_C]
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply]
    rfl

theorem expansion_injective : Function.Injective (expansion k) :=
  (expansion k).injective

@[simp] theorem expansion_C (c : k) :
    expansion k (RatFunc.C c) = single (0 : ℤ) c := by
  change expansion k (algebraMap k (RatFunc k) c) = _
  rw [(expansion k).commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply]
  change ofPowerSeries ℤ k (PowerSeries.C c) = single 0 c
  exact ofPowerSeries_C c

/-- Expansion as a linear map with the coefficientwise module structure on
Laurent series used by `LaurentIndicial.differentialOperator`. -/
def expansionLinear : RatFunc k →ₗ[k] k⸨X⸩ where
  toFun := expansion k
  map_add' := (expansion k).map_add
  map_smul' c r := by
    rw [Algebra.smul_def, map_mul]
    change expansion k (RatFunc.C c) * expansion k r = c • expansion k r
    rw [expansion_C, single_zero_mul_eq_smul]

@[simp] theorem expansionLinear_apply (r : RatFunc k) :
    expansionLinear k r = expansion k r := rfl

@[simp] theorem expansion_polynomial (p : Polynomial k) :
    expansion k (algebraMap (Polynomial k) (RatFunc k) p) =
      ((p : k⟦X⟧) : k⸨X⸩) :=
  (RatFunc.coe_coe p).symm

theorem derivative_expansion_polynomial (p : Polynomial k) :
    LaurentSeries.derivative k
        (expansion k (algebraMap (Polynomial k) (RatFunc k) p)) =
      expansion k (algebraMap (Polynomial k) (RatFunc k) p.derivative) := by
  rw [expansion_polynomial, expansion_polynomial, derivative_powerSeries,
    PowerSeries.derivative_coe]

/-- Rational differentiation and formal expansion commute. -/
theorem derivative_expansion (r : RatFunc k) :
    LaurentSeries.derivative k (expansion k r) =
      expansion k (RationalDifferential.derivative k r) := by
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective (Polynomial k) r
  rw [map_div₀, derivative_div, RationalDifferential.derivative_div]
  simp only [map_sub, map_mul, map_div₀, map_pow,
    derivative_expansion_polynomial, RationalDifferential.derivative_polynomial]

/-- The two actual differential operators are intertwined by expansion. -/
theorem expansion_differentialOperator (lam a r : RatFunc k) :
    expansion k (RationalDifferential.differentialOperator k lam a r) =
      LaurentIndicial.differentialOperator (expansion k lam) (expansion k a)
        (expansion k r) := by
  simp only [RationalDifferential.differentialOperator_apply,
    LaurentIndicial.differentialOperator_apply, map_add, map_mul, derivative_expansion]

/-- Every rational operator iterate expands to the corresponding Laurent iterate. -/
theorem expansion_differentialOperator_pow (lam a r : RatFunc k) (n : ℕ) :
    expansion k ((RationalDifferential.differentialOperator k lam a ^ n) r) =
      (LaurentIndicial.differentialOperator (expansion k lam) (expansion k a) ^ n)
        (expansion k r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, expansion_differentialOperator,
        ih, pow_succ', Module.End.mul_apply]

/-- Expansion identifies the rational cyclic space with its Laurent image. -/
theorem map_cyclicSpan (lam a r : RatFunc k) :
    (CyclicOperators.cyclicSpan (RationalDifferential.differentialOperator k lam a) r).map
        (expansionLinear k) =
      CyclicOperators.cyclicSpan
        (LaurentIndicial.differentialOperator (expansion k lam) (expansion k a))
        (expansion k r) := by
  rw [CyclicOperators.cyclicSpan_eq_span_powers, Submodule.map_span,
    CyclicOperators.cyclicSpan_eq_span_powers]
  congr 1
  ext z
  constructor
  · rintro ⟨_,⟨n,rfl⟩,rfl⟩
    exact ⟨n,(expansion_differentialOperator_pow k lam a r n).symm⟩
  · rintro ⟨n,rfl⟩
    exact ⟨_,⟨n,rfl⟩,expansion_differentialOperator_pow k lam a r n⟩

/-- Finite-dimensionality is unchanged by faithful Laurent expansion. -/
theorem cyclicSpan_finiteDimensional_iff_expansion (lam a r : RatFunc k) :
    FiniteDimensional k
      (CyclicOperators.cyclicSpan (RationalDifferential.differentialOperator k lam a) r) ↔
    FiniteDimensional k
      (CyclicOperators.cyclicSpan
        (LaurentIndicial.differentialOperator (expansion k lam) (expansion k a))
        (expansion k r)) := by
  rw [← map_cyclicSpan]
  constructor
  · intro h
    let := h
    exact Module.Finite.map _ _
  · intro h
    let := h
    exact FiniteDimensional.of_injective
      (Submodule.equivMapOfInjective (expansionLinear k)
        (expansion_injective k) _).toLinearMap
      (Submodule.equivMapOfInjective (expansionLinear k)
        (expansion_injective k) _).injective

end
end Closure.RationalLaurent
