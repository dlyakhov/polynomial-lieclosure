module

public import Closure.RationalPrimeOrderLaurent

@[expose] public section

/-!
# Indicial obstructions and denominator bounds at arbitrary irreducibles

All order estimates here concern the original rational-function orbit over
the original field.  Extension to a root field and Laurent expansion are
proved transports, not hypotheses on the operator or on its solutions.
-/

namespace Closure.RationalPrimeLocalOrbit

noncomputable section

open Polynomial
open Closure.CyclicOperators Closure.RationalPrimeOrder

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Singularity depth computed from the original irreducible-factor orders. -/
def depth (q : k[X]) (lam a : RatFunc k) : ℤ := by
  classical
  exact max 0 (max (if lam = 0 then 0 else 1 - primeOrder q lam)
    (if a = 0 then 0 else -primeOrder q a))

theorem depth_nonneg (q : k[X]) (lam a : RatFunc k) : 0 ≤ depth q lam a :=
  le_max_left _ _

/-- The actual indicial expression at a chosen algebraic root. -/
def indicialAtRoot (c : K) (lam a : RatFunc k) (s : ℤ) : K :=
  RationalFinitePoint.indicialAt c
    (RationalScalarExtension.embed (algebraMap k K) lam)
    (RationalScalarExtension.embed (algebraMap k K) a) s

variable [CharZero k]

theorem depthAt_embed_eq_depth (q : k[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (lam a : RatFunc k) :
    RationalFinitePoint.depthAt c
      (RationalScalarExtension.embed (algebraMap k K) lam)
      (RationalScalarExtension.embed (algebraMap k K) a) = depth q lam a := by
  classical
  change LaurentIndicial.singularityDepth
    (RationalFinitePoint.expansionAt c (RationalScalarExtension.embed (algebraMap k K) lam))
    (RationalFinitePoint.expansionAt c (RationalScalarExtension.embed (algebraMap k K) a)) = _
  simp only [LaurentIndicial.singularityDepth, depth,
    map_eq_zero, order_expansionAt_embed_eq_primeOrder_charZero q hq c hc]

theorem finite_orbit_has_integer_root
    (q : k[X]) (hq : Irreducible q) (c : K) (hc : Polynomial.aeval c q = 0)
    (lam a f : RatFunc k) (hr : 0 < depth q lam a) (hf : f ≠ 0)
    [FiniteDimensional k (cyclicSpan (RationalDifferential.differentialOperator k lam a) f)] :
    ∃ s : ℤ, indicialAtRoot c lam a s = 0 ∧
      ∀ g ∈ cyclicSpan (RationalDifferential.differentialOperator k lam a) f,
        g ≠ 0 → s ≤ primeOrder q g := by
  let phi := algebraMap k K
  let _ := RationalScalarExtension.cyclicSpan_finiteDimensional_image phi lam a f
  have hr' : 0 < RationalFinitePoint.depthAt c
      (RationalScalarExtension.embed phi lam) (RationalScalarExtension.embed phi a) := by
    rw [depthAt_embed_eq_depth q hq c hc]
    exact hr
  have hf' : RationalScalarExtension.embed phi f ≠ 0 :=
    (map_ne_zero (RationalScalarExtension.embed phi)).mpr hf
  obtain ⟨s, hs, hb⟩ := RationalFinitePoint.finite_orbit_has_integer_root c
    (RationalScalarExtension.embed phi lam) (RationalScalarExtension.embed phi a)
    (RationalScalarExtension.embed phi f) hr' hf'
  refine ⟨s, hs, ?_⟩
  intro g hg hg0
  have hbound := hb (RationalScalarExtension.embed phi g)
    (RationalScalarExtension.embed_mem_cyclicSpan phi lam a f g hg)
  have hg' : RationalScalarExtension.embed phi g ≠ 0 :=
    (map_ne_zero (RationalScalarExtension.embed phi)).mpr hg0
  have horder := (LaurentIndicial.supportedFrom_iff_le_order _
    (RationalFinitePoint.expansionAt_ne_zero c _ hg') s).mp hbound
  rwa [order_expansionAt_embed_eq_primeOrder_charZero q hq c hc] at horder

theorem infinite_of_no_integer_root
    (q : k[X]) (hq : Irreducible q) (c : K) (hc : Polynomial.aeval c q = 0)
    (lam a f : RatFunc k) (hr : 0 < depth q lam a) (hf : f ≠ 0)
    (hroot : ∀ s : ℤ, indicialAtRoot c lam a s ≠ 0) :
    ¬ FiniteDimensional k (cyclicSpan (RationalDifferential.differentialOperator k lam a) f) := by
  intro hfin
  let _ := hfin
  obtain ⟨s, hs, _⟩ := finite_orbit_has_integer_root q hq c hc lam a f hr hf
  exact hroot s hs

theorem orbit_order_bound_of_depth_zero
    (q : k[X]) (hq : Irreducible q) (c : K) (hc : Polynomial.aeval c q = 0)
    (lam a f g : RatFunc k) (hr : depth q lam a = 0)
    (hg : g ∈ cyclicSpan (RationalDifferential.differentialOperator k lam a) f)
    (hg0 : g ≠ 0) : primeOrder q f ≤ primeOrder q g := by
  let phi := algebraMap k K
  have hr' : RationalFinitePoint.depthAt c
      (RationalScalarExtension.embed phi lam) (RationalScalarExtension.embed phi a) = 0 := by
    rw [depthAt_embed_eq_depth q hq c hc]
    exact hr
  have hbound := RationalFinitePoint.orbit_order_bound_of_depth_zero c
    (RationalScalarExtension.embed phi lam) (RationalScalarExtension.embed phi a)
    (RationalScalarExtension.embed phi f) (RationalScalarExtension.embed phi g) hr'
    (RationalScalarExtension.embed_mem_cyclicSpan phi lam a f g hg)
  have hg' : RationalScalarExtension.embed phi g ≠ 0 :=
    (map_ne_zero (RationalScalarExtension.embed phi)).mpr hg0
  have horder := (LaurentIndicial.supportedFrom_iff_le_order _
    (RationalFinitePoint.expansionAt_ne_zero c _ hg') _).mp hbound
  rwa [order_expansionAt_embed_eq_primeOrder_charZero q hq c hc,
    order_expansionAt_embed_eq_primeOrder_charZero q hq c hc] at horder

theorem finite_orbit_order_bound_of_integer_root
    (q : k[X]) (hq : Irreducible q) (c : K) (hc : Polynomial.aeval c q = 0)
    (lam a f g : RatFunc k) (hr : 0 < depth q lam a) (s : ℤ)
    (hroot : indicialAtRoot c lam a s = 0)
    [FiniteDimensional k (cyclicSpan (RationalDifferential.differentialOperator k lam a) f)]
    (hg : g ∈ cyclicSpan (RationalDifferential.differentialOperator k lam a) f)
    (hg0 : g ≠ 0) : s ≤ primeOrder q g := by
  let phi := algebraMap k K
  let _ : CharZero K := charZero_of_injective_algebraMap phi.injective
  let _ := RationalScalarExtension.cyclicSpan_finiteDimensional_image phi lam a f
  have hr' : 0 < RationalFinitePoint.depthAt c
      (RationalScalarExtension.embed phi lam) (RationalScalarExtension.embed phi a) := by
    rw [depthAt_embed_eq_depth q hq c hc]
    exact hr
  have hlead := RationalFinitePoint.principal_ne_zero_of_integer_root c
    (RationalScalarExtension.embed phi lam) (RationalScalarExtension.embed phi a) hr' s hroot
  have hbound := RationalFinitePoint.finite_orbit_order_bound_of_integer_root c
    (RationalScalarExtension.embed phi lam) (RationalScalarExtension.embed phi a)
    (RationalScalarExtension.embed phi f) (RationalScalarExtension.embed phi g) hr' hlead s hroot
    (RationalScalarExtension.embed_mem_cyclicSpan phi lam a f g hg)
  have hg' : RationalScalarExtension.embed phi g ≠ 0 :=
    (map_ne_zero (RationalScalarExtension.embed phi)).mpr hg0
  have horder := (LaurentIndicial.supportedFrom_iff_le_order _
    (RationalFinitePoint.expansionAt_ne_zero c _ hg') s).mp hbound
  rwa [order_expansionAt_embed_eq_primeOrder_charZero q hq c hc] at horder

theorem denom_multiplicity_bound_of_depth_zero
    (q : k[X]) (hq : Irreducible q) (c : K) (hc : Polynomial.aeval c q = 0)
    (lam a f g : RatFunc k) (hr : depth q lam a = 0)
    (hg : g ∈ cyclicSpan (RationalDifferential.differentialOperator k lam a) f) :
    multiplicity q g.denom ≤ multiplicity q f.denom := by
  by_cases hg0 : g = 0
  · simp [hg0]
  apply denom_multiplicity_le_of_order_ge q hq
  have hb := orbit_order_bound_of_depth_zero q hq c hc lam a f g hr hg hg0
  have hf := order_ge_of_denom_multiplicity_le q f (multiplicity q f.denom) le_rfl
  exact hf.trans hb

theorem denom_multiplicity_bound_of_integer_root
    (q : k[X]) (hq : Irreducible q) (c : K) (hc : Polynomial.aeval c q = 0)
    (lam a f g : RatFunc k) (hr : 0 < depth q lam a) (s : ℤ)
    (hroot : indicialAtRoot c lam a s = 0) (B : ℕ) (hB : -(B : ℤ) ≤ s)
    [FiniteDimensional k (cyclicSpan (RationalDifferential.differentialOperator k lam a) f)]
    (hg : g ∈ cyclicSpan (RationalDifferential.differentialOperator k lam a) f) :
    multiplicity q g.denom ≤ B := by
  by_cases hg0 : g = 0
  · simp [hg0]
  apply denom_multiplicity_le_of_order_ge q hq
  exact hB.trans (finite_orbit_order_bound_of_integer_root q hq c hc
    lam a f g hr s hroot hg hg0)

end
end Closure.RationalPrimeLocalOrbit
