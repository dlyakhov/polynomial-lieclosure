module

public import Closure.RationalInfinityTransform

@[expose] public section

/-!
# An actual degree bound at infinity

The coordinate change and the local indicial theorem yield a bound on
`RatFunc.intDegree`, not merely on an unrelated abstract order. Zero is
excluded when converting a support bound to the order of a nonzero series.
-/

namespace Closure.RationalInfinity

noncomputable section

open Closure.CyclicOperators

variable {k : Type*} [Field k]

def depthAtInfinity (lambda a : RatFunc k) : ℤ :=
  RationalLocalOrbit.depthAtZero (infinityLambda k lambda) (inversion k a)

def indicialAtInfinity (lambda a : RatFunc k) (s : ℤ) : k :=
  RationalLocalOrbit.indicialAtZero (infinityLambda k lambda) (inversion k a) s

/-- The singularity depth at infinity is computed from the signed degrees
of the input coefficients, with zero coefficients omitted from the maximum. -/
theorem depthAtInfinity_eq_degrees [DecidableEq (RatFunc k)] (lambda a : RatFunc k) :
    depthAtInfinity lambda a =
      max 0 (max (if lambda = 0 then 0 else lambda.intDegree-1)
        (if a = 0 then 0 else a.intDegree)) := by
  classical
  have hA : (RationalLaurent.expansion k (inversion k a)).order = -a.intDegree :=
    order_expansionAtInfinity k a
  have hA0 : RationalLaurent.expansion k (inversion k a) = 0 ↔ a = 0 := by
    constructor
    · intro hz
      apply expansionAtInfinity_injective k
      simpa using hz
    · rintro rfl
      simp
  by_cases hl : lambda = 0
  · simp only [depthAtInfinity, RationalLocalOrbit.depthAtZero,
      LaurentIndicial.singularityDepth, hl, infinityLambda, map_zero,
      mul_zero, hA0, hA, neg_neg, ite_true]
  · have hL0 : RationalLaurent.expansion k (infinityLambda k lambda) ≠ 0 :=
      RationalLocalOrbit.expansion_ne_zero _ ((infinityLambda_ne_zero_iff k lambda).mpr hl)
    simp only [depthAtInfinity, RationalLocalOrbit.depthAtZero,
      LaurentIndicial.singularityDepth, hL0, hl, ite_false,
      order_expansion_infinityLambda k lambda hl, hA0, hA, neg_neg]
    congr 2
    omega

theorem inversion_ne_zero (f : RatFunc k) (hf : f ≠ 0) : inversion k f ≠ 0 := by
  intro hz
  apply hf
  apply inversion_injective k
  simpa using hz

theorem orderAtZero_inversion (f : RatFunc k) :
    RationalLocalOrbit.orderAtZero (inversion k f) = -f.intDegree :=
  order_expansionAtInfinity k f

theorem map_cyclicSpan_inversion (lambda a f : RatFunc k) :
    (cyclicSpan (RationalDifferential.differentialOperator k lambda a) f).map
        (inversion k).toLinearMap =
      cyclicSpan (RationalDifferential.differentialOperator k (infinityLambda k lambda)
        (inversion k a)) (inversion k f) :=
  CyclicTransport.map_cyclicSpan (inversion k).toLinearMap _ _
    (inversion_differentialOperator k lambda a) f

theorem inversion_mem_cyclicSpan (lambda a f g : RatFunc k)
    (hg : g ∈ cyclicSpan (RationalDifferential.differentialOperator k lambda a) f) :
    inversion k g ∈
      cyclicSpan (RationalDifferential.differentialOperator k (infinityLambda k lambda)
        (inversion k a)) (inversion k f) := by
  rw [← map_cyclicSpan_inversion lambda a f]
  exact Submodule.mem_map_of_mem hg

/-- At regular infinity the entire orbit preserves its initial degree bound. -/
theorem degree_bound_of_depth_zero (lambda a f g : RatFunc k)
    (hr : depthAtInfinity lambda a = 0)
    (hg : g ∈ cyclicSpan (RationalDifferential.differentialOperator k lambda a) f)
    (hg0 : g ≠ 0) : g.intDegree ≤ f.intDegree := by
  have hbound := RationalLocalOrbit.orbit_order_bound_of_depth_zero
    (infinityLambda k lambda) (inversion k a) (inversion k f) (inversion k g)
    hr (inversion_mem_cyclicSpan lambda a f g hg)
  have hnonzero := RationalLocalOrbit.expansion_ne_zero (inversion k g)
    (inversion_ne_zero g hg0)
  have hle := (LaurentIndicial.supportedFrom_iff_le_order _ hnonzero _).mp hbound
  change RationalLocalOrbit.orderAtZero (inversion k f) ≤
    RationalLocalOrbit.orderAtZero (inversion k g) at hle
  rw [orderAtZero_inversion, orderAtZero_inversion] at hle
  omega

theorem finite_orbit_has_integer_root_at_infinity (lambda a f : RatFunc k)
    (hr : 0 < depthAtInfinity lambda a) (hf : f ≠ 0)
    [FiniteDimensional k (cyclicSpan (RationalDifferential.differentialOperator k lambda a) f)] :
    ∃ s : ℤ, indicialAtInfinity lambda a s = 0 := by
  let _ : FiniteDimensional k
      (cyclicSpan (RationalDifferential.differentialOperator k (infinityLambda k lambda)
        (inversion k a)) (inversion k f)) :=
    (cyclicSpan_finiteDimensional_iff_inversion k lambda a f).mp inferInstance
  obtain ⟨s,hs,_⟩ := RationalLocalOrbit.finite_orbit_has_integer_root
    (infinityLambda k lambda) (inversion k a) (inversion k f) hr
    (inversion_ne_zero f hf)
  exact ⟨s,hs⟩

theorem infinite_of_no_integer_root_at_infinity (lambda a f : RatFunc k)
    (hr : 0 < depthAtInfinity lambda a) (hf : f ≠ 0)
    (hroot : ∀ s : ℤ, indicialAtInfinity lambda a s ≠ 0) :
    ¬ FiniteDimensional k (cyclicSpan (RationalDifferential.differentialOperator k lambda a) f) := by
  intro hfin
  let _ := hfin
  obtain ⟨s,hs⟩ := finite_orbit_has_integer_root_at_infinity lambda a f hr hf
  exact hroot s hs

section CharZero

variable [CharZero k]

/-- In the singular branch an integer indicial root bounds actual rational degree. -/
theorem degree_bound_of_integer_root (lambda a f g : RatFunc k)
    (hr : 0 < depthAtInfinity lambda a)
    (hlambda : (RationalLaurent.expansion k (infinityLambda k lambda)).coeff
      (1-depthAtInfinity lambda a) ≠ 0) (s₀ : ℤ)
    (hroot : indicialAtInfinity lambda a s₀ = 0)
    [FiniteDimensional k (cyclicSpan (RationalDifferential.differentialOperator k lambda a) f)]
    (hg : g ∈ cyclicSpan (RationalDifferential.differentialOperator k lambda a) f)
    (hg0 : g ≠ 0) : g.intDegree ≤ -s₀ := by
  let _ : FiniteDimensional k
      (cyclicSpan (RationalDifferential.differentialOperator k (infinityLambda k lambda)
        (inversion k a)) (inversion k f)) :=
    (cyclicSpan_finiteDimensional_iff_inversion k lambda a f).mp inferInstance
  have hbound := RationalLocalOrbit.finite_orbit_order_bound_of_integer_root
    (infinityLambda k lambda) (inversion k a) (inversion k f) (inversion k g)
    hr hlambda s₀ hroot (inversion_mem_cyclicSpan lambda a f g hg)
  have hnonzero := RationalLocalOrbit.expansion_ne_zero (inversion k g)
    (inversion_ne_zero g hg0)
  have hle := (LaurentIndicial.supportedFrom_iff_le_order _ hnonzero _).mp hbound
  change s₀ ≤ RationalLocalOrbit.orderAtZero (inversion k g) at hle
  rw [orderAtZero_inversion] at hle
  omega

theorem infinite_of_seed_degree_gt_root (lambda a f : RatFunc k)
    (hr : 0 < depthAtInfinity lambda a)
    (hlambda : (RationalLaurent.expansion k (infinityLambda k lambda)).coeff
      (1-depthAtInfinity lambda a) ≠ 0) (s₀ : ℤ)
    (hroot : indicialAtInfinity lambda a s₀ = 0) (hf : f ≠ 0)
    (hgt : -s₀ < f.intDegree) :
    ¬ FiniteDimensional k (cyclicSpan (RationalDifferential.differentialOperator k lambda a) f) := by
  intro hfin
  let _ := hfin
  exact (not_le_of_gt hgt)
    (degree_bound_of_integer_root lambda a f f hr hlambda s₀ hroot (mem_cyclicSpan _ _) hf)

end CharZero
end
end Closure.RationalInfinity
