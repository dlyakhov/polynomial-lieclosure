module

public import Closure.RationalInfinityTransform
public import Mathlib.RingTheory.Algebraic.Integral

@[expose] public section

/-!
# Actual Laurent expansions at finite points

Translation by an arbitrary scalar transports the rational derivative and its
cyclic orbit to the expansion at zero. The local indicial obstruction and
pole bounds therefore apply at every finite point of the coefficient field.
-/

namespace Closure.RationalFinitePoint

noncomputable section
open Polynomial
open Closure.CyclicOperators
open scoped LaurentSeries PowerSeries

variable {k : Type*} [Field k]

theorem transcendental_X_add_C (c : k) :
    Transcendental k ((RatFunc.X : RatFunc k) + RatFunc.C c) := by
  intro h
  have hc : IsAlgebraic k (RatFunc.C c) := isAlgebraic_algebraMap c
  have hx := h.sub hc
  rw [add_sub_cancel_right] at hx
  exact RatFunc.transcendental_X hx

/-- Rational substitution `f(X) ↦ f(X+c)`. -/
def translate (c : k) : RatFunc k →ₐ[k] RatFunc k :=
  RationalInfinity.substitute (RatFunc.X + RatFunc.C c) (transcendental_X_add_C c)

theorem translate_injective (c : k) : Function.Injective (translate c) :=
  (translate c).injective

@[simp] theorem translate_X (c : k) :
    translate c (RatFunc.X : RatFunc k) = RatFunc.X + RatFunc.C c :=
  RationalInfinity.substitute_X _ _

@[simp] theorem translate_C (c d : k) : translate c (RatFunc.C d) = RatFunc.C d := by
  exact (translate c).commutes d

@[simp] theorem translate_polynomial (c : k) (p : k[X]) :
    translate c (algebraMap k[X] (RatFunc k) p) =
      Polynomial.aeval ((RatFunc.X : RatFunc k) + RatFunc.C c) p :=
  RationalInfinity.substitute_polynomial _ _ p

theorem translate_polynomial_comp (c : k) (p : k[X]) :
    translate c (algebraMap k[X] (RatFunc k) p) =
      algebraMap k[X] (RatFunc k) (p.comp (Polynomial.X + Polynomial.C c)) := by
  rw [translate_polynomial]
  simp only [← RatFunc.aeval_X_left_eq_algebraMap, Polynomial.aeval_comp,
    Polynomial.aeval_add, Polynomial.aeval_X, Polynomial.aeval_C,
    RatFunc.algebraMap_eq_C]

theorem derivative_translate (c : k) (f : RatFunc k) :
    RationalDifferential.derivative k (translate c f) =
      translate c (RationalDifferential.derivative k f) := by
  rw [translate, RationalInfinity.derivative_substitute]
  simp

theorem translate_differentialOperator (c : k) (lam a f : RatFunc k) :
    translate c (RationalDifferential.differentialOperator k lam a f) =
      RationalDifferential.differentialOperator k (translate c lam) (translate c a)
        (translate c f) := by
  simp only [RationalDifferential.differentialOperator_apply, map_add, map_mul,
    derivative_translate]

theorem translate_differentialOperator_pow (c : k) (lam a f : RatFunc k) (n : ℕ) :
    translate c ((RationalDifferential.differentialOperator k lam a ^ n) f) =
      (RationalDifferential.differentialOperator k (translate c lam) (translate c a) ^ n)
        (translate c f) :=
  CyclicTransport.pow_intertwines (translate c).toLinearMap _ _
    (translate_differentialOperator c lam a) n f

theorem cyclicSpan_finiteDimensional_iff_translate (c : k) (lam a f : RatFunc k) :
    FiniteDimensional k (cyclicSpan (RationalDifferential.differentialOperator k lam a) f) ↔
      FiniteDimensional k
        (cyclicSpan (RationalDifferential.differentialOperator k (translate c lam)
          (translate c a)) (translate c f)) :=
  CyclicTransport.cyclicSpan_finiteDimensional_iff (translate c).toLinearMap
    (translate_injective c) _ _ (translate_differentialOperator c lam a) f

/-- The actual Laurent expansion in the local parameter `X-c`. -/
def expansionAt (c : k) : RatFunc k →ₐ[k] LaurentSeries k :=
  (RationalLaurent.expansion k).comp (translate c)

theorem expansionAt_injective (c : k) : Function.Injective (expansionAt c) :=
  (expansionAt c).injective

theorem expansionAt_ne_zero (c : k) (f : RatFunc k) (hf : f ≠ 0) :
    expansionAt c f ≠ 0 := by
  intro h
  exact hf ((expansionAt c).injective (by simpa using h))

theorem expansionAt_polynomial (c : k) (p : k[X]) :
    expansionAt c (algebraMap k[X] (RatFunc k) p) =
      ((p.comp (Polynomial.X + Polynomial.C c) : k⟦X⟧) : LaurentSeries k) := by
  change RationalLaurent.expansion k (translate c (algebraMap k[X] (RatFunc k) p)) = _
  rw [translate_polynomial_comp, RationalLaurent.expansion_polynomial]

theorem expansionAt_differentialOperator (c : k) (lam a f : RatFunc k) :
    expansionAt c (RationalDifferential.differentialOperator k lam a f) =
      LaurentIndicial.differentialOperator (expansionAt c lam) (expansionAt c a)
        (expansionAt c f) := by
  change RationalLaurent.expansion k
      (translate c (RationalDifferential.differentialOperator k lam a f)) = _
  rw [translate_differentialOperator, RationalLaurent.expansion_differentialOperator]
  rfl

/-- Local singularity depth at a finite point. -/
def depthAt (c : k) (lam a : RatFunc k) : ℤ :=
  RationalLocalOrbit.depthAtZero (translate c lam) (translate c a)

/-- The local affine indicial expression, evaluated at an integer. -/
def indicialAt (c : k) (lam a : RatFunc k) (s : ℤ) : k :=
  RationalLocalOrbit.indicialAtZero (translate c lam) (translate c a) s

theorem depthAt_nonneg (c : k) (lam a : RatFunc k) : 0 ≤ depthAt c lam a :=
  LaurentIndicial.singularityDepth_nonneg (expansionAt c lam) (expansionAt c a)

/-- At positive depth, the existence of any indicial root forces the derivative
principal coefficient to be nonzero. -/
theorem principal_ne_zero_of_integer_root (c : k) (lam a : RatFunc k)
    (hr : 0 < depthAt c lam a) (s : ℤ) (hs : indicialAt c lam a s = 0) :
    (expansionAt c lam).coeff (1-depthAt c lam a) ≠ 0 := by
  have hn := LaurentIndicial.indicial_coefficients_not_both_zero
    (expansionAt c lam) (expansionAt c a) hr
  change (expansionAt c lam).coeff (1-depthAt c lam a) ≠ 0 ∨
    (expansionAt c a).coeff (-depthAt c lam a) ≠ 0 at hn
  intro h
  have ha := hn.resolve_left (not_not.mpr h)
  apply ha
  change (expansionAt c lam).coeff (1-depthAt c lam a) * (s : k) +
    (expansionAt c a).coeff (-depthAt c lam a) = 0 at hs
  simpa only [h, zero_mul, zero_add] using hs

theorem translate_mem_cyclicSpan (c : k) (lam a f g : RatFunc k)
    (hg : g ∈ cyclicSpan (RationalDifferential.differentialOperator k lam a) f) :
    translate c g ∈ cyclicSpan
      (RationalDifferential.differentialOperator k (translate c lam) (translate c a))
      (translate c f) := by
  have hm := CyclicTransport.map_cyclicSpan (translate c).toLinearMap _ _
    (translate_differentialOperator c lam a) f
  change (cyclicSpan (RationalDifferential.differentialOperator k lam a) f).map
    (translate c).toLinearMap = cyclicSpan
      (RationalDifferential.differentialOperator k (translate c lam) (translate c a))
      (translate c f) at hm
  rw [← hm]
  exact Submodule.mem_map_of_mem hg

/-- Finite nonzero orbits force an integer root at each singular finite point. -/
theorem finite_orbit_has_integer_root (c : k) (lam a f : RatFunc k)
    (hr : 0 < depthAt c lam a) (hf : f ≠ 0)
    [FiniteDimensional k (cyclicSpan (RationalDifferential.differentialOperator k lam a) f)] :
    ∃ s : ℤ, indicialAt c lam a s = 0 ∧
      ∀ g ∈ cyclicSpan (RationalDifferential.differentialOperator k lam a) f,
        LaurentIndicial.SupportedFrom (expansionAt c g) s := by
  let _ : FiniteDimensional k
      (cyclicSpan (RationalDifferential.differentialOperator k (translate c lam)
        (translate c a)) (translate c f)) :=
    (cyclicSpan_finiteDimensional_iff_translate c lam a f).mp inferInstance
  have htf : translate c f ≠ 0 := by
    exact fun h => hf ((translate c).injective (by simpa using h))
  obtain ⟨s, hs, hb⟩ := RationalLocalOrbit.finite_orbit_has_integer_root
    (translate c lam) (translate c a) (translate c f) hr htf
  exact ⟨s, hs, fun g hg => hb (translate c g) (translate_mem_cyclicSpan c lam a f g hg)⟩

theorem infinite_of_no_integer_root (c : k) (lam a f : RatFunc k)
    (hr : 0 < depthAt c lam a) (hf : f ≠ 0)
    (hroot : ∀ s : ℤ, indicialAt c lam a s ≠ 0) :
    ¬ FiniteDimensional k (cyclicSpan (RationalDifferential.differentialOperator k lam a) f) := by
  intro hfin
  let _ := hfin
  obtain ⟨s, hs, _⟩ := finite_orbit_has_integer_root c lam a f hr hf
  exact hroot s hs

theorem orbit_order_bound_of_depth_zero (c : k) (lam a f g : RatFunc k)
    (hr : depthAt c lam a = 0)
    (hg : g ∈ cyclicSpan (RationalDifferential.differentialOperator k lam a) f) :
    LaurentIndicial.SupportedFrom (expansionAt c g) (expansionAt c f).order :=
  RationalLocalOrbit.orbit_order_bound_of_depth_zero (translate c lam) (translate c a)
    (translate c f) (translate c g) hr (translate_mem_cyclicSpan c lam a f g hg)

theorem finite_orbit_order_bound_of_integer_root [CharZero k]
    (c : k) (lam a f g : RatFunc k) (hr : 0 < depthAt c lam a)
    (hlam : (expansionAt c lam).coeff (1-depthAt c lam a) ≠ 0) (s₀ : ℤ)
    (hroot : indicialAt c lam a s₀ = 0)
    [FiniteDimensional k (cyclicSpan (RationalDifferential.differentialOperator k lam a) f)]
    (hg : g ∈ cyclicSpan (RationalDifferential.differentialOperator k lam a) f) :
    LaurentIndicial.SupportedFrom (expansionAt c g) s₀ := by
  let _ : FiniteDimensional k
      (cyclicSpan (RationalDifferential.differentialOperator k (translate c lam)
        (translate c a)) (translate c f)) :=
    (cyclicSpan_finiteDimensional_iff_translate c lam a f).mp inferInstance
  exact RationalLocalOrbit.finite_orbit_order_bound_of_integer_root
    (translate c lam) (translate c a) (translate c f) (translate c g)
    hr hlam s₀ hroot (translate_mem_cyclicSpan c lam a f g hg)

end
end Closure.RationalFinitePoint
