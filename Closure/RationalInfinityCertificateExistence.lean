module

public import Closure.RationalInfinityCertificate
public import Closure.LaurentFiniteOrbitBound

@[expose] public section

/-!
# Necessity of the local certificate at infinity

Every nonzero finite rational orbit admits the certificate used for its degree
bound. Thus the certificate is forced by finite-dimensionality rather than an
extra structural assumption. This existence theorem does not implement a
computable search for integer roots.
-/

namespace Closure.RationalInfinityCertificate

noncomputable section
open Closure.CyclicOperators Closure.RationalInfinity

variable {k : Type*} [Field k]

theorem depthAtInfinity_nonneg (lam a : RatFunc k) :
    0 ≤ depthAtInfinity lam a :=
  LaurentIndicial.singularityDepth_nonneg
    (RationalLaurent.expansion k (infinityLambda k lam))
    (RationalLaurent.expansion k (inversion k a))

/-- At a singular infinity an indicial root forces a nonzero derivative
principal coefficient. -/
theorem principal_ne_zero_of_integer_root (lam a : RatFunc k)
    (hr : 0 < depthAtInfinity lam a) (s : ℤ) (hs : indicialAtInfinity lam a s = 0) :
    (RationalLaurent.expansion k (infinityLambda k lam)).coeff
      (1-depthAtInfinity lam a) ≠ 0 := by
  have hn := LaurentIndicial.indicial_coefficients_not_both_zero
    (RationalLaurent.expansion k (infinityLambda k lam))
    (RationalLaurent.expansion k (inversion k a)) hr
  change (RationalLaurent.expansion k (infinityLambda k lam)).coeff
      (1-depthAtInfinity lam a) ≠ 0 ∨
    (RationalLaurent.expansion k (inversion k a)).coeff (-depthAtInfinity lam a) ≠ 0 at hn
  intro h
  have ha := hn.resolve_left (not_not.mpr h)
  apply ha
  change (RationalLaurent.expansion k (infinityLambda k lam)).coeff
      (1-depthAtInfinity lam a) * (s : k) +
    (RationalLaurent.expansion k (inversion k a)).coeff (-depthAtInfinity lam a) = 0 at hs
  simpa only [h, zero_mul, zero_add] using hs

/-- Every finite nonzero rational orbit has a local certificate at infinity.
The zero seed is handled independently in the global decision theorem. -/
theorem exists_certificate_of_finiteOrbit [CharZero k] (lam a f : RatFunc k) (hf : f ≠ 0)
    [FiniteDimensional k (cyclicSpan (RationalDifferential.differentialOperator k lam a) f)] :
    ∃ B : ℕ, Certificate lam a f B := by
  by_cases hr : depthAtInfinity lam a = 0
  · exact ⟨f.intDegree.toNat, regular_certificate lam a f hr⟩
  · have hpos : 0 < depthAtInfinity lam a := lt_of_le_of_ne
      (depthAtInfinity_nonneg lam a) (Ne.symm hr)
    obtain ⟨s, hs⟩ := finite_orbit_has_integer_root_at_infinity lam a f hpos hf
    exact ⟨(-s).toNat, singular_certificate lam a f s hpos
      (principal_ne_zero_of_integer_root lam a hpos s hs) hs⟩

end
end Closure.RationalInfinityCertificate
