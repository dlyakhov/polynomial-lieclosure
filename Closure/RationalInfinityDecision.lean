module

public import Closure.RationalInfinityIndicial
public import Closure.RationalScalarIntegerRoot
public import Closure.RationalInfinityCertificateExistence

@[expose] public section

/-!
# A specified finite arithmetic test at infinity

The scalar root routine is executable.  The wrapper on Mathlib's abstract
`RatFunc` is a noncomputable specification because extracting normalized
rational numerator and denominator data is noncomputable in that interface.
Every returned bound is a genuine local certificate; failure rules out a
nonzero finite orbit.
-/

namespace Closure.RationalInfinityDecision

noncomputable section

-- Fix the coefficient algebra used by the generic rational operator.
local instance ratFuncRationalAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ
open Closure.RationalInfinity Closure.RationalInfinityIndicial
open Closure.CyclicOperators

/-- The regular degree bound, or the bound from the unique integer indicial root. -/
def poleBound (lam a f : RatFunc ℚ) : Option ℕ := by
  classical
  exact if depthAtInfinity lam a = 0 then some f.intDegree.toNat else
    (RationalScalarIntegerRoot.find (alpha lam a) (beta lam a)).map
      (fun s => (-s).toNat)

/-- The returned bound has the exact certificate used by the global theorem. -/
theorem poleBound_eq_some_certificate (lam a f : RatFunc ℚ) (B : ℕ)
    (hB : poleBound lam a f = some B) :
    RationalInfinityCertificate.Certificate lam a f B := by
  classical
  by_cases hr : depthAtInfinity lam a = 0
  · have heq : f.intDegree.toNat = B := Option.some.inj (by simpa [poleBound, hr] using hB)
    subst B
    exact RationalInfinityCertificate.regular_certificate lam a f hr
  · have hmap : (RationalScalarIntegerRoot.find (alpha lam a) (beta lam a)).map
        (fun s => (-s).toNat) = some B := by simpa [poleBound, hr] using hB
    obtain ⟨s, hs, heq⟩ := Option.map_eq_some_iff.mp hmap
    subst B
    have hroot : indicialAtInfinity lam a s = 0 := by
      simpa only [indicialAtInfinity_eq, RationalScalarIntegerRoot.IntegerRoot] using
        RationalScalarIntegerRoot.find_eq_some_sound (alpha lam a) (beta lam a) s hs
    have hpos : 0 < depthAtInfinity lam a := lt_of_le_of_ne
      (RationalInfinityCertificate.depthAtInfinity_nonneg lam a) (Ne.symm hr)
    exact RationalInfinityCertificate.singular_certificate lam a f s hpos
      (RationalInfinityCertificate.principal_ne_zero_of_integer_root lam a hpos s hroot) hroot

/-- The finite test succeeds exactly when some local infinity certificate exists. -/
theorem poleBound_isSome_iff_certificate (lam a f : RatFunc ℚ) :
    (poleBound lam a f).isSome = true ↔
      ∃ B : ℕ, RationalInfinityCertificate.Certificate lam a f B := by
  classical
  constructor
  · intro h
    obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp h
    exact ⟨B, poleBound_eq_some_certificate lam a f B hB⟩
  · rintro ⟨B, hB⟩
    by_cases hr : depthAtInfinity lam a = 0
    · simp [poleBound, hr]
    · simp only [poleBound, hr, ite_false, Option.isSome_map]
      rcases hB with ⟨hzero, _⟩ | ⟨s, _, _, hs, _⟩
      · exact (hr hzero).elim
      · apply (RationalScalarIntegerRoot.find_isSome_iff (alpha lam a) (beta lam a)).mpr
        refine ⟨s, ?_⟩
        simpa only [indicialAtInfinity_eq, RationalScalarIntegerRoot.IntegerRoot] using hs

/-- Rejection is a proved obstruction, not a failed search for a relation. -/
theorem poleBound_eq_none_infinite (lam a f : RatFunc ℚ) (hf : f ≠ 0)
    (hnone : poleBound lam a f = none) :
    ¬ FiniteDimensional ℚ
      (cyclicSpan (RationalDifferential.differentialOperator ℚ lam a) f) := by
  intro hfin
  let _ := hfin
  have hcert := RationalInfinityCertificate.exists_certificate_of_finiteOrbit lam a f hf
  have hsome := (poleBound_isSome_iff_certificate lam a f).mpr hcert
  simp [hnone] at hsome

/-- Every nonzero finite orbit passes the finite infinity test. -/
theorem finiteOrbit_poleBound_isSome (lam a f : RatFunc ℚ) (hf : f ≠ 0)
    [FiniteDimensional ℚ
      (cyclicSpan (RationalDifferential.differentialOperator ℚ lam a) f)] :
    (poleBound lam a f).isSome = true :=
  (poleBound_isSome_iff_certificate lam a f).mpr
    (RationalInfinityCertificate.exists_certificate_of_finiteOrbit lam a f hf)

theorem finiteOrbit_exists_poleBound (lam a f : RatFunc ℚ) (hf : f ≠ 0)
    [FiniteDimensional ℚ
      (cyclicSpan (RationalDifferential.differentialOperator ℚ lam a) f)] :
    ∃ B : ℕ, poleBound lam a f = some B :=
  Option.isSome_iff_exists.mp (finiteOrbit_poleBound_isSome lam a f hf)

end
end Closure.RationalInfinityDecision
