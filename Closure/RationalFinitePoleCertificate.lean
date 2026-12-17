module

public import Closure.RationalPrimeOrderLocalOrbit

@[expose] public section

/-!
# Finite data certifying the pole bound at one irreducible polynomial

A certificate supplies one algebraic root of the irreducible polynomial and
one of two finite local conditions.  It contains no assumed bound on the
orbit.  The multiplicity estimate is derived from the actual rational
operator and from the proved scalar-extension and Laurent-order bridges.
-/

namespace Closure.RationalFinitePoleCertificate
noncomputable section
open Polynomial Closure.CyclicOperators Closure.RationalPrimeLocalOrbit
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharZero k]

/-- A root and either the regular branch or an integer indicial root. -/
structure Certificate (lam a f : RatFunc k) (q : k[X]) (B : ℕ) where
  root : K
  root_eq : Polynomial.aeval root q = 0
  local_bound :
    (depth q lam a = 0 ∧ multiplicity q f.denom ≤ B) ∨
    ∃ s : ℤ, 0 < depth q lam a ∧ indicialAtRoot root lam a s = 0 ∧ -(B : ℤ) ≤ s

/-- Soundness for every element of the original cyclic space over `k`. -/
theorem Certificate.denom_multiplicity_bound (lam a f : RatFunc k)
    (q : k[X]) (hq : Irreducible q) (B : ℕ)
    (cert : Certificate (K := K) lam a f q B)
    [FiniteDimensional k (cyclicSpan (RationalDifferential.differentialOperator k lam a) f)]
    (g : RatFunc k)
    (hg : g ∈ cyclicSpan (RationalDifferential.differentialOperator k lam a) f) :
    multiplicity q g.denom ≤ B := by
  rcases cert.local_bound with ⟨hr, hb⟩ | ⟨s, hr, hs, hb⟩
  · exact (denom_multiplicity_bound_of_depth_zero q hq cert.root cert.root_eq
      lam a f g hr hg).trans hb
  · exact denom_multiplicity_bound_of_integer_root q hq cert.root cert.root_eq
      lam a f g hr s hs B hb hg

/-- The regular certificate uses precisely the seed's denominator multiplicity. -/
def regular_certificate (lam a f : RatFunc k) (q : k[X]) (c : K)
    (hc : Polynomial.aeval c q = 0) (hr : depth q lam a = 0) :
    Certificate (K := K) lam a f q (multiplicity q f.denom) :=
  ⟨c, hc, Or.inl ⟨hr, le_rfl⟩⟩

/-- Positive integer roots are permitted: they yield pole bound zero. -/
def singular_certificate (lam a f : RatFunc k) (q : k[X]) (c : K)
    (hc : Polynomial.aeval c q = 0) (s : ℤ) (hr : 0 < depth q lam a)
    (hs : indicialAtRoot c lam a s = 0) :
    Certificate (K := K) lam a f q (-s).toNat :=
  ⟨c, hc, Or.inr ⟨s, hr, hs, by omega⟩⟩

/-- For a nonzero finite orbit, the local certificate exists at every
irreducible polynomial once a root is supplied. -/
theorem exists_certificate_of_finiteOrbit (lam a f : RatFunc k)
    (hf : f ≠ 0) (q : k[X]) (hq : Irreducible q) (c : K)
    (hc : Polynomial.aeval c q = 0)
    [FiniteDimensional k (cyclicSpan (RationalDifferential.differentialOperator k lam a) f)] :
    ∃ B : ℕ, Nonempty (Certificate (K := K) lam a f q B) := by
  by_cases hr : depth q lam a = 0
  · exact ⟨multiplicity q f.denom, ⟨regular_certificate lam a f q c hc hr⟩⟩
  · have hrpos : 0 < depth q lam a := lt_of_le_of_ne (depth_nonneg q lam a) (Ne.symm hr)
    obtain ⟨s, hs, _⟩ := finite_orbit_has_integer_root q hq c hc lam a f hrpos hf
    exact ⟨(-s).toNat, ⟨singular_certificate lam a f q c hc s hrpos hs⟩⟩

end
end Closure.RationalFinitePoleCertificate
