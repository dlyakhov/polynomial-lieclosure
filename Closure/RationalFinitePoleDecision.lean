module

public import Closure.RationalFiniteIndicialDecision
public import Closure.RationalFinitePoleCertificate

@[expose] public section

/-!
# A finite-place pole bound determined from the rational input

The regular branch retains the seed's denominator multiplicity. At positive
depth, the exact integer-root test either produces the pole bound or excludes
every nonzero finite orbit. Its mathematical definition uses normalized
`RatFunc` data and is deliberately noncomputable at this representation layer.
-/

namespace Closure.RationalFinitePoleDecision

noncomputable section
local instance ratFuncRationalAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ
open Polynomial Closure.CyclicOperators Closure.RationalPrimeLocalOrbit
open Closure.RationalFiniteIndicialDecision

/-- The finite-place decision uses no supplied Laurent coefficients or roots. -/
def poleBound (q : ℚ[X]) (lam a f : RatFunc ℚ) : Option ℕ := by
  classical
  exact if depth q lam a = 0 then some (multiplicity q f.denom)
    else (findRoot q lam a (depth q lam a).toNat).map (fun s => (-s).toNat)

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Any returned natural bound constructs the previously checked pole
certificate at any algebraic root of the irreducible polynomial. -/
theorem poleBound_eq_some_certificate (q : ℚ[X]) (hq : Irreducible q) (hm : q.Monic)
    (c : K) (hc : Polynomial.aeval c q = 0) (lam a f : RatFunc ℚ)
    (B : ℕ) (hB : poleBound q lam a f = some B) :
    Nonempty (RationalFinitePoleCertificate.Certificate (K := K) lam a f q B) := by
  classical
  unfold poleBound at hB
  split_ifs at hB with hreg
  · have heq : multiplicity q f.denom = B := Option.some.inj hB
    subst B
    exact ⟨RationalFinitePoleCertificate.regular_certificate lam a f q c hc hreg⟩
  · have hpos : 0 < depth q lam a :=
      lt_of_le_of_ne (depth_nonneg q lam a) (Ne.symm hreg)
    have hcast : ((depth q lam a).toNat : ℤ) = depth q lam a :=
      Int.toNat_of_nonneg (depth_nonneg q lam a)
    have hnat : 0 < (depth q lam a).toNat := by omega
    obtain ⟨s, hs, heq⟩ := Option.map_eq_some_iff.mp hB
    have hroot := findRoot_eq_some_sound q hq hm c hc lam a
      (depth q lam a).toNat hnat hcast s hs
    subst B
    exact ⟨RationalFinitePoleCertificate.singular_certificate lam a f q c hc s hpos hroot⟩

/-- The `none` branch is a genuine infinite-orbit certificate for a nonzero seed. -/
theorem poleBound_eq_none_infinite (q : ℚ[X]) (hq : Irreducible q) (hm : q.Monic)
    (c : K) (hc : Polynomial.aeval c q = 0) (lam a f : RatFunc ℚ) (hf : f ≠ 0)
    (hbound : poleBound q lam a f = none) :
    ¬ FiniteDimensional ℚ (cyclicSpan (RationalDifferential.differentialOperator ℚ lam a) f) := by
  classical
  unfold poleBound at hbound
  split_ifs at hbound with hreg
  · have hpos : 0 < depth q lam a :=
      lt_of_le_of_ne (depth_nonneg q lam a) (Ne.symm hreg)
    have hcast : ((depth q lam a).toNat : ℤ) = depth q lam a :=
      Int.toNat_of_nonneg (depth_nonneg q lam a)
    have hnat : 0 < (depth q lam a).toNat := by omega
    have hnone : findRoot q lam a (depth q lam a).toNat = none :=
      Option.map_eq_none_iff.mp hbound
    have hnoroot := (findRoot_eq_none_iff q hq hm c hc lam a
      (depth q lam a).toNat hnat hcast).mp hnone
    apply infinite_of_no_integer_root q hq c hc lam a f hpos hf
    intro s hs
    exact hnoroot ⟨s, hs⟩

/-- A nonzero finite orbit always produces a pole bound from this fixed test. -/
theorem finiteOrbit_exists_some (q : ℚ[X]) (hq : Irreducible q) (hm : q.Monic)
    (c : K) (hc : Polynomial.aeval c q = 0) (lam a f : RatFunc ℚ) (hf : f ≠ 0)
    [FiniteDimensional ℚ (cyclicSpan (RationalDifferential.differentialOperator ℚ lam a) f)] :
    ∃ B : ℕ, poleBound q lam a f = some B := by
  cases hb : poleBound q lam a f with
  | none => exact False.elim (poleBound_eq_none_infinite q hq hm c hc lam a f hf hb inferInstance)
  | some B => exact ⟨B, rfl⟩

/-- The returned number bounds every denominator in any finite cyclic orbit. -/
theorem poleBound_eq_some_denom_bound (q : ℚ[X]) (hq : Irreducible q) (hm : q.Monic)
    (c : K) (hc : Polynomial.aeval c q = 0) (lam a f : RatFunc ℚ)
    (B : ℕ) (hB : poleBound q lam a f = some B)
    [FiniteDimensional ℚ (cyclicSpan (RationalDifferential.differentialOperator ℚ lam a) f)]
    (g : RatFunc ℚ)
    (hg : g ∈ cyclicSpan (RationalDifferential.differentialOperator ℚ lam a) f) :
    multiplicity q g.denom ≤ B := by
  obtain ⟨cert⟩ := poleBound_eq_some_certificate q hq hm c hc lam a f B hB
  exact cert.denom_multiplicity_bound lam a f q hq B g hg

end
end Closure.RationalFinitePoleDecision
