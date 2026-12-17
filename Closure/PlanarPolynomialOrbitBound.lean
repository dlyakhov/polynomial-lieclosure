module

public import Closure.RationalInfinityInput
public import Closure.RationalExecutablePrefix
public import Closure.RationalBoundDecision

@[expose] public section

/-!
# A finite orbit test when all iterates are polynomial

Only the local certificate at infinity is needed: the denominators of the
actual iterates are already one. The operator coefficients may be arbitrary
rational functions. No factorization, irreducible-place list, or invariance
of the entire polynomial ring is assumed.
-/
namespace Closure.PlanarPolynomialOrbitBound

open Closure.RationalInfinityInput (FractionData)
open Closure.CyclicOperators

inductive Result where
  | invalidInput
  | finiteOrbit
  | infiniteOrbit
  deriving Repr, DecidableEq

/-- Infinity bounds the dimension of a finite polynomial orbit by B+1;
therefore the first B+2 iterates decide dependence exactly. -/
def check (lam a f : FractionData) : Result :=
  match RationalInfinityInput.check lam a f with
  | .invalidInput => .invalidInput
  | .zeroOrbit => .finiteOrbit
  | .obstruction => .infiniteOrbit
  | .bound B =>
      if RationalExecutable.prefixIndependent lam a f (B+2) then .infiniteOrbit
      else .finiteOrbit

noncomputable section

local instance orbitRatFuncAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

/-- Polynomiality is required only for this particular orbit. -/
def PolynomialOrbit (T : Module.End ℚ (RatFunc ℚ)) (f : RatFunc ℚ) : Prop :=
  ∀ n : ℕ, ∃ p : Polynomial ℚ, algebraMap (Polynomial ℚ) (RatFunc ℚ) p = (T^n) f

/-- The polynomial images form a linear subspace, so polynomiality of all
iterates extends to their entire cyclic span. -/
theorem cyclicSpan_polynomial (T : Module.End ℚ (RatFunc ℚ)) (f : RatFunc ℚ)
    (hpoly : PolynomialOrbit T f) (g : RatFunc ℚ) (hg : g ∈ cyclicSpan T f) :
    ∃ p : Polynomial ℚ, algebraMap (Polynomial ℚ) (RatFunc ℚ) p = g := by
  have hle : cyclicSpan T f ≤
      LinearMap.range (RationalDifferential.polynomialEmbedding ℚ).toLinearMap := by
    rw [cyclicSpan_eq_span_powers]
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact hpoly n
  exact hle hg

/-- Consequently every element of the cyclic span has denominator one. -/
theorem cyclicSpan_denom_dvd_one (T : Module.End ℚ (RatFunc ℚ)) (f : RatFunc ℚ)
    (hpoly : PolynomialOrbit T f) (g : RatFunc ℚ) (hg : g ∈ cyclicSpan T f) :
    g.denom ∣ (1 : Polynomial ℚ) := by
  obtain ⟨p,rfl⟩ := cyclicSpan_polynomial T f hpoly g hg
  simp

/-- The accepted infinity certificate gives the whole dimension bound
once polynomiality of this orbit supplies its denominator bound. -/
theorem finiteDimensional_iff_prefix_dependent_of_bound (lam a f : FractionData)
    (hpoly : PolynomialOrbit
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value)
    (B : ℕ) (hB : RationalInfinityInput.check lam a f = .bound B) :
    FiniteDimensional ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) ↔
      ¬ LinearIndependent ℚ (fun i : Fin (B+2) =>
        (RationalDifferential.differentialOperator ℚ lam.value a.value ^ (i : ℕ)) f.value) := by
  have hc := RationalInfinityInput.check_eq_bound_certificate lam a f B hB
  apply RationalBoundDecision.finiteDimensional_iff_prefix_dependent_of_conditional_bounds
    _ _ (1 : Polynomial ℚ) one_ne_zero (B+1)
  · intro _ g hg
    exact cyclicSpan_denom_dvd_one _ _ hpoly g hg
  · intro hfin g hg hg0
    let := hfin
    have hd := hc.degree_bound _ _ _ _ g hg hg0
    simp only [Polynomial.natDegree_one,Int.natCast_zero,add_zero]
    omega

/-- Every positive return is sound, even for an orbit that is not polynomial. -/
theorem check_finite_sound (lam a f : FractionData)
    (hcheck : check lam a f = .finiteOrbit) :
    FiniteDimensional ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) := by
  cases hi : RationalInfinityInput.check lam a f with
  | invalidInput => simp [check,hi] at hcheck
  | zeroOrbit => exact RationalInfinityInput.check_eq_zeroOrbit_finite lam a f hi
  | obstruction => simp [check,hi] at hcheck
  | bound B =>
      have hdep : RationalExecutable.prefixIndependent lam a f (B+2) = false := by
        simpa [check,hi] using hcheck
      obtain ⟨hl,ha,hf,_hz,_hb⟩ := (RationalInfinityInput.check_eq_bound_iff lam a f B).mp hi
      have hn := (RationalExecutable.prefixIndependent_eq_false_iff lam a f
        ((FractionData.isValid_iff lam).mp hl) ((FractionData.isValid_iff a).mp ha)
        ((FractionData.isValid_iff f).mp hf) (B+2)).mp hdep
      apply (cyclicSpan_finiteDimensional_iff_not_linearIndependent _ _).mpr
      intro hli
      exact hn (hli.comp Fin.val Fin.val_injective)

/-- A negative return is sound provided the actual orbit is polynomial. -/
theorem check_infinite_sound (lam a f : FractionData)
    (hpoly : PolynomialOrbit
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value)
    (hcheck : check lam a f = .infiniteOrbit) :
    ¬ FiniteDimensional ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) := by
  cases hi : RationalInfinityInput.check lam a f with
  | invalidInput => simp [check,hi] at hcheck
  | zeroOrbit => simp [check,hi] at hcheck
  | obstruction => exact RationalInfinityInput.check_eq_obstruction_infinite lam a f hi
  | bound B =>
      have htrue : RationalExecutable.prefixIndependent lam a f (B+2) = true := by
        simpa [check,hi] using hcheck
      obtain ⟨hl,ha,hf,_hz,_hb⟩ := (RationalInfinityInput.check_eq_bound_iff lam a f B).mp hi
      have hli := (RationalExecutable.prefixIndependent_eq_true_iff lam a f
        ((FractionData.isValid_iff lam).mp hl) ((FractionData.isValid_iff a).mp ha)
        ((FractionData.isValid_iff f).mp hf) (B+2)).mp htrue
      intro hfin
      exact (finiteDimensional_iff_prefix_dependent_of_bound lam a f hpoly B hi).mp hfin hli

/-- Every valid input has one of the two mathematical outcomes. The proof
of its interpretation requires polynomiality only for the negative case. -/
theorem check_decisive (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) :
    check lam a f = .finiteOrbit ∨ check lam a f = .infiniteOrbit := by
  cases hi : RationalInfinityInput.check lam a f with
  | invalidInput =>
      exact False.elim ((RationalInfinityInput.check_eq_invalidInput_iff lam a f).mp hi
        ⟨hl,ha,hf⟩)
  | zeroOrbit => exact Or.inl (by simp [check,hi])
  | obstruction => exact Or.inr (by simp [check,hi])
  | bound B =>
      by_cases h : RationalExecutable.prefixIndependent lam a f (B+2) = true
      · exact Or.inr (by simp [check,hi,h])
      · exact Or.inl (by simp [check,hi,h])

/-- Complete finite checking of the polynomial-orbit class. -/
theorem check_infinite_iff (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid)
    (hpoly : PolynomialOrbit
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) :
    check lam a f = .infiniteOrbit ↔
      ¬ FiniteDimensional ℚ (cyclicSpan
        (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) := by
  constructor
  · exact check_infinite_sound lam a f hpoly
  · intro hinf
    rcases check_decisive lam a f hl ha hf with hfin | hinfinite
    · exact (hinf (check_finite_sound lam a f hfin)).elim
    · exact hinfinite

/-- Both outputs decide the actual finite-dimensionality question in the
polynomial-orbit class. -/
theorem check_finite_iff (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid)
    (hpoly : PolynomialOrbit
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) :
    check lam a f = .finiteOrbit ↔
      FiniteDimensional ℚ (cyclicSpan
        (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) := by
  constructor
  · exact check_finite_sound lam a f
  · intro hfin
    rcases check_decisive lam a f hl ha hf with hy | hn
    · exact hy
    · exact (check_infinite_sound lam a f hpoly hn hfin).elim

/-- The finite checker is equivalent to independence of the entire orbit,
without any irreducible polynomial or finite-place proof in its input. -/
theorem check_infinite_iff_linearIndependent (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid)
    (hpoly : PolynomialOrbit
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) :
    check lam a f = .infiniteOrbit ↔
      LinearIndependent ℚ (fun n : ℕ =>
        (RationalDifferential.differentialOperator ℚ lam.value a.value ^ n) f.value) :=
  (check_infinite_iff lam a f hl ha hf hpoly).trans
    (cyclicSpan_not_finiteDimensional_iff_linearIndependent _ _)

end
end Closure.PlanarPolynomialOrbitBound
