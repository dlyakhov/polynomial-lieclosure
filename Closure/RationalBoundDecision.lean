module

public import Closure.RationalOrbitWindows
public import Closure.BoundedOrbitDecision

@[expose] public section

/-!
# The finite rational-orbit test once denominator and degree bounds are proved

This is the explicit interface between the local/global pole argument and
finite linear algebra. Both conditional bounds are visible hypotheses here;
this module does not claim to construct them for arbitrary coefficients.
The candidate rational window is not assumed to be invariant.
-/

namespace Closure.RationalBoundDecision

noncomputable section

open Closure.CyclicOperators Closure.RationalWindows

variable {k : Type*} [Field k]

theorem cyclicSpan_le_window_of_denom_degree_bounds
    (T : Module.End k (RatFunc k)) (f : RatFunc k) (D : Polynomial k)
    (hD : D ≠ 0) (N : ℕ)
    (hden : ∀ r ∈ cyclicSpan T f, r.denom ∣ D)
    (hdeg : ∀ r ∈ cyclicSpan T f, r ≠ 0 →
      r.intDegree + (D.natDegree : ℤ) < (N : ℤ)) :
    cyclicSpan T f ≤ rationalWindow D N := by
  intro r hr
  apply (mem_rationalWindow_iff_denom_degree D hD N r).mpr
  by_cases hr0 : r = 0
  · exact Or.inl hr0
  · exact Or.inr ⟨hden r hr,hdeg r hr hr0⟩

/-- These two bounds are needed only in the finite case. -/
theorem finrank_le_of_conditional_denom_degree_bounds
    (T : Module.End k (RatFunc k)) (f : RatFunc k) (D : Polynomial k)
    (hD : D ≠ 0) (N : ℕ)
    (hden : FiniteDimensional k (cyclicSpan T f) → ∀ r ∈ cyclicSpan T f, r.denom ∣ D)
    (hdeg : FiniteDimensional k (cyclicSpan T f) → ∀ r ∈ cyclicSpan T f, r ≠ 0 →
      r.intDegree + (D.natDegree : ℤ) < (N : ℤ))
    (hfin : FiniteDimensional k (cyclicSpan T f)) :
    Module.finrank k (cyclicSpan T f) ≤ N := by
  let _ := rationalWindow_finiteDimensional D N
  calc
    Module.finrank k (cyclicSpan T f) ≤ Module.finrank k (rationalWindow D N) :=
      Submodule.finrank_mono (cyclicSpan_le_window_of_denom_degree_bounds
        T f D hD N (hden hfin) (hdeg hfin))
    _ ≤ N := rationalWindow_finrank_le D N

/-- The input bound reduces the decision to exactly `N+1` rational functions. -/
theorem finiteDimensional_iff_prefix_dependent_of_conditional_bounds
    (T : Module.End k (RatFunc k)) (f : RatFunc k) (D : Polynomial k)
    (hD : D ≠ 0) (N : ℕ)
    (hden : FiniteDimensional k (cyclicSpan T f) → ∀ r ∈ cyclicSpan T f, r.denom ∣ D)
    (hdeg : FiniteDimensional k (cyclicSpan T f) → ∀ r ∈ cyclicSpan T f, r ≠ 0 →
      r.intDegree + (D.natDegree : ℤ) < (N : ℤ)) :
    FiniteDimensional k (cyclicSpan T f) ↔
      ¬ LinearIndependent k (fun i : Fin (N+1) => (T ^ (i : ℕ)) f) :=
  BoundedOrbit.cyclicSpan_finiteDimensional_iff_prefix_dependent_of_dimension_bound T f N
    (finrank_le_of_conditional_denom_degree_bounds T f D hD N hden hdeg)

theorem annihilator_iff_prefix_dependent_of_conditional_bounds
    (T : Module.End k (RatFunc k)) (f : RatFunc k) (D : Polynomial k)
    (hD : D ≠ 0) (N : ℕ)
    (hden : FiniteDimensional k (cyclicSpan T f) → ∀ r ∈ cyclicSpan T f, r.denom ∣ D)
    (hdeg : FiniteDimensional k (cyclicSpan T f) → ∀ r ∈ cyclicSpan T f, r ≠ 0 →
      r.intDegree + (D.natDegree : ℤ) < (N : ℤ)) :
    (∃ p : Polynomial k, p ≠ 0 ∧ Polynomial.aeval T p f = 0) ↔
      ¬ LinearIndependent k (fun i : Fin (N+1) => (T ^ (i : ℕ)) f) :=
  BoundedOrbit.exists_annihilating_polynomial_iff_prefix_dependent_of_dimension_bound T f N
    (finrank_le_of_conditional_denom_degree_bounds T f D hD N hden hdeg)

theorem powers_independent_iff_prefix_independent_of_conditional_bounds
    (T : Module.End k (RatFunc k)) (f : RatFunc k) (D : Polynomial k)
    (hD : D ≠ 0) (N : ℕ)
    (hden : FiniteDimensional k (cyclicSpan T f) → ∀ r ∈ cyclicSpan T f, r.denom ∣ D)
    (hdeg : FiniteDimensional k (cyclicSpan T f) → ∀ r ∈ cyclicSpan T f, r ≠ 0 →
      r.intDegree + (D.natDegree : ℤ) < (N : ℤ)) :
    LinearIndependent k (fun n : ℕ => (T^n) f) ↔
      LinearIndependent k (fun i : Fin (N+1) => (T ^ (i : ℕ)) f) :=
  BoundedOrbit.cyclicOrbit_linearIndependent_iff_prefix_independent_of_dimension_bound T f N
    (finrank_le_of_conditional_denom_degree_bounds T f D hD N hden hdeg)

end
end Closure.RationalBoundDecision
