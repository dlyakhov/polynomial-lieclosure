module

public import Closure.RationalGlobalInputData

@[expose] public section

/-!
# Correctness of executable global bounds from certified finite support

The supplied place list is checked for completeness. The local bounds and the
infinity bound are computed from the actual input fractions. A successful
number reduces finite-dimensionality to dependence of one finite prefix.
This module does not implement factor discovery or executable matrix rank.
-/

namespace Closure.RationalGlobalInput

noncomputable section
local instance ratFuncRationalAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

open Polynomial Closure.CyclicOperators
open Closure.RationalInfinityInput (FractionData)
open Closure.RationalFiniteInput (Place)

theorem finiteBounds_cover (qs : List Place) (lam a f : FractionData)
    (hc : RationalInputCover.Covered qs (RationalInputSupport.denominator lam a f)) :
    ∀ r : ℚ[X], Irreducible r → r ∣ RationalInputSupport.denominator lam a f →
      ∃ e ∈ finiteBounds qs lam a f, Associated r e.1.polynomial := by
  intro r hr hd
  obtain ⟨q, hq, hrq⟩ := hc r hr hd
  refine ⟨(q, (RationalFiniteInput.poleBound q lam a f).getD 0), ?_, hrq⟩
  exact List.mem_map.mpr ⟨q, hq, rfl⟩

theorem finiteBounds_denom_bound (qs : List Place) (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) (hz : f.isZero = false)
    (hpass : finitePass qs lam a f = true)
    [FiniteDimensional ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value)]
    (g : RatFunc ℚ) (hg : g ∈ cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value)
    (e : Place × ℕ) (he : e ∈ finiteBounds qs lam a f) :
    multiplicity e.1.polynomial g.denom ≤ e.2 := by
  apply RationalFiniteInput.check_eq_bound_denom_bound e.1 lam a f e.2 _ g hg
  exact (RationalFiniteInput.check_eq_bound_iff e.1 lam a f e.2).mpr
    ⟨(FractionData.isValid_iff lam).mpr hl, (FractionData.isValid_iff a).mpr ha,
      (FractionData.isValid_iff f).mpr hf, hz,
      finiteBounds_local_bound qs lam a f hpass e he⟩

/-- Every finite nonzero orbit passes every supplied local test, including
places that are not factors of the input denominators. -/
theorem finitePass_of_finiteOrbit (qs : List Place) (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) (hf0 : f.value ≠ 0)
    [FiniteDimensional ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value)] :
    finitePass qs lam a f = true := by
  apply (finitePass_iff qs lam a f).mpr
  intro q _
  obtain ⟨B, hB⟩ := RationalFiniteInput.finiteOrbit_exists_bound q lam a f hl ha hf hf0
  obtain ⟨_, _, _, _, hb⟩ := (RationalFiniteInput.check_eq_bound_iff q lam a f B).mp hB
  exact Option.isSome_iff_exists.mpr ⟨B, hb⟩

theorem bound_exists_of_finiteOrbit (qs : List Place) (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) (hf0 : f.value ≠ 0)
    [FiniteDimensional ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value)] :
    ∃ N, bound qs lam a f = some N := by
  have hpass := finitePass_of_finiteOrbit qs lam a f hl ha hf hf0
  obtain ⟨Binf, hB⟩ := RationalInfinityDecision.finiteOrbit_exists_poleBound
    lam.value a.value f.value hf0
  refine ⟨assembledBound qs lam a f Binf,
    (bound_eq_some_iff qs lam a f _).mpr ⟨hpass, Binf, ?_, rfl⟩⟩
  rw [RationalInfinityInput.poleBound_eq_value lam a f hl ha hf]
  exact hB

/-- A failed local test is sound even before completeness of the place list
is checked. A valid nonzero finite orbit cannot fail any such test. -/
theorem bound_eq_none_infinite (qs : List Place) (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) (hf0 : f.value ≠ 0)
    (hb : bound qs lam a f = none) :
    ¬ FiniteDimensional ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) := by
  intro hfin
  let _ := hfin
  obtain ⟨N, hN⟩ := bound_exists_of_finiteOrbit qs lam a f hl ha hf hf0
  simp [hb] at hN

/-- The executable global result carries a genuine infinite-orbit conclusion. -/
theorem check_eq_obstruction_infinite (qs : List Place) (lam a f : FractionData)
    (hcheck : check qs lam a f = .obstruction) :
    ¬ FiniteDimensional ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) := by
  obtain ⟨hl, ha, hf, hz, _, hb⟩ := (check_eq_obstruction_iff qs lam a f).mp hcheck
  have hlv := (FractionData.isValid_iff lam).mp hl
  have hav := (FractionData.isValid_iff a).mp ha
  have hfv := (FractionData.isValid_iff f).mp hf
  have hf0 : f.value ≠ 0 := by
    intro heq
    have htrue := (FractionData.isZero_iff_value f hfv).mpr heq
    simp only [hz, Bool.false_eq_true] at htrue
  exact bound_eq_none_infinite qs lam a f hlv hav hfv hf0 hb

theorem check_eq_zeroOrbit_value_eq_zero (qs : List Place) (lam a f : FractionData)
    (hcheck : check qs lam a f = .zeroOrbit) : f.value = 0 := by
  obtain ⟨_, _, hf, hz⟩ := (check_eq_zeroOrbit_iff qs lam a f).mp hcheck
  exact (FractionData.isZero_iff_value f ((FractionData.isValid_iff f).mp hf)).mp hz

theorem check_eq_zeroOrbit_finite (qs : List Place) (lam a f : FractionData)
    (hcheck : check qs lam a f = .zeroOrbit) :
    FiniteDimensional ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) := by
  have hz := check_eq_zeroOrbit_value_eq_zero qs lam a f hcheck
  apply cyclicSpan_finiteDimensional_of_aeval_eq_zero _ _ (1 : ℚ[X]) one_ne_zero
  simp [hz]

/-- Incomplete coverage is a precise statement about the supplied raw
denominators, not an infinite-orbit certificate. -/
theorem check_eq_incompleteCover_not_covered (qs : List Place) (lam a f : FractionData)
    (hcheck : check qs lam a f = .incompleteCover) :
    ¬ RationalInputCover.Covered qs (RationalInputSupport.denominator lam a f) := by
  obtain ⟨hl, ha, hf, _, hc⟩ := (check_eq_incompleteCover_iff qs lam a f).mp hcheck
  have hp := RationalInputSupport.denominator_ne_zero lam a f
    ((FractionData.isValid_iff lam).mp hl) ((FractionData.isValid_iff a).mp ha)
    ((FractionData.isValid_iff f).mp hf)
  intro hcovered
  have htrue := RationalInputCover.covers_of_covered qs _ hp hcovered
  simp only [hc, Bool.false_eq_true] at htrue

/-- Every member of a finite cyclic space lies in the executable assembled
window. The window is not required to be invariant under the operator. -/
theorem check_eq_bound_cyclicSpan_le_window (qs : List Place) (lam a f : FractionData)
    (N : ℕ) (hcheck : check qs lam a f = .bound N)
    (hfin : FiniteDimensional ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value)) :
    cyclicSpan (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value ≤
      RationalWindows.rationalWindow
        (RationalListBound.denominator (finiteBounds qs lam a f)) N := by
  obtain ⟨hl, ha, hf, hz, hc, hb⟩ := (check_eq_bound_iff qs lam a f N).mp hcheck
  have hlv := (FractionData.isValid_iff lam).mp hl
  have hav := (FractionData.isValid_iff a).mp ha
  have hfv := (FractionData.isValid_iff f).mp hf
  obtain ⟨hpass, Binf, hB, hN⟩ := (bound_eq_some_iff qs lam a f N).mp hb
  have hinf := RationalInfinityDecision.poleBound_eq_some_certificate
    lam.value a.value f.value Binf (by
      rw [← RationalInfinityInput.poleBound_eq_value lam a f hlv hav hfv]
      exact hB)
  rw [← hN]
  apply RationalListBound.cyclicSpan_le_window_of_cover
    (finiteBounds qs lam a f) (RationalInputSupport.denominator lam a f)
    lam.value a.value f.value Binf
    (RationalInputSupport.supportedBy_of_mem_cyclicSpan lam a f)
    (finiteBounds_cover qs lam a f (RationalInputCover.covered_of_covers qs _ hc))
    _ hinf hfin
  intro hfin' g hg e he
  let _ := hfin'
  exact finiteBounds_denom_bound qs lam a f hlv hav hfv hz hpass g hg e he

/-- The returned natural number bounds the dimension whenever it is finite. -/
theorem check_eq_bound_finrank_le (qs : List Place) (lam a f : FractionData)
    (N : ℕ) (hcheck : check qs lam a f = .bound N)
    (hfin : FiniteDimensional ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value)) :
    Module.finrank ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) ≤ N := by
  let _ := RationalWindows.rationalWindow_finiteDimensional
    (RationalListBound.denominator (finiteBounds qs lam a f)) N
  exact (Submodule.finrank_mono
    (check_eq_bound_cyclicSpan_le_window qs lam a f N hcheck hfin)).trans
    (RationalWindows.rationalWindow_finrank_le _ _)

/-- The computed bound gives a necessary and sufficient finite-prefix test. -/
theorem finiteDimensional_iff_prefix_dependent_of_check (qs : List Place)
    (lam a f : FractionData) (N : ℕ) (hcheck : check qs lam a f = .bound N) :
    FiniteDimensional ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) ↔
      ¬ LinearIndependent ℚ (fun i : Fin (N + 1) =>
        (RationalDifferential.differentialOperator ℚ lam.value a.value ^ (i : ℕ)) f.value) :=
  BoundedOrbit.cyclicSpan_finiteDimensional_iff_prefix_dependent_of_dimension_bound _ _ _
    (check_eq_bound_finrank_le qs lam a f N hcheck)

theorem annihilator_iff_prefix_dependent_of_check (qs : List Place)
    (lam a f : FractionData) (N : ℕ) (hcheck : check qs lam a f = .bound N) :
    (∃ p : ℚ[X], p ≠ 0 ∧ Polynomial.aeval
      (RationalDifferential.differentialOperator ℚ lam.value a.value) p f.value = 0) ↔
      ¬ LinearIndependent ℚ (fun i : Fin (N + 1) =>
        (RationalDifferential.differentialOperator ℚ lam.value a.value ^ (i : ℕ)) f.value) :=
  (cyclicSpan_finiteDimensional_iff_exists_annihilating_polynomial _ _).symm.trans
    (finiteDimensional_iff_prefix_dependent_of_check qs lam a f N hcheck)

theorem powers_independent_iff_prefix_independent_of_check (qs : List Place)
    (lam a f : FractionData) (N : ℕ) (hcheck : check qs lam a f = .bound N) :
    LinearIndependent ℚ (fun n : ℕ =>
      (RationalDifferential.differentialOperator ℚ lam.value a.value ^ n) f.value) ↔
      LinearIndependent ℚ (fun i : Fin (N + 1) =>
        (RationalDifferential.differentialOperator ℚ lam.value a.value ^ (i : ℕ)) f.value) :=
  BoundedOrbit.cyclicOrbit_linearIndependent_iff_prefix_independent_of_dimension_bound _ _ _
    (check_eq_bound_finrank_le qs lam a f N hcheck)

/-- For a complete cover the checker never loses a finite orbit. -/
theorem finiteOrbit_check (qs : List Place) (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid)
    (hc : RationalInputCover.covers qs (RationalInputSupport.denominator lam a f) = true)
    [FiniteDimensional ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value)] :
    check qs lam a f = .zeroOrbit ∨ ∃ N, check qs lam a f = .bound N := by
  have hlb := (FractionData.isValid_iff lam).mpr hl
  have hab := (FractionData.isValid_iff a).mpr ha
  have hfb := (FractionData.isValid_iff f).mpr hf
  by_cases hf0 : f.value = 0
  · exact Or.inl ((check_eq_zeroOrbit_iff qs lam a f).mpr
      ⟨hlb, hab, hfb, (FractionData.isZero_iff_value f hf).mpr hf0⟩)
  · obtain ⟨N, hN⟩ := bound_exists_of_finiteOrbit qs lam a f hl ha hf hf0
    have hz : f.isZero = false := Bool.eq_false_iff.mpr
      (fun h => hf0 ((FractionData.isZero_iff_value f hf).mp h))
    exact Or.inr ⟨N, (check_eq_bound_iff qs lam a f N).mpr ⟨hlb, hab, hfb, hz, hc, hN⟩⟩

/-- A full criterion once the finite factor-support certificate is supplied
and verified. Only the finite linear-dependence predicate remains mathematical. -/
theorem finiteDimensional_iff_check_and_prefix (qs : List Place) (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid)
    (hc : RationalInputCover.covers qs (RationalInputSupport.denominator lam a f) = true) :
    FiniteDimensional ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) ↔
      check qs lam a f = .zeroOrbit ∨
        ∃ N, check qs lam a f = .bound N ∧
          ¬ LinearIndependent ℚ (fun i : Fin (N + 1) =>
            (RationalDifferential.differentialOperator ℚ lam.value a.value ^ (i : ℕ)) f.value) := by
  constructor
  · intro hfin
    let _ := hfin
    rcases finiteOrbit_check qs lam a f hl ha hf hc with hz | ⟨N, hN⟩
    · exact Or.inl hz
    · exact Or.inr ⟨N, hN,
        (finiteDimensional_iff_prefix_dependent_of_check qs lam a f N hN).mp hfin⟩
  · rintro (hz | ⟨N, hN, hdep⟩)
    · exact check_eq_zeroOrbit_finite qs lam a f hz
    · exact (finiteDimensional_iff_prefix_dependent_of_check qs lam a f N hN).mpr hdep

/-- Valid raw input always admits a finite place list that passes coverage.
This is a theorem of existence; the checker does not search for the factors. -/
theorem completeCover_exists (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) :
    ∃ qs : List Place,
      RationalInputCover.covers qs (RationalInputSupport.denominator lam a f) = true :=
  RationalInputCover.exists_cover _ (RationalInputSupport.denominator_ne_zero lam a f hl ha hf)

/-- A finite certificate formulation with no unverified completeness assumption:
every successful bound has already checked its supplied list. -/
theorem finiteDimensional_iff_exists_checked_prefix (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) :
    FiniteDimensional ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) ↔
      ∃ qs : List Place, check qs lam a f = .zeroOrbit ∨
        ∃ N, check qs lam a f = .bound N ∧
          ¬ LinearIndependent ℚ (fun i : Fin (N + 1) =>
            (RationalDifferential.differentialOperator ℚ lam.value a.value ^ (i : ℕ)) f.value) := by
  constructor
  · intro hfin
    obtain ⟨qs, hc⟩ := completeCover_exists lam a f hl ha hf
    exact ⟨qs, (finiteDimensional_iff_check_and_prefix qs lam a f hl ha hf hc).mp hfin⟩
  · rintro ⟨qs, hz | ⟨N, hN, hdep⟩⟩
    · exact check_eq_zeroOrbit_finite qs lam a f hz
    · exact (finiteDimensional_iff_prefix_dependent_of_check qs lam a f N hN).mpr hdep

theorem annihilator_iff_exists_checked_prefix (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) :
    (∃ p : ℚ[X], p ≠ 0 ∧ Polynomial.aeval
      (RationalDifferential.differentialOperator ℚ lam.value a.value) p f.value = 0) ↔
      ∃ qs : List Place, check qs lam a f = .zeroOrbit ∨
        ∃ N, check qs lam a f = .bound N ∧
          ¬ LinearIndependent ℚ (fun i : Fin (N + 1) =>
            (RationalDifferential.differentialOperator ℚ lam.value a.value ^ (i : ℕ)) f.value) :=
  (cyclicSpan_finiteDimensional_iff_exists_annihilating_polynomial _ _).symm.trans
    (finiteDimensional_iff_exists_checked_prefix lam a f hl ha hf)

end
end Closure.RationalGlobalInput
