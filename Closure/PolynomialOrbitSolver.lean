module

public import Closure.PolynomialOrbitModel

@[expose] public section

/-!
# A total executable solver for polynomial scalar orbit closure

All stored denominators are proved to remain exactly one. The inverse map
is therefore the computable numerator projection, not a choice of a
polynomial preimage. The two public outcomes are exhaustive for every
finite list of polynomials; the caller supplies no denominator certificate.
-/

namespace Closure.PolynomialOrbitSolver

open Polynomial
open Closure.SingleOperator Closure.CyclicOperators
open Closure.RationalInfinityInput (FractionData)

/-- Execute the already certified rational solver with its automatic unit cover. -/
def rationalCheck (p a : ℚ[X]) (fs : List ℚ[X]) : RationalListClosure.Result :=
  RationalListClosure.check [] (polyFraction p) (polyFraction (negativeCoefficient a))
    (fs.map polyFraction)

theorem rationalCheck_decisive (p a : ℚ[X]) (fs : List ℚ[X]) :
    (∃ gs, rationalCheck p a fs = .finiteSpan gs) ∨
      (∃ f, rationalCheck p a fs = .infiniteOrbit f) :=
  RationalListClosure.check_decisive [] _ _ _ (polyFraction_ready p)
    (polyFraction_ready (negativeCoefficient a)) (polyFraction_readyList fs)

theorem rationalCheck_ne_invalidInput (p a : ℚ[X]) (fs : List ℚ[X]) :
    rationalCheck p a fs ≠ .invalidInput := by
  rcases rationalCheck_decisive p a fs with ⟨gs, hg⟩ | ⟨f, hf⟩ <;>
    simp_all

theorem rationalCheck_ne_incompleteCover (p a : ℚ[X]) (fs : List ℚ[X]) :
    rationalCheck p a fs ≠ .incompleteCover := by
  rcases rationalCheck_decisive p a fs with ⟨gs, hg⟩ | ⟨f, hf⟩ <;>
    simp_all

inductive Result where
  | finiteSpan (generators : List ℚ[X])
  | infiniteOrbit (witness : ℚ[X])

/-- The executable polynomial solver; rejected rational branches are impossible. -/
def check (p a : ℚ[X]) (fs : List ℚ[X]) : Result :=
  match h : rationalCheck p a fs with
  | .invalidInput => False.elim (rationalCheck_ne_invalidInput p a fs h)
  | .incompleteCover => False.elim (rationalCheck_ne_incompleteCover p a fs h)
  | .finiteSpan gs => .finiteSpan (gs.map FractionData.numerator)
  | .infiniteOrbit f => .infiniteOrbit f.numerator

/-- Unit denominators remain literal unit denominators in every stored iterate. -/
theorem iterateFixed_denominator_one (lam a f : FractionData)
    (hl : lam.denominator = 1) (ha : a.denominator = 1) (hf : f.denominator = 1)
    (n : ℕ) : (ExecutableRational.iterateFixed lam a f n).denominator = 1 := by
  unfold ExecutableRational.iterateFixed
  simp only [ExecutablePolynomial.pow_eq, ExecutableRational.fixedBase_eq, hl, ha, hf,
    one_mul, one_pow]
  unfold ExecutableRational.ofPolynomials
  split_ifs <;> simp [ExecutableRational.zero]

/-- The actual stored basis prefix can be decoded by numerator projection. -/
theorem basisData_denominator_one (lam a f : FractionData)
    (hl : lam.denominator = 1) (ha : a.denominator = 1) (hf : f.denominator = 1)
    (d : ℕ) : ∀ g ∈ (RationalMinimal.basisData lam a f d).toList, g.denominator = 1 := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp hg)
  change (RationalExecutable.orbitPrefix lam a f d ⟨i, hi⟩).denominator = 1
  rw [RationalExecutable.prefix_apply]
  exact iterateFixed_denominator_one lam a f hl ha hf i

/-- Concatenating the actual cyclic bases preserves the literal denominator. -/
theorem checkAux_finite_denominator_one (lam a : FractionData)
    (hl : lam.denominator = 1) (ha : a.denominator = 1)
    (fs gs : List FractionData) (hfs : ∀ f ∈ fs, f.denominator = 1)
    (h : RationalListClosure.checkAux [] lam a fs = .finiteSpan gs) :
    ∀ g ∈ gs, g.denominator = 1 := by
  induction fs generalizing gs with
  | nil =>
      simp only [RationalListClosure.checkAux, RationalListClosure.Result.finiteSpan.injEq] at h
      subst gs
      simp
  | cons f fs ih =>
      have hf := hfs f List.mem_cons_self
      have htail : ∀ g ∈ fs, g.denominator = 1 :=
        fun g hg => hfs g (List.mem_cons_of_mem f hg)
      cases hh : RationalMinimal.check [] lam a f with
      | invalidInput => simp [RationalListClosure.checkAux, hh] at h
      | incompleteCover => simp [RationalListClosure.checkAux, hh] at h
      | infiniteOrbit => simp [RationalListClosure.checkAux, hh] at h
      | finiteOrbit cs d =>
          cases ht : RationalListClosure.checkAux [] lam a fs with
          | invalidInput => simp [RationalListClosure.checkAux, hh, ht] at h
          | incompleteCover => simp [RationalListClosure.checkAux, hh, ht] at h
          | infiniteOrbit w => simp [RationalListClosure.checkAux, hh, ht] at h
          | finiteSpan ts =>
              simp only [RationalListClosure.checkAux, hh, ht,
                RationalListClosure.Result.finiteSpan.injEq] at h
              subst gs
              intro g hg
              rcases List.mem_append.mp hg with hg | hg
              · exact basisData_denominator_one lam a f hl ha hf d g hg
              · exact ih ts htail ht g hg

theorem rationalCheck_finite_denominator_one (p a : ℚ[X])
    (fs : List ℚ[X]) (gs : List FractionData)
    (h : rationalCheck p a fs = .finiteSpan gs) :
    ∀ g ∈ gs, g.denominator = 1 := by
  apply checkAux_finite_denominator_one _ _ (polyFraction_denominator p)
    (polyFraction_denominator (negativeCoefficient a)) (fs.map polyFraction) gs
  · intro f hf
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hf
    exact polyFraction_denominator g
  · exact RationalListClosure.check_finite_aux [] _ _ _ _ h

/-- The public finite answer is exactly the decoded rational answer. -/
theorem check_eq_finiteSpan_iff (p a : ℚ[X]) (fs gs : List ℚ[X]) :
    check p a fs = .finiteSpan gs ↔
      ∃ rs, rationalCheck p a fs = .finiteSpan rs ∧ rs.map FractionData.numerator = gs := by
  unfold check
  split
  · rename_i h
    exact False.elim (rationalCheck_ne_invalidInput p a fs h)
  · rename_i h
    exact False.elim (rationalCheck_ne_incompleteCover p a fs h)
  · rename_i rs h
    simp [h]
  · rename_i f h
    simp [h]

/-- The negative answer retains the actual numerator of the rational witness. -/
theorem check_eq_infiniteOrbit_iff (p a : ℚ[X]) (fs : List ℚ[X]) (f : ℚ[X]) :
    check p a fs = .infiniteOrbit f ↔
      ∃ r, rationalCheck p a fs = .infiniteOrbit r ∧ r.numerator = f := by
  unfold check
  split
  · rename_i h
    exact False.elim (rationalCheck_ne_invalidInput p a fs h)
  · rename_i h
    exact False.elim (rationalCheck_ne_incompleteCover p a fs h)
  · rename_i rs h
    simp [h]
  · rename_i r h
    simp [h]

@[simp] theorem check_nil (p a : ℚ[X]) : check p a [] = .finiteSpan [] := by
  apply (check_eq_finiteSpan_iff p a [] []).mpr
  refine ⟨[], ?_, rfl⟩
  unfold rationalCheck
  rw [RationalListClosure.check_eq_aux_of_valid [] _ _ _
    (polyFraction_ready p).1 (polyFraction_ready (negativeCoefficient a)).1]
  · rfl
  · simp

/-- A zero seed contributes the empty cyclic basis, for arbitrary coefficients. -/
theorem rationalCheck_single_zero (p a : ℚ[X]) :
    rationalCheck p a [0] = .finiteSpan [] := by
  have hg : RationalGlobalInput.check [] (polyFraction p)
      (polyFraction (negativeCoefficient a)) (polyFraction 0) = .zeroOrbit := by
    apply (RationalGlobalInput.check_eq_zeroOrbit_iff [] _ _ _).mpr
    exact ⟨(FractionData.isValid_iff _).mpr (polyFraction_ready p).1,
      (FractionData.isValid_iff _).mpr (polyFraction_ready (negativeCoefficient a)).1,
      (FractionData.isValid_iff _).mpr (polyFraction_ready 0).1,
      (FractionData.isZero_iff_numerator _).mpr rfl⟩
  have hm : RationalMinimal.check [] (polyFraction p)
      (polyFraction (negativeCoefficient a)) (polyFraction 0) = .finiteOrbit [1] 0 := by
    apply (RationalMinimal.check_eq_finiteOrbit_iff [] _ _ _ [1] 0).mpr
    constructor
    · simp only [RationalAnnihilator.check, hg]
    · rw [RationalAnnihilator.polynomialOfList_one, Polynomial.natDegree_one]
  unfold rationalCheck
  rw [RationalListClosure.check_eq_aux_of_valid [] _ _ _
    (polyFraction_ready p).1 (polyFraction_ready (negativeCoefficient a)).1
    (fun f hf => (polyFraction_readyList [0] f hf).1)]
  simp only [List.map_cons, List.map_nil, RationalListClosure.checkAux, hm]
  have hz : (RationalMinimal.basisData (polyFraction p)
      (polyFraction (negativeCoefficient a)) (polyFraction 0) 0).toList = [] := by simp
  rw [hz, List.nil_append]

@[simp] theorem check_single_zero (p a : ℚ[X]) : check p a [0] = .finiteSpan [] :=
  (check_eq_finiteSpan_iff p a [0] []).mpr ⟨[], rationalCheck_single_zero p a, rfl⟩

noncomputable section

local instance polynomialSolverRatFuncAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

/-- Exact executable inverse of a unit-denominator polynomial fraction. -/
theorem fraction_eq_polyFraction (f : FractionData) (hf : f.denominator = 1) :
    f = polyFraction f.numerator := by
  cases f
  simp only [polyFraction, ExecutablePolynomial.one_eq]
  simp_all

theorem listSpan_numerators_map (gs : List FractionData)
    (hgs : ∀ g ∈ gs, g.denominator = 1) :
    (listSpan (gs.map FractionData.numerator)).map coordinate =
      RationalListClosure.spanValues gs := by
  rw [listSpan_map_coordinate, List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id gs]
  apply List.map_congr_left
  intro g hg
  exact (fraction_eq_polyFraction g (hgs g hg)).symm

/-- The returned polynomials span precisely the entire polynomial orbit closure. -/
theorem check_finite_span (p a : ℚ[X]) (fs gs : List ℚ[X])
    (h : check p a fs = .finiteSpan gs) : listSpan gs = closure p a fs := by
  obtain ⟨rs, hr, rfl⟩ := (check_eq_finiteSpan_iff p a fs gs).mp h
  apply Submodule.map_injective_of_injective coordinate_injective
  rw [listSpan_numerators_map rs (rationalCheck_finite_denominator_one p a fs rs hr),
    closure_map_coordinate]
  exact (RationalListClosure.check_finite_sound [] _ _ _ _ hr).2

/-- Finite-dimensionality is inferred from the actual finite result. -/
theorem check_finite_finiteDimensional (p a : ℚ[X]) (fs gs : List ℚ[X])
    (h : check p a fs = .finiteSpan gs) : FiniteDimensional ℚ (closure p a fs) := by
  apply (SequentialTransport.map_finiteDimensional_iff coordinate coordinate_injective _).mpr
  rw [← check_finite_span p a fs gs h, listSpan_map_coordinate]
  exact RationalListClosure.spanValues_finiteDimensional _

/-- The polynomial spanning list length is a certified dimension upper bound. -/
theorem check_finite_finrank_le_length (p a : ℚ[X]) (fs gs : List ℚ[X])
    (h : check p a fs = .finiteSpan gs) :
    Module.finrank ℚ (closure p a fs) ≤ gs.length := by
  rw [← check_finite_span p a fs gs h,
    (Submodule.equivMapOfInjective coordinate coordinate_injective (listSpan gs)).finrank_eq,
    listSpan_map_coordinate]
  simpa only [List.length_map] using
    RationalListClosure.spanValues_finrank_le_length (gs.map polyFraction)

/-- The returned witness is an original input polynomial with independent powers. -/
theorem check_infinite_powers (p a : ℚ[X]) (fs : List ℚ[X]) (f : ℚ[X])
    (h : check p a fs = .infiniteOrbit f) :
    f ∈ fs ∧ LinearIndependent ℚ (fun n : ℕ => (action p a ^ n) f) := by
  obtain ⟨r, hr, rfl⟩ := (check_eq_infiniteOrbit_iff p a fs f).mp h
  obtain ⟨hm, hi⟩ := RationalListClosure.check_infinite_powers [] _ _ _ _ hr
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
  refine ⟨hg, ?_⟩
  apply (SequentialTransport.powers_linearIndependent_iff coordinate coordinate_injective
    (action p a) _ (coordinate_action p a) g).mpr
  simpa only [polyFraction_value] using hi

/-- A negative answer makes the generated polynomial scalar closure infinite. -/
theorem check_infinite_sound (p a : ℚ[X]) (fs : List ℚ[X]) (f : ℚ[X])
    (h : check p a fs = .infiniteOrbit f) :
    ¬ FiniteDimensional ℚ (closure p a fs) := by
  obtain ⟨hf, hi⟩ := check_infinite_powers p a fs f h
  intro hfin
  have : FiniteDimensional ℚ (orbitClosure (action p a) (listSpan fs)) := hfin
  apply (cyclicSpan_not_finiteDimensional_iff_linearIndependent (action p a) f).mpr hi
  exact Submodule.finiteDimensional_of_le
    (cyclicSpan_le_orbitClosure (action p a) (listSpan fs) (Submodule.subset_span hf))

/-- The solver has exactly two exhaustive mathematical outcomes on every input. -/
theorem check_decisive (p a : ℚ[X]) (fs : List ℚ[X]) :
    (∃ gs, check p a fs = .finiteSpan gs) ∨
      (∃ f, check p a fs = .infiniteOrbit f) := by
  cases h : check p a fs with
  | finiteSpan gs => exact Or.inl ⟨gs, rfl⟩
  | infiniteOrbit f => exact Or.inr ⟨f, rfl⟩

theorem exists_finiteSpan_iff_finiteDimensional (p a : ℚ[X]) (fs : List ℚ[X]) :
    (∃ gs, check p a fs = .finiteSpan gs) ↔ FiniteDimensional ℚ (closure p a fs) := by
  constructor
  · rintro ⟨gs, hg⟩
    exact check_finite_finiteDimensional p a fs gs hg
  · intro hf
    rcases check_decisive p a fs with h | ⟨f, h⟩
    · exact h
    · exact False.elim (check_infinite_sound p a fs f h hf)

theorem exists_infiniteOrbit_iff_not_finiteDimensional (p a : ℚ[X]) (fs : List ℚ[X]) :
    (∃ f, check p a fs = .infiniteOrbit f) ↔ ¬ FiniteDimensional ℚ (closure p a fs) := by
  constructor
  · rintro ⟨f, h⟩
    exact check_infinite_sound p a fs f h
  · intro hi
    rcases check_decisive p a fs with ⟨gs, h⟩ | h
    · exact False.elim (hi (check_finite_finiteDimensional p a fs gs h))
    · exact h

end
end Closure.PolynomialOrbitSolver
