module

public import Closure.RationalListSpan
public import Closure.RationalOrbitCover

@[expose] public section

/-!
# Executable rational orbit closure of a finite spanning list

Each seed is checked by the Stage 21 cyclic solver. Finite answers contribute
their actual power bases, and the lists are concatenated without assuming
independence between different seeds. A negative answer retains a seed whose
cyclic orbit is infinite. All input denominators are checked before any seed
is evaluated, including denominators late in the list and the empty-list case.
-/

namespace Closure.RationalListClosure

open Closure.RationalInfinityInput (FractionData)
open Closure.RationalFiniteInput (Place)
open Closure.RationalOrbitCover
open Closure.CyclicOperators Closure.SingleOperator

inductive Result where
  | invalidInput
  | incompleteCover
  | finiteSpan (generators : List FractionData)
  | infiniteOrbit (witness : FractionData)

/-- Validate both operator coefficients and every seed before running a solver. -/
def inputsValid (lam a : FractionData) (fs : List FractionData) : Bool :=
  lam.isValid && a.isValid && fs.all FractionData.isValid

theorem inputsValid_iff (lam a : FractionData) (fs : List FractionData) :
    inputsValid lam a fs = true ↔
      lam.Valid ∧ a.Valid ∧ ∀ f ∈ fs, f.Valid := by
  simp only [inputsValid, Bool.and_eq_true, List.all_eq_true, FractionData.isValid_iff,
    and_assoc]

/-- Process the list in its supplied order, retaining every computed cyclic basis. -/
def checkAux (qs : List Place) (lam a : FractionData) : List FractionData → Result
  | [] => .finiteSpan []
  | f :: fs =>
      match RationalMinimal.check qs lam a f with
      | .invalidInput => .invalidInput
      | .incompleteCover => .incompleteCover
      | .infiniteOrbit => .infiniteOrbit f
      | .finiteOrbit _ d =>
          match checkAux qs lam a fs with
          | .invalidInput => .invalidInput
          | .incompleteCover => .incompleteCover
          | .infiniteOrbit w => .infiniteOrbit w
          | .finiteSpan gs => .finiteSpan ((RationalMinimal.basisData lam a f d).toList ++ gs)

/-- The public solver gives invalid denominators precedence over all other outcomes. -/
def check (qs : List Place) (lam a : FractionData) (fs : List FractionData) : Result :=
  if inputsValid lam a fs = true then checkAux qs lam a fs else .invalidInput

theorem check_eq_aux_of_valid (qs : List Place) (lam a : FractionData)
    (fs : List FractionData) (hl : lam.Valid) (ha : a.Valid)
    (hfs : ∀ f ∈ fs, f.Valid) : check qs lam a fs = checkAux qs lam a fs := by
  simp only [check, (inputsValid_iff lam a fs).mpr ⟨hl, ha, hfs⟩, ite_true]

theorem check_invalid_of_not_valid (qs : List Place) (lam a : FractionData)
    (fs : List FractionData) (h : ¬ (lam.Valid ∧ a.Valid ∧ ∀ f ∈ fs, f.Valid)) :
    check qs lam a fs = .invalidInput := by
  have hn : inputsValid lam a fs ≠ true := fun ht => h ((inputsValid_iff lam a fs).mp ht)
  simp [check, hn]

/-- The cyclic subroutines cannot reject valid data as malformed. -/
theorem checkAux_ne_invalid_of_valid (qs : List Place) (lam a : FractionData)
    (fs : List FractionData) (hl : lam.Valid) (ha : a.Valid)
    (hfs : ∀ f ∈ fs, f.Valid) : checkAux qs lam a fs ≠ .invalidInput := by
  induction fs with
  | nil => simp [checkAux]
  | cons f fs ih =>
      have hf := hfs f List.mem_cons_self
      have htail : ∀ g ∈ fs, g.Valid := fun g hg => hfs g (List.mem_cons_of_mem f hg)
      cases hh : RationalMinimal.check qs lam a f with
      | invalidInput =>
          exact False.elim ((RationalMinimal.check_eq_invalidInput_iff qs lam a f).mp hh
            ⟨hl, ha, hf⟩)
      | incompleteCover => simp [checkAux, hh]
      | infiniteOrbit => simp [checkAux, hh]
      | finiteOrbit cs d =>
          cases ht : checkAux qs lam a fs with
          | invalidInput => exact False.elim (ih htail ht)
          | incompleteCover => simp [checkAux, hh, ht]
          | infiniteOrbit w => simp [checkAux, hh, ht]
          | finiteSpan gs => simp [checkAux, hh, ht]

/-- Invalid input means exactly that some supplied denominator is zero,
regardless of its position or of any earlier infinite-orbit witness. -/
theorem check_eq_invalidInput_iff (qs : List Place) (lam a : FractionData)
    (fs : List FractionData) : check qs lam a fs = .invalidInput ↔
      ¬ (lam.Valid ∧ a.Valid ∧ ∀ f ∈ fs, f.Valid) := by
  constructor
  · intro h hv
    obtain ⟨hl, ha, hfs⟩ := hv
    rw [check_eq_aux_of_valid qs lam a fs hl ha hfs] at h
    exact checkAux_ne_invalid_of_valid qs lam a fs hl ha hfs h
  · exact check_invalid_of_not_valid qs lam a fs

theorem check_finite_aux (qs : List Place) (lam a : FractionData)
    (fs gs : List FractionData) (h : check qs lam a fs = .finiteSpan gs) :
    checkAux qs lam a fs = .finiteSpan gs := by
  unfold check at h
  split_ifs at h with hv
  exact h

theorem check_infinite_aux (qs : List Place) (lam a : FractionData)
    (fs : List FractionData) (w : FractionData)
    (h : check qs lam a fs = .infiniteOrbit w) :
    checkAux qs lam a fs = .infiniteOrbit w := by
  unfold check at h
  split_ifs at h with hv
  exact h

/-- A negative auxiliary answer identifies a member of the original seed list. -/
theorem checkAux_infinite_witness (qs : List Place) (lam a : FractionData)
    (fs : List FractionData) (w : FractionData)
    (h : checkAux qs lam a fs = .infiniteOrbit w) :
    w ∈ fs ∧ RationalMinimal.check qs lam a w = .infiniteOrbit := by
  induction fs generalizing w with
  | nil => simp [checkAux] at h
  | cons f fs ih =>
      cases hh : RationalMinimal.check qs lam a f with
      | invalidInput => simp [checkAux, hh] at h
      | incompleteCover => simp [checkAux, hh] at h
      | infiniteOrbit =>
          simp only [checkAux, hh, Result.infiniteOrbit.injEq] at h
          subst w
          exact ⟨List.mem_cons_self, hh⟩
      | finiteOrbit cs d =>
          cases ht : checkAux qs lam a fs with
          | invalidInput => simp [checkAux, hh, ht] at h
          | incompleteCover => simp [checkAux, hh, ht] at h
          | finiteSpan gs => simp [checkAux, hh, ht] at h
          | infiniteOrbit u =>
              simp only [checkAux, hh, ht, Result.infiniteOrbit.injEq] at h
              subst w
              obtain ⟨hu, hinf⟩ := ih u ht
              exact ⟨List.mem_cons_of_mem f hu, hinf⟩

theorem check_infinite_witness (qs : List Place) (lam a : FractionData)
    (fs : List FractionData) (w : FractionData)
    (h : check qs lam a fs = .infiniteOrbit w) :
    w ∈ fs ∧ RationalMinimal.check qs lam a w = .infiniteOrbit :=
  checkAux_infinite_witness qs lam a fs w (check_infinite_aux qs lam a fs w h)

/-- With ready input data, the auxiliary solver always gives a mathematical answer. -/
theorem checkAux_decisive (qs : List Place) (lam a : FractionData)
    (fs : List FractionData) (hl : Ready qs lam) (ha : Ready qs a)
    (hfs : ReadyList qs fs) :
    (∃ gs, checkAux qs lam a fs = .finiteSpan gs) ∨
      (∃ w, checkAux qs lam a fs = .infiniteOrbit w) := by
  induction fs with
  | nil => exact Or.inl ⟨[], rfl⟩
  | cons f fs ih =>
      have hf := hfs f List.mem_cons_self
      have htail : ReadyList qs fs := fun g hg => hfs g (List.mem_cons_of_mem f hg)
      rcases RationalMinimal.check_decisive_of_valid_cover qs lam a f hl.1 ha.1 hf.1
        (ready_input_covers qs lam a f hl ha hf) with ⟨cs, d, hh⟩ | hh
      · rcases ih htail with ⟨gs, hg⟩ | ⟨w, hw⟩
        · exact Or.inl ⟨(RationalMinimal.basisData lam a f d).toList ++ gs, by
            simp only [checkAux, hh, hg]⟩
        · exact Or.inr ⟨w, by simp only [checkAux, hh, hw]⟩
      · exact Or.inr ⟨f, by simp only [checkAux, hh]⟩

theorem check_decisive (qs : List Place) (lam a : FractionData)
    (fs : List FractionData) (hl : Ready qs lam) (ha : Ready qs a)
    (hfs : ReadyList qs fs) :
    (∃ gs, check qs lam a fs = .finiteSpan gs) ∨
      (∃ w, check qs lam a fs = .infiniteOrbit w) := by
  rw [check_eq_aux_of_valid qs lam a fs hl.1 ha.1 (fun f hf => (hfs f hf).1)]
  exact checkAux_decisive qs lam a fs hl ha hfs

/-- Every finite auxiliary answer preserves the same external denominator cover. -/
theorem checkAux_finite_ready (qs : List Place) (lam a : FractionData)
    (fs gs : List FractionData) (hl : Ready qs lam) (ha : Ready qs a)
    (hfs : ReadyList qs fs) (h : checkAux qs lam a fs = .finiteSpan gs) :
    ReadyList qs gs := by
  induction fs generalizing gs with
  | nil =>
      simp only [checkAux, Result.finiteSpan.injEq] at h
      subst gs
      exact ReadyList.nil qs
  | cons f fs ih =>
      have hf := hfs f List.mem_cons_self
      have htail : ReadyList qs fs := fun g hg => hfs g (List.mem_cons_of_mem f hg)
      cases hh : RationalMinimal.check qs lam a f with
      | invalidInput => simp [checkAux, hh] at h
      | incompleteCover => simp [checkAux, hh] at h
      | infiniteOrbit => simp [checkAux, hh] at h
      | finiteOrbit cs d =>
          cases ht : checkAux qs lam a fs with
          | invalidInput => simp [checkAux, hh, ht] at h
          | incompleteCover => simp [checkAux, hh, ht] at h
          | infiniteOrbit w => simp [checkAux, hh, ht] at h
          | finiteSpan ts =>
              simp only [checkAux, hh, ht, Result.finiteSpan.injEq] at h
              subst gs
              exact (Ready.basisData_list hl ha hf d).append (ih ts htail ht)

theorem check_finite_ready (qs : List Place) (lam a : FractionData)
    (fs gs : List FractionData) (hl : Ready qs lam) (ha : Ready qs a)
    (hfs : ReadyList qs fs) (h : check qs lam a fs = .finiteSpan gs) :
    ReadyList qs gs :=
  checkAux_finite_ready qs lam a fs gs hl ha hfs (check_finite_aux qs lam a fs gs h)

noncomputable section

local instance listClosureRatFuncAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

/-- The concatenated output spans exactly the full single-operator closure. -/
theorem checkAux_finite_sound (qs : List Place) (lam a : FractionData)
    (fs gs : List FractionData) (h : checkAux qs lam a fs = .finiteSpan gs) :
    (∀ g ∈ gs, g.Valid) ∧ spanValues gs =
      orbitClosure (RationalDifferential.differentialOperator ℚ lam.value a.value)
        (spanValues fs) := by
  induction fs generalizing gs with
  | nil =>
      simp only [checkAux, Result.finiteSpan.injEq] at h
      subst gs
      exact ⟨by simp, by simp⟩
  | cons f fs ih =>
      cases hh : RationalMinimal.check qs lam a f with
      | invalidInput => simp [checkAux, hh] at h
      | incompleteCover => simp [checkAux, hh] at h
      | infiniteOrbit => simp [checkAux, hh] at h
      | finiteOrbit cs d =>
          cases ht : checkAux qs lam a fs with
          | invalidInput => simp [checkAux, hh, ht] at h
          | incompleteCover => simp [checkAux, hh, ht] at h
          | infiniteOrbit w => simp [checkAux, hh, ht] at h
          | finiteSpan ts =>
              simp only [checkAux, hh, ht, Result.finiteSpan.injEq] at h
              subst gs
              obtain ⟨hvalid, hspan⟩ := ih ts ht
              constructor
              · intro g hg
                rcases List.mem_append.mp hg with hg | hg
                · exact basisData_list_valid qs lam a f cs d hh g hg
                · exact hvalid g hg
              · rw [spanValues_append, spanValues_basisData qs lam a f cs d hh,
                  hspan, spanValues_cons, orbitClosure_sup]
                rfl

theorem check_finite_sound (qs : List Place) (lam a : FractionData)
    (fs gs : List FractionData) (h : check qs lam a fs = .finiteSpan gs) :
    (∀ g ∈ gs, g.Valid) ∧ spanValues gs =
      orbitClosure (RationalDifferential.differentialOperator ℚ lam.value a.value)
        (spanValues fs) :=
  checkAux_finite_sound qs lam a fs gs (check_finite_aux qs lam a fs gs h)

/-- The retained witness has independent powers, without extra caller hypotheses. -/
theorem check_infinite_powers (qs : List Place) (lam a : FractionData)
    (fs : List FractionData) (w : FractionData)
    (h : check qs lam a fs = .infiniteOrbit w) :
    w ∈ fs ∧ LinearIndependent ℚ (fun n : ℕ =>
      (RationalDifferential.differentialOperator ℚ lam.value a.value ^ n) w.value) := by
  obtain ⟨hw, hi⟩ := check_infinite_witness qs lam a fs w h
  exact ⟨hw, (cyclicSpan_not_finiteDimensional_iff_linearIndependent _ _).mp
    (RationalMinimal.infiniteOrbit_sound qs lam a w hi)⟩

/-- An infinite cyclic witness inside the input proves infinitude of the whole closure. -/
theorem check_infinite_sound (qs : List Place) (lam a : FractionData)
    (fs : List FractionData) (w : FractionData)
    (h : check qs lam a fs = .infiniteOrbit w) :
    ¬ FiniteDimensional ℚ
      (orbitClosure (RationalDifferential.differentialOperator ℚ lam.value a.value)
        (spanValues fs)) := by
  obtain ⟨hw, hi⟩ := check_infinite_witness qs lam a fs w h
  intro hfin
  let := hfin
  exact RationalMinimal.infiniteOrbit_sound qs lam a w hi
    (Submodule.finiteDimensional_of_le
      (cyclicSpan_le_orbitClosure _ _ (value_mem_spanValues fs w hw)))

theorem check_finite_finiteDimensional (qs : List Place) (lam a : FractionData)
    (fs gs : List FractionData) (h : check qs lam a fs = .finiteSpan gs) :
    FiniteDimensional ℚ
      (orbitClosure (RationalDifferential.differentialOperator ℚ lam.value a.value)
        (spanValues fs)) := by
  rw [← (check_finite_sound qs lam a fs gs h).2]
  exact spanValues_finiteDimensional gs

/-- Exact finite-dimensionality decision under valid data and a complete external cover. -/
theorem exists_finiteSpan_iff_finiteDimensional (qs : List Place) (lam a : FractionData)
    (fs : List FractionData) (hl : Ready qs lam) (ha : Ready qs a)
    (hfs : ReadyList qs fs) :
    (∃ gs, check qs lam a fs = .finiteSpan gs) ↔
      FiniteDimensional ℚ
        (orbitClosure (RationalDifferential.differentialOperator ℚ lam.value a.value)
          (spanValues fs)) := by
  constructor
  · rintro ⟨gs, hg⟩
    exact check_finite_finiteDimensional qs lam a fs gs hg
  · intro hfin
    rcases check_decisive qs lam a fs hl ha hfs with hf | ⟨w, hw⟩
    · exact hf
    · exact False.elim (check_infinite_sound qs lam a fs w hw hfin)

theorem exists_infiniteOrbit_iff_not_finiteDimensional
    (qs : List Place) (lam a : FractionData) (fs : List FractionData)
    (hl : Ready qs lam) (ha : Ready qs a) (hfs : ReadyList qs fs) :
    (∃ w, check qs lam a fs = .infiniteOrbit w) ↔
      ¬ FiniteDimensional ℚ
        (orbitClosure (RationalDifferential.differentialOperator ℚ lam.value a.value)
          (spanValues fs)) := by
  constructor
  · rintro ⟨w, hw⟩
    exact check_infinite_sound qs lam a fs w hw
  · intro hinf
    rcases check_decisive qs lam a fs hl ha hfs with ⟨gs, hg⟩ | hi
    · exact False.elim (hinf (check_finite_finiteDimensional qs lam a fs gs hg))
    · exact hi

end
end Closure.RationalListClosure
