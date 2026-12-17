module

public import Closure.RationalListClosure
public import Closure.SequentialOrbitAlternative

@[expose] public section

/-!
# Executable successive rational orbit closures

The list is processed from right to left, matching `sequenceClosure`: its
first index acts outermost. A finite result is a spanning list, with no
claim of independence or of a dimension equal to its length. A negative
answer records an operator index and a seed from an intermediate closure.
No commutator assumption is used for the successive-closure contract.
-/

namespace Closure.RationalSequentialClosure

open Closure.RationalInfinityInput (FractionData)
open Closure.RationalFiniteInput (Place)
open Closure.RationalOrbitCover (Ready ReadyList)
open Closure.RationalListClosure (spanValues)

/-- Executable coefficient data for one rational differential operator. -/
structure OperatorData where
  lam : FractionData
  a : FractionData

/-- A finite list is only asserted to span. The negative branch identifies
the operator and the intermediate rational function with an infinite orbit. -/
inductive Result (ι : Type*) where
  | invalidInput
  | incompleteCover
  | finiteSpan (generators : List FractionData)
  | infiniteOrbit (index : ι) (witness : FractionData)

/-- Attach the current operator index to a one-operator negative answer. -/
def fromListResult {ι : Type*} (i : ι) : RationalListClosure.Result → Result ι
  | .invalidInput => .invalidInput
  | .incompleteCover => .incompleteCover
  | .finiteSpan gs => .finiteSpan gs
  | .infiniteOrbit f => .infiniteOrbit i f

/-- Successive closures, with the tail computed first. -/
def checkAux {ι : Type*} (qs : List Place) (O : ι → OperatorData) :
    List ι → List FractionData → Result ι
  | [], fs => .finiteSpan fs
  | i :: is, fs =>
      match checkAux qs O is fs with
      | .invalidInput => .invalidInput
      | .incompleteCover => .incompleteCover
      | .infiniteOrbit j f => .infiniteOrbit j f
      | .finiteSpan gs =>
          fromListResult i (RationalListClosure.check qs (O i).lam (O i).a gs)

/-- Validate every listed operator and every original seed, including when
there are no operators or a zero seed would otherwise bypass later checks. -/
def inputsValid {ι : Type*} (O : ι → OperatorData)
    (is : List ι) (fs : List FractionData) : Bool :=
  is.all (fun i => (O i).lam.isValid && (O i).a.isValid) &&
    fs.all FractionData.isValid

def check {ι : Type*} (qs : List Place) (O : ι → OperatorData)
    (is : List ι) (fs : List FractionData) : Result ι :=
  if inputsValid O is fs then checkAux qs O is fs else .invalidInput

theorem inputsValid_eq_true_iff {ι : Type*} (O : ι → OperatorData)
    (is : List ι) (fs : List FractionData) :
    inputsValid O is fs = true ↔
      (∀ i ∈ is, (O i).lam.Valid ∧ (O i).a.Valid) ∧
      (∀ f ∈ fs, f.Valid) := by
  simp only [inputsValid, Bool.and_eq_true, List.all_eq_true,
    FractionData.isValid_iff]

theorem check_eq_invalidInput_of_invalid {ι : Type*}
    (qs : List Place) (O : ι → OperatorData) (is : List ι) (fs : List FractionData)
    (h : ¬ ((∀ i ∈ is, (O i).lam.Valid ∧ (O i).a.Valid) ∧
      (∀ f ∈ fs, f.Valid))) : check qs O is fs = .invalidInput := by
  have hv : inputsValid O is fs ≠ true := fun hv =>
    h ((inputsValid_eq_true_iff O is fs).mp hv)
  simp [check, hv]

theorem fromListResult_eq_finiteSpan_iff {ι : Type*} (i : ι)
    (r : RationalListClosure.Result) (gs : List FractionData) :
    fromListResult i r = .finiteSpan gs ↔ r = .finiteSpan gs := by
  cases r <;> simp [fromListResult]

theorem fromListResult_eq_invalidInput_iff {ι : Type*} (i : ι)
    (r : RationalListClosure.Result) :
    fromListResult i r = .invalidInput ↔ r = .invalidInput := by
  cases r <;> simp [fromListResult]

theorem fromListResult_eq_infiniteOrbit_iff {ι : Type*} (i j : ι)
    (r : RationalListClosure.Result) (f : FractionData) :
    fromListResult i r = .infiniteOrbit j f ↔ i = j ∧ r = .infiniteOrbit f := by
  cases r <;> simp [fromListResult]

noncomputable section

local instance sequentialRatFuncAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

open Closure.SingleOperator Closure.CyclicOperators Closure.SequentialOperators

/-- The mathematical operator represented by the stored coefficients. -/
def OperatorData.value (o : OperatorData) : Module.End ℚ (RatFunc ℚ) :=
  RationalDifferential.differentialOperator ℚ o.lam.value o.a.value

theorem checkAux_finite_sound {ι : Type*} (qs : List Place) (O : ι → OperatorData)
    (is : List ι) (fs gs : List FractionData) (hfs : ∀ f ∈ fs, f.Valid)
    (h : checkAux qs O is fs = .finiteSpan gs) :
    (∀ g ∈ gs, g.Valid) ∧
      spanValues gs = sequenceClosure (fun i => (O i).value) is (spanValues fs) := by
  induction is generalizing gs with
  | nil =>
      simp only [checkAux, Result.finiteSpan.injEq] at h
      subst gs
      exact ⟨hfs, rfl⟩
  | cons i is ih =>
      cases ht : checkAux qs O is fs with
      | invalidInput => simp [checkAux, ht] at h
      | incompleteCover => simp [checkAux, ht] at h
      | infiniteOrbit j f => simp [checkAux, ht] at h
      | finiteSpan hs =>
          have hl : RationalListClosure.check qs (O i).lam (O i).a hs = .finiteSpan gs :=
            (fromListResult_eq_finiteSpan_iff i _ gs).mp (by simpa [checkAux, ht] using h)
          obtain ⟨hvalid, heq⟩ := RationalListClosure.check_finite_sound qs (O i).lam (O i).a hs gs hl
          exact ⟨hvalid, by
            rw [sequenceClosure_cons, ← (ih hs ht).2]
            exact heq⟩

/-- A positive answer gives the exact successive closure and valid fractions.
No cover or commutator hypothesis is required from the caller. -/
theorem check_finite_sound {ι : Type*} (qs : List Place) (O : ι → OperatorData)
    (is : List ι) (fs gs : List FractionData)
    (h : check qs O is fs = .finiteSpan gs) :
    (∀ g ∈ gs, g.Valid) ∧
      spanValues gs = sequenceClosure (fun i => (O i).value) is (spanValues fs) := by
  unfold check at h
  split at h
  · rename_i hv
    exact checkAux_finite_sound qs O is fs gs ((inputsValid_eq_true_iff O is fs).mp hv).2 h
  · cases h

theorem check_finite_finiteDimensional {ι : Type*}
    (qs : List Place) (O : ι → OperatorData) (is : List ι) (fs gs : List FractionData)
    (h : check qs O is fs = .finiteSpan gs) :
    FiniteDimensional ℚ (sequenceClosure (fun i => (O i).value) is (spanValues fs)) := by
  rw [← (check_finite_sound qs O is fs gs h).2]
  exact RationalListClosure.spanValues_finiteDimensional gs

/-- Valid original coefficients and seeds cannot become invalid during the
successive construction, even when the supplied cover is incomplete. -/
theorem checkAux_ne_invalidInput_of_valid {ι : Type*}
    (qs : List Place) (O : ι → OperatorData) (is : List ι) (fs : List FractionData)
    (hO : ∀ i ∈ is, (O i).lam.Valid ∧ (O i).a.Valid)
    (hfs : ∀ f ∈ fs, f.Valid) : checkAux qs O is fs ≠ .invalidInput := by
  induction is with
  | nil => simp [checkAux]
  | cons i is ih =>
      intro h
      have htail : ∀ j ∈ is, (O j).lam.Valid ∧ (O j).a.Valid :=
        fun j hj => hO j (List.mem_cons_of_mem i hj)
      cases ht : checkAux qs O is fs with
      | invalidInput => exact ih htail ht
      | incompleteCover => simp [checkAux, ht] at h
      | infiniteOrbit j f => simp [checkAux, ht] at h
      | finiteSpan hs =>
          have hl : RationalListClosure.check qs (O i).lam (O i).a hs = .invalidInput :=
            (fromListResult_eq_invalidInput_iff i _).mp (by simpa [checkAux, ht] using h)
          exact (RationalListClosure.check_eq_invalidInput_iff qs (O i).lam (O i).a hs).mp hl
            ⟨(hO i List.mem_cons_self).1, (hO i List.mem_cons_self).2,
              (checkAux_finite_sound qs O is fs hs hfs ht).1⟩

/-- The public invalid branch is exactly invalidity of the used operator
coefficients or of an original seed, including the no-operator case. -/
theorem check_eq_invalidInput_iff {ι : Type*}
    (qs : List Place) (O : ι → OperatorData) (is : List ι) (fs : List FractionData) :
    check qs O is fs = .invalidInput ↔
      ¬ ((∀ i ∈ is, (O i).lam.Valid ∧ (O i).a.Valid) ∧
        (∀ f ∈ fs, f.Valid)) := by
  constructor
  · intro h hv
    have hb : inputsValid O is fs = true := (inputsValid_eq_true_iff O is fs).mpr hv
    have ha : checkAux qs O is fs = .invalidInput := by simpa [check, hb] using h
    exact checkAux_ne_invalidInput_of_valid qs O is fs hv.1 hv.2 ha
  · exact check_eq_invalidInput_of_invalid qs O is fs

theorem checkAux_finite_ready {ι : Type*} (qs : List Place) (O : ι → OperatorData)
    (is : List ι) (fs gs : List FractionData)
    (hO : ∀ i ∈ is, Ready qs (O i).lam ∧ Ready qs (O i).a)
    (hfs : ReadyList qs fs) (h : checkAux qs O is fs = .finiteSpan gs) :
    ReadyList qs gs := by
  induction is generalizing gs with
  | nil =>
      simp only [checkAux, Result.finiteSpan.injEq] at h
      subst gs
      exact hfs
  | cons i is ih =>
      cases ht : checkAux qs O is fs with
      | invalidInput => simp [checkAux, ht] at h
      | incompleteCover => simp [checkAux, ht] at h
      | infiniteOrbit j f => simp [checkAux, ht] at h
      | finiteSpan hs =>
          have hl : RationalListClosure.check qs (O i).lam (O i).a hs = .finiteSpan gs :=
            (fromListResult_eq_finiteSpan_iff i _ gs).mp (by simpa [checkAux, ht] using h)
          have hhs := ih hs (fun j hj => hO j (List.mem_cons_of_mem i hj)) ht
          exact RationalListClosure.check_finite_ready qs (O i).lam (O i).a hs gs
            (hO i (List.mem_cons_self)).1 (hO i (List.mem_cons_self)).2 hhs hl

theorem check_finite_ready {ι : Type*} (qs : List Place) (O : ι → OperatorData)
    (is : List ι) (fs gs : List FractionData)
    (hO : ∀ i ∈ is, Ready qs (O i).lam ∧ Ready qs (O i).a)
    (hfs : ReadyList qs fs) (h : check qs O is fs = .finiteSpan gs) :
    ReadyList qs gs := by
  unfold check at h
  split at h
  · exact checkAux_finite_ready qs O is fs gs hO hfs h
  · cases h

/-- The reported witness belongs to a finite intermediate input and its full
power orbit is independent. The decomposition records the stage exactly. -/
theorem checkAux_infinite_witness {ι : Type*}
    (qs : List Place) (O : ι → OperatorData) (is : List ι)
    (fs : List FractionData) (i : ι) (f : FractionData)
    (hfs : ∀ f ∈ fs, f.Valid) (h : checkAux qs O is fs = .infiniteOrbit i f) :
    ∃ outer inner : List ι, is = outer ++ (i :: inner) ∧
      FiniteDimensional ℚ (sequenceClosure (fun j => (O j).value) inner (spanValues fs)) ∧
      f.value ∈ sequenceClosure (fun j => (O j).value) inner (spanValues fs) ∧
      LinearIndependent ℚ (fun n : ℕ => ((O i).value ^ n) f.value) := by
  induction is with
  | nil => simp [checkAux] at h
  | cons j is ih =>
      cases ht : checkAux qs O is fs with
      | invalidInput => simp [checkAux, ht] at h
      | incompleteCover => simp [checkAux, ht] at h
      | infiniteOrbit k w =>
          have heq : Result.infiniteOrbit k w = Result.infiniteOrbit i f := by
            simpa [checkAux, ht] using h
          cases heq
          obtain ⟨outer, inner, heq, hfin, hmem, hli⟩ := ih ht
          refine ⟨j :: outer, inner, ?_, hfin, hmem, hli⟩
          simpa only [List.cons_append] using congrArg (List.cons j) heq
      | finiteSpan hs =>
          have hl := (fromListResult_eq_infiniteOrbit_iff j i
            (RationalListClosure.check qs (O j).lam (O j).a hs) f).mp
              (by simpa [checkAux, ht] using h)
          obtain ⟨rfl, hl⟩ := hl
          obtain ⟨hmem, hinf⟩ :=
            RationalListClosure.check_infinite_witness qs (O j).lam (O j).a hs f hl
          have hspan := (checkAux_finite_sound qs O is fs hs hfs ht).2
          refine ⟨[], is, rfl, ?_, ?_, ?_⟩
          · rw [← hspan]
            exact RationalListClosure.spanValues_finiteDimensional hs
          · rw [← hspan]
            exact RationalListClosure.value_mem_spanValues hs f hmem
          · exact (cyclicSpan_not_finiteDimensional_iff_linearIndependent (O j).value f.value).mp
              (RationalMinimal.infiniteOrbit_sound qs (O j).lam (O j).a f hinf)

theorem check_infinite_witness {ι : Type*}
    (qs : List Place) (O : ι → OperatorData) (is : List ι)
    (fs : List FractionData) (i : ι) (f : FractionData)
    (h : check qs O is fs = .infiniteOrbit i f) :
    ∃ outer inner : List ι, is = outer ++ (i :: inner) ∧
      FiniteDimensional ℚ (sequenceClosure (fun j => (O j).value) inner (spanValues fs)) ∧
      f.value ∈ sequenceClosure (fun j => (O j).value) inner (spanValues fs) ∧
      LinearIndependent ℚ (fun n : ℕ => ((O i).value ^ n) f.value) := by
  unfold check at h
  split at h
  · rename_i hv
    exact checkAux_infinite_witness qs O is fs i f ((inputsValid_eq_true_iff O is fs).mp hv).2 h
  · cases h

theorem check_infinite_sound {ι : Type*}
    (qs : List Place) (O : ι → OperatorData) (is : List ι)
    (fs : List FractionData) (i : ι) (f : FractionData)
    (h : check qs O is fs = .infiniteOrbit i f) :
    ¬ FiniteDimensional ℚ (sequenceClosure (fun j => (O j).value) is (spanValues fs)) := by
  obtain ⟨outer, inner, his, _, hmem, hli⟩ := check_infinite_witness qs O is fs i f h
  rw [his]
  exact not_finiteDimensional_of_intermediate_independent_orbit
    (fun j => (O j).value) (spanValues fs) outer inner i f.value hmem hli

theorem checkAux_decisive {ι : Type*} (qs : List Place) (O : ι → OperatorData)
    (is : List ι) (fs : List FractionData)
    (hO : ∀ i ∈ is, Ready qs (O i).lam ∧ Ready qs (O i).a)
    (hfs : ReadyList qs fs) :
    (∃ gs, checkAux qs O is fs = .finiteSpan gs) ∨
      (∃ i f, checkAux qs O is fs = .infiniteOrbit i f) := by
  induction is with
  | nil => exact Or.inl ⟨fs, rfl⟩
  | cons i is ih =>
      have htail : ∀ j ∈ is, Ready qs (O j).lam ∧ Ready qs (O j).a :=
        fun j hj => hO j (List.mem_cons_of_mem i hj)
      rcases ih htail with ⟨hs, ht⟩ | ⟨j, f, ht⟩
      · have hhs := checkAux_finite_ready qs O is fs hs htail hfs ht
        rcases RationalListClosure.check_decisive qs (O i).lam (O i).a hs
          (hO i List.mem_cons_self).1 (hO i List.mem_cons_self).2 hhs with
          ⟨gs, hg⟩ | ⟨f, hf⟩
        · exact Or.inl ⟨gs, by simp [checkAux, ht, hg, fromListResult]⟩
        · exact Or.inr ⟨i, f, by simp [checkAux, ht, hf, fromListResult]⟩
      · exact Or.inr ⟨j, f, by simp [checkAux, ht]⟩

/-- Shared support coverage persists through all generated lists, so no
diagnostic branch is possible on ready input. -/
theorem check_decisive {ι : Type*} (qs : List Place) (O : ι → OperatorData)
    (is : List ι) (fs : List FractionData)
    (hO : ∀ i ∈ is, Ready qs (O i).lam ∧ Ready qs (O i).a)
    (hfs : ReadyList qs fs) :
    (∃ gs, check qs O is fs = .finiteSpan gs) ∨
      (∃ i f, check qs O is fs = .infiniteOrbit i f) := by
  have hv : inputsValid O is fs = true := (inputsValid_eq_true_iff O is fs).mpr
    ⟨fun i hi => ⟨(hO i hi).1.1, (hO i hi).2.1⟩, fun f hf => (hfs f hf).1⟩
  simpa only [check, hv, ite_true] using checkAux_decisive qs O is fs hO hfs

theorem exists_finiteSpan_iff_finiteDimensional {ι : Type*}
    (qs : List Place) (O : ι → OperatorData) (is : List ι) (fs : List FractionData)
    (hO : ∀ i ∈ is, Ready qs (O i).lam ∧ Ready qs (O i).a)
    (hfs : ReadyList qs fs) :
    (∃ gs, check qs O is fs = .finiteSpan gs) ↔
      FiniteDimensional ℚ (sequenceClosure (fun i => (O i).value) is (spanValues fs)) := by
  constructor
  · rintro ⟨gs, h⟩
    exact check_finite_finiteDimensional qs O is fs gs h
  · intro hfin
    rcases check_decisive qs O is fs hO hfs with h | ⟨i, f, h⟩
    · exact h
    · exact False.elim (check_infinite_sound qs O is fs i f h hfin)

theorem exists_infiniteOrbit_iff_not_finiteDimensional {ι : Type*}
    (qs : List Place) (O : ι → OperatorData) (is : List ι) (fs : List FractionData)
    (hO : ∀ i ∈ is, Ready qs (O i).lam ∧ Ready qs (O i).a)
    (hfs : ReadyList qs fs) :
    (∃ i f, check qs O is fs = .infiniteOrbit i f) ↔
      ¬ FiniteDimensional ℚ (sequenceClosure (fun i => (O i).value) is (spanValues fs)) := by
  constructor
  · rintro ⟨i, f, h⟩
    exact check_infinite_sound qs O is fs i f h
  · intro hinf
    rcases check_decisive qs O is fs hO hfs with ⟨gs, h⟩ | h
    · exact False.elim (hinf (check_finite_finiteDimensional qs O is fs gs h))
    · exact h

/-- Every finite valid operator/seed input admits one shared finite certified
support. The list is existential; this does not implement factor discovery. -/
theorem exists_ready_cover {ι : Type*}
    (O : ι → OperatorData) (is : List ι) (fs : List FractionData)
    (hO : ∀ i ∈ is, (O i).lam.Valid ∧ (O i).a.Valid)
    (hfs : ∀ f ∈ fs, f.Valid) :
    ∃ qs : List Place,
      (∀ i ∈ is, Ready qs (O i).lam ∧ Ready qs (O i).a) ∧ ReadyList qs fs := by
  let all : List FractionData := fs ++ is.flatMap (fun i => [(O i).lam, (O i).a])
  have hv : ∀ f ∈ all, f.Valid := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hfs f hf
    · obtain ⟨i, hi, hf⟩ := List.mem_flatMap.mp hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (hO i hi).1
      · exact (hO i hi).2
  obtain ⟨qs, hqs⟩ := RationalOrbitCover.exists_readyList all hv
  refine ⟨qs, ?_, ?_⟩
  · intro i hi
    constructor
    · exact hqs (O i).lam (List.mem_append.mpr (Or.inr
        (List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_self⟩)))
    · exact hqs (O i).a (List.mem_append.mpr (Or.inr
        (List.mem_flatMap.mpr ⟨i, hi, by simp⟩)))
  · intro f hf
    exact hqs f (List.mem_append.mpr (Or.inl hf))

/-- A decisive externally certified cover exists for every finite valid input. -/
theorem exists_decisive_cover {ι : Type*}
    (O : ι → OperatorData) (is : List ι) (fs : List FractionData)
    (hO : ∀ i ∈ is, (O i).lam.Valid ∧ (O i).a.Valid)
    (hfs : ∀ f ∈ fs, f.Valid) :
    ∃ qs : List Place,
      (∃ gs, check qs O is fs = .finiteSpan gs) ∨
        (∃ i f, check qs O is fs = .infiniteOrbit i f) := by
  obtain ⟨qs, hO', hfs'⟩ := exists_ready_cover O is fs hO hfs
  exact ⟨qs, check_decisive qs O is fs hO' hfs'⟩

end
end Closure.RationalSequentialClosure
