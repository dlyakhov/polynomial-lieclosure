module

public import Closure.RationalOrbitBasis

@[expose] public section

/-!
# Linear spans of finite lists of rational fraction data

The lists need not be independent or free of repetitions. Their semantic
span is the interface used between successive finite orbit computations.
-/

namespace Closure.RationalListClosure

open Closure.RationalInfinityInput (FractionData)
open Closure.CyclicOperators Closure.SingleOperator

noncomputable section

local instance listSpanRatFuncAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

/-- The rational linear span of the values represented by a finite list. -/
def spanValues : List FractionData → Submodule ℚ (RatFunc ℚ)
  | [] => ⊥
  | f :: fs => Submodule.span ℚ ({f.value} : Set (RatFunc ℚ)) ⊔ spanValues fs

@[simp] theorem spanValues_nil : spanValues [] = ⊥ := rfl

@[simp] theorem spanValues_cons (f : FractionData) (fs : List FractionData) :
    spanValues (f :: fs) = Submodule.span ℚ ({f.value} : Set (RatFunc ℚ)) ⊔
      spanValues fs := rfl

@[simp] theorem spanValues_append (fs gs : List FractionData) :
    spanValues (fs ++ gs) = spanValues fs ⊔ spanValues gs := by
  induction fs with
  | nil => simp
  | cons f fs ih => simp only [List.cons_append, spanValues_cons, ih, sup_assoc]

theorem value_mem_spanValues (fs : List FractionData) (f : FractionData)
    (hf : f ∈ fs) : f.value ∈ spanValues fs := by
  induction fs with
  | nil => simp at hf
  | cons g gs ih =>
      rcases List.mem_cons.mp hf with h | h
      · subst f
        exact (le_sup_left : Submodule.span ℚ ({g.value} : Set (RatFunc ℚ)) ≤
          Submodule.span ℚ ({g.value} : Set (RatFunc ℚ)) ⊔ spanValues gs)
          (Submodule.subset_span (Set.mem_singleton g.value))
      · exact (le_sup_right : spanValues gs ≤
          Submodule.span ℚ ({g.value} : Set (RatFunc ℚ)) ⊔ spanValues gs) (ih h)

/-- To contain a list span it is enough to contain all represented values. -/
theorem spanValues_le_iff (fs : List FractionData) (U : Submodule ℚ (RatFunc ℚ)) :
    spanValues fs ≤ U ↔ ∀ f ∈ fs, f.value ∈ U := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
      rw [spanValues_cons, sup_le_iff, Submodule.span_singleton_le_iff_mem, ih]
      simp only [List.forall_mem_cons]

/-- Recursive list spans agree with the usual span of their represented set. -/
theorem spanValues_eq_span (fs : List FractionData) :
    spanValues fs = Submodule.span ℚ {z | ∃ f ∈ fs, z = f.value} := by
  apply le_antisymm
  · apply (spanValues_le_iff fs _).mpr
    intro f hf
    exact Submodule.subset_span ⟨f, hf, rfl⟩
  · apply Submodule.span_le.mpr
    rintro z ⟨f, hf, rfl⟩
    exact value_mem_spanValues fs f hf

theorem spanValues_finiteDimensional (fs : List FractionData) :
    FiniteDimensional ℚ (spanValues fs) := by
  induction fs with
  | nil =>
      change FiniteDimensional ℚ (⊥ : Submodule ℚ (RatFunc ℚ))
      infer_instance
  | cons f fs ih =>
      let := ih
      change FiniteDimensional ℚ
        (Submodule.span ℚ ({f.value} : Set (RatFunc ℚ)) ⊔ spanValues fs :
          Submodule ℚ (RatFunc ℚ))
      infer_instance

/-- A vector-to-list conversion preserves exactly the indexed family of values. -/
theorem spanValues_vector {n : ℕ} (v : Vector FractionData n) :
    spanValues v.toList =
      Submodule.span ℚ (Set.range (fun i : Fin n => (v[i.val]).value)) := by
  apply le_antisymm
  · apply (spanValues_le_iff _ _).mpr
    intro f hf
    obtain ⟨i, hi, hif⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp hf)
    subst f
    exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  · apply Submodule.span_le.mpr
    rintro z ⟨i, rfl⟩
    apply value_mem_spanValues
    exact Vector.mem_toList_iff.mpr (Vector.mem_iff_getElem.mpr ⟨i.val, i.isLt, rfl⟩)

/-- The list of computed cyclic basis data spans the entire original orbit. -/
theorem spanValues_basisData (qs : List Closure.RationalFiniteInput.Place)
    (lam a f : FractionData) (cs : List ℚ) (d : ℕ)
    (h : RationalMinimal.check qs lam a f = .finiteOrbit cs d) :
    spanValues (RationalMinimal.basisData lam a f d).toList =
      cyclicSpan (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value := by
  rw [spanValues_vector]
  have heq : (fun i : Fin d => ((RationalMinimal.basisData lam a f d)[i.val]).value) =
      (fun i : Fin d =>
        (RationalDifferential.differentialOperator ℚ lam.value a.value ^ i.val) f.value) := by
    funext i
    rw [RationalMinimal.basisData_value qs lam a f cs d h i,
      RationalMinimal.finiteOrbitBasis_apply]
  rw [heq]
  exact (RationalMinimal.finiteOrbit_span qs lam a f cs d h).symm

/-- The computed cyclic basis list contains only valid fractions. -/
theorem basisData_list_valid (qs : List Closure.RationalFiniteInput.Place)
    (lam a f : FractionData) (cs : List ℚ) (d : ℕ)
    (h : RationalMinimal.check qs lam a f = .finiteOrbit cs d) :
    ∀ g ∈ (RationalMinimal.basisData lam a f d).toList, g.Valid := by
  intro g hg
  obtain ⟨i, hi, hig⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp hg)
  subst g
  exact RationalMinimal.basisData_valid qs lam a f cs d h ⟨i, hi⟩

end
end Closure.RationalListClosure
