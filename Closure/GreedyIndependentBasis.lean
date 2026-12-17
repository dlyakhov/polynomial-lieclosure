module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic

@[expose] public section

/-!
# Executable greedy extraction of a basis from finite stored data

The algorithm retains a sublist of the supplied data. It processes the tail
first, so a dependence is resolved in favour of later input entries. Its only
computational parameter is an exact Boolean independence test. The proof
parameter describing this test is used solely by the correctness theorems.
-/

namespace Closure.GreedyBasis

variable {α k M : Type*}

/-- Select an independent sublist, preserving the order of retained entries. -/
def select (test : List α → Bool) : List α → List α
  | [] => []
  | x :: xs =>
      let ys := select test xs
      if test (x :: ys) then x :: ys else ys

/-- Interpret the stored list as a family indexed by its actual length. -/
def family (value : α → M) (xs : List α) : Fin xs.length → M :=
  fun i => value (xs.get i)

@[simp] theorem family_apply (value : α → M) (xs : List α) (i : Fin xs.length) :
    family value xs i = value (xs.get i) := rfl

theorem family_cons (value : α → M) (x : α) (xs : List α) :
    family value (x :: xs) = Fin.cons (value x) (family value xs) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem range_family (value : α → M) (xs : List α) :
    Set.range (family value xs) = {y | y ∈ xs.map value} := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    exact List.mem_map.mpr ⟨xs.get i, List.get_mem xs i, rfl⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
    exact ⟨i, rfl⟩

theorem select_sublist (test : List α → Bool) (xs : List α) :
    List.Sublist (select test xs) xs := by
  induction xs with
  | nil => exact List.Sublist.slnil
  | cons x xs ih =>
      simp only [select]
      split_ifs
      · exact List.Sublist.cons_cons x ih
      · exact List.Sublist.cons x ih

theorem select_mem (test : List α → Bool) (xs : List α) (x : α)
    (hx : x ∈ select test xs) : x ∈ xs :=
  (select_sublist test xs).subset hx

theorem select_length_le (test : List α → Bool) (xs : List α) :
    (select test xs).length ≤ xs.length :=
  (select_sublist test xs).length_le

variable [Field k] [AddCommGroup M] [Module k M]

noncomputable section

/-- The original vector space spanned by a list of stored values. -/
def listSpan (value : α → M) (xs : List α) : Submodule k M :=
  Submodule.span k (Set.range (family value xs))

theorem listSpan_eq_span_map (value : α → M) (xs : List α) :
    listSpan (k := k) value xs = Submodule.span k {y | y ∈ xs.map value} := by
  rw [listSpan, range_family]

@[simp] theorem listSpan_nil (value : α → M) :
    listSpan (k := k) value [] = ⊥ := by
  simp [listSpan_eq_span_map]

theorem listSpan_cons (value : α → M) (x : α) (xs : List α) :
    listSpan (k := k) value (x :: xs) =
      Submodule.span k {value x} ⊔ listSpan (k := k) value xs := by
  have he : Set.range (family value (x :: xs)) =
      ({value x} : Set M) ∪ Set.range (family value xs) := by
    rw [range_family, range_family]
    ext y
    simp
  rw [listSpan, he, Submodule.span_union]
  rfl

variable (value : α → M) (test : List α → Bool)
variable (ht : ∀ xs, test xs = true ↔ LinearIndependent k (family value xs))

include ht

/-- Every output of the executable selector is linearly independent. -/
theorem select_linearIndependent (xs : List α) :
    LinearIndependent k (family value (select test xs)) := by
  induction xs with
  | nil =>
      let : IsEmpty (Fin (select test []).length) := ⟨fun i => Fin.elim0 i⟩
      exact linearIndependent_empty_type
  | cons x xs ih =>
      by_cases h : test (x :: select test xs) = true
      · have he : select test (x :: xs) = x :: select test xs := by
          simp only [select, h, ite_true]
        exact Eq.mpr (congrArg (fun ys : List α => LinearIndependent k (family value ys)) he)
          ((ht (x :: select test xs)).mp h)
      · have he : select test (x :: xs) = select test xs := by
          simp [select, h]
        exact Eq.mpr (congrArg (fun ys : List α => LinearIndependent k (family value ys)) he) ih

/-- No nonzero direction is lost when dependent entries are discarded. -/
theorem select_span (xs : List α) :
    listSpan (k := k) value (select test xs) = listSpan (k := k) value xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [select]
      split_ifs with h
      · rw [listSpan_cons, listSpan_cons, ih]
      · have hx : value x ∈ listSpan (k := k) value (select test xs) := by
          by_contra hn
          have hl : LinearIndependent k (family value (x :: select test xs)) := by
            rw [family_cons, linearIndependent_finCons]
            exact ⟨select_linearIndependent value test ht xs, hn⟩
          exact h ((ht _).mpr hl)
        rw [listSpan_cons, ← ih]
        exact (sup_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)).symm

/-- Every retained vector is nonzero, including in lists with zero entries. -/
theorem select_value_ne_zero (xs : List α) (x : α) (hx : x ∈ select test xs) :
    value x ≠ 0 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  exact (select_linearIndependent value test ht xs).ne_zero i

/-- A retained data item cannot be repeated. -/
theorem select_nodup (xs : List α) : (select test xs).Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro i j hij
  exact (select_linearIndependent value test ht xs).injective (congrArg value hij)

/-- The computed number of retained vectors is the exact original dimension. -/
theorem select_finrank_eq_length (xs : List α) :
    Module.finrank k (listSpan (k := k) value xs) = (select test xs).length := by
  calc
    Module.finrank k (listSpan (k := k) value xs) =
        Module.finrank k (listSpan (k := k) value (select test xs)) :=
      congrArg (fun W : Submodule k M => Module.finrank k W) (select_span value test ht xs).symm
    _ = (select test xs).length := by
      exact (finrank_span_eq_card (select_linearIndependent value test ht xs)).trans
        (Fintype.card_fin _)

/-- The actual retained family, as a basis of the original span. -/
def basis (xs : List α) :
    Module.Basis (Fin (select test xs).length) k (listSpan (k := k) value xs) :=
  (Module.Basis.span (select_linearIndependent value test ht xs)).map
    (LinearEquiv.ofEq _ _ (select_span value test ht xs))

/-- This basis consists of the stored selected vectors, in their output order. -/
@[simp] theorem coe_basis_apply (xs : List α) (i : Fin (select test xs).length) :
    ((basis value test ht xs i : listSpan (k := k) value xs) : M) =
      family value (select test xs) i := by
  simp [basis]
  rfl

end
end Closure.GreedyBasis
