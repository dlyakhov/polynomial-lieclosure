module

public import Closure.SingleOperatorClosure
public import Closure.OrderedOperatorPowers

@[expose] public section

/-!
# Successive orbit closures of an ordered family

The first list index acts outermost. For a list without repeated indices,
successive single-operator closures equal the span of the corresponding
ordered power blocks. This equality requires no commutator condition.
The commutator hypothesis is used only when passing from arbitrary mixed
words to these ordered blocks.
-/

namespace Closure.SequentialOperators

noncomputable section

open Closure.SingleOperator Closure.OrderedPowers

variable {k M ι : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- Apply the orbit closures from the last index to the first. -/
def sequenceClosure (T : ι → Module.End k M) (is : List ι)
    (W : Submodule k M) : Submodule k M :=
  is.foldr (fun i U => orbitClosure (T i) U) W

@[simp] theorem sequenceClosure_nil (T : ι → Module.End k M)
    (W : Submodule k M) : sequenceClosure T [] W = W := rfl

@[simp] theorem sequenceClosure_cons (T : ι → Module.End k M)
    (i : ι) (is : List ι) (W : Submodule k M) :
    sequenceClosure T (i :: is) W = orbitClosure (T i) (sequenceClosure T is W) := rfl

theorem sequenceClosure_mono (T : ι → Module.End k M) (is : List ι)
    {U W : Submodule k M} (h : U ≤ W) :
    sequenceClosure T is U ≤ sequenceClosure T is W := by
  induction is with
  | nil => exact h
  | cons i is ih => exact orbitClosure_mono (T i) ih

theorem le_sequenceClosure (T : ι → Module.End k M) (is : List ι)
    (W : Submodule k M) : W ≤ sequenceClosure T is W := by
  induction is with
  | nil => exact le_rfl
  | cons i is ih => exact ih.trans (le_orbitClosure (T i) _)

theorem sequenceClosure_append (T : ι → Module.End k M)
    (is js : List ι) (W : Submodule k M) :
    sequenceClosure T (is ++ js) W = sequenceClosure T is (sequenceClosure T js W) := by
  simp only [sequenceClosure, List.foldr_append]

/-- Every stage obtained from a suffix is contained in the completed sequence. -/
theorem suffixClosure_le (T : ι → Module.End k M)
    (is js : List ι) (W : Submodule k M) :
    sequenceClosure T js W ≤ sequenceClosure T (is ++ js) W := by
  rw [sequenceClosure_append]
  exact le_sequenceClosure T is _

theorem suffixClosure_finiteDimensional (T : ι → Module.End k M)
    (is js : List ι) (W : Submodule k M)
    [FiniteDimensional k (sequenceClosure T (is ++ js) W)] :
    FiniteDimensional k (sequenceClosure T js W) :=
  Submodule.finiteDimensional_of_le (suffixClosure_le T is js W)

/-- Failure of finite-dimensionality at any intermediate suffix persists. -/
theorem not_finiteDimensional_of_suffix (T : ι → Module.End k M)
    (is js : List ι) (W : Submodule k M)
    (h : ¬ FiniteDimensional k (sequenceClosure T js W)) :
    ¬ FiniteDimensional k (sequenceClosure T (is ++ js) W) := by
  intro hfull
  let := hfull
  exact h (suffixClosure_finiteDimensional T is js W)

theorem sequenceClosure_drop_le (T : ι → Module.End k M)
    (is : List ι) (W : Submodule k M) (n : ℕ) :
    sequenceClosure T (is.drop n) W ≤ sequenceClosure T is W := by
  have h := suffixClosure_le T (is.take n) (is.drop n) W
  simpa only [List.take_append_drop] using h

theorem dropClosure_finiteDimensional (T : ι → Module.End k M)
    (is : List ι) (W : Submodule k M) (n : ℕ)
    [FiniteDimensional k (sequenceClosure T is W)] :
    FiniteDimensional k (sequenceClosure T (is.drop n) W) :=
  Submodule.finiteDimensional_of_le (sequenceClosure_drop_le T is W n)

/-- A power assignment on a list is determined only by its values on that list. -/
theorem powerFold_congr (T : ι → Module.End k M) (is : List ι)
    (p q : ι → ℕ) (h : ∀ i ∈ is, p i = q i) (z : M) :
    is.foldr (fun i v => (T i ^ p i) v) z =
      is.foldr (fun i v => (T i ^ q i) v) z := by
  induction is with
  | nil => rfl
  | cons i is ih =>
      simp only [List.foldr_cons]
      rw [h i (List.mem_cons_self)]
      rw [ih (fun j hj => h j (List.mem_cons_of_mem i hj))]

def blockPowerImages (T : ι → Module.End k M) (is : List ι) (R : Set M) : Set M :=
  {z | ∃ n : ι → ℕ, ∃ r ∈ R, z = is.foldr (fun i v => (T i ^ n i) v) r}

def blockPowerSpan (T : ι → Module.End k M) (is : List ι) (R : Set M) : Submodule k M :=
  Submodule.span k (blockPowerImages T is R)

@[simp] theorem blockPowerImages_nil (T : ι → Module.End k M) (R : Set M) :
    blockPowerImages T [] R = R := by
  ext z
  constructor
  · rintro ⟨n, r, hr, rfl⟩
    exact hr
  · intro hz
    exact ⟨fun _ => 0, z, hz, rfl⟩

/-- The head exponent can be chosen independently because the head index is absent
from the tail. No algebraic relation between the operators is used. -/
theorem blockPowerImages_cons (T : ι → Module.End k M) (i : ι) (is : List ι)
    (hi : i ∉ is) (R : Set M) :
    blockPowerImages T (i :: is) R =
      {z | ∃ n : ℕ, ∃ w ∈ blockPowerImages T is R, z = (T i ^ n) w} := by
  classical
  ext z
  constructor
  · rintro ⟨n, r, hr, hz⟩
    exact ⟨n i, is.foldr (fun j v => (T j ^ n j) v) r, ⟨n, r, hr, rfl⟩, hz⟩
  · rintro ⟨n, w, ⟨p, r, hr, hw⟩, hz⟩
    refine ⟨Function.update p i n, r, hr, ?_⟩
    simp only [List.foldr_cons, Function.update_self]
    rw [powerFold_congr T is (Function.update p i n) p
      (fun j hj => Function.update_of_ne (by intro h; exact hi (h ▸ hj)) _ _) r]
    exact hz.trans (congrArg (fun v => (T i ^ n) v) hw)

/-- Ordered power-block spans are exactly successive orbit closures. -/
theorem blockPowerSpan_eq_sequenceClosure (T : ι → Module.End k M)
    (is : List ι) (his : is.Nodup) (R : Set M) :
    blockPowerSpan T is R = sequenceClosure T is (Submodule.span k R) := by
  induction is with
  | nil => simp [blockPowerSpan]
  | cons i is ih =>
      rcases List.nodup_cons.mp his with ⟨hi, htail⟩
      rw [sequenceClosure_cons, ← ih htail]
      unfold blockPowerSpan
      rw [blockPowerImages_cons T i is hi R, orbitClosure_span]

/-- The canonical finite-family closure, with the first operator outermost. -/
def nestedClosure {m : ℕ} (T : Fin m → Module.End k M)
    (W : Submodule k M) : Submodule k M :=
  sequenceClosure T (List.finRange m) W

theorem le_nestedClosure {m : ℕ} (T : Fin m → Module.End k M)
    (W : Submodule k M) : W ≤ nestedClosure T W :=
  le_sequenceClosure T _ W

theorem nestedClosure_mono {m : ℕ} (T : Fin m → Module.End k M)
    {U W : Submodule k M} (h : U ≤ W) : nestedClosure T U ≤ nestedClosure T W :=
  sequenceClosure_mono T _ h

/-- This identification is unconditional: arbitrary operators are allowed. -/
theorem orderedPowerSpan_eq_nestedClosure {m : ℕ} (T : Fin m → Module.End k M)
    (R : Set M) : orderedPowerSpan T R = nestedClosure T (Submodule.span k R) := by
  exact blockPowerSpan_eq_sequenceClosure T (List.finRange m) (List.nodup_finRange m) R

/-- The additional commutator condition identifies the nested closure with the
span of all mixed operator words. -/
theorem operatorSpan_eq_nestedClosure {m : ℕ} (T : Fin m → Module.End k M)
    (hcomm : Closure.OrderedOperators.LinearCommutators T) (R : Set M) :
    Closure.CharacterGeneration.operatorSpan T R = nestedClosure T (Submodule.span k R) :=
  (operatorSpan_eq_orderedPowerSpan T hcomm R).trans (orderedPowerSpan_eq_nestedClosure T R)

end
end Closure.SequentialOperators
