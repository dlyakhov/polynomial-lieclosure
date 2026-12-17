module

public import Closure.CharacterStableGeneration
public import Closure.OrderedOperatorWords
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.FinRange
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.LinearMap.End

@[expose] public section

/-!
# Ordered operator powers for a finite list of operators

An increasing operator word has a unique decomposition into consecutive
power blocks. The first index acts outermost, in agreement with
`CharacterGeneration.operatorWord`. No commutativity of the operators is
assumed in this combinatorial identification.
-/

namespace Closure.OrderedPowers

noncomputable section

open Closure.CharacterGeneration

/-- The canonical word with prescribed multiplicities in increasing order. -/
def powerWord {m : ℕ} (n : Fin m → ℕ) : List (Fin m) :=
  (List.finRange m).flatMap (fun i => List.replicate (n i) i)

theorem powerWord_pairwise {m : ℕ} (n : Fin m → ℕ) :
    (powerWord n).Pairwise (· ≤ ·) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i hi
    exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  · apply (List.pairwise_le_finRange m).imp
    intro i j hij x hx y hy
    have hx' := (List.mem_replicate.mp hx).2
    have hy' := (List.mem_replicate.mp hy).2
    simpa only [hx',hy'] using hij

@[simp] theorem count_powerWord {m : ℕ} (n : Fin m → ℕ) (i : Fin m) :
    (powerWord n).count i = n i := by
  simp only [powerWord,List.count_flatMap,← List.ofFn_id,List.map_ofFn,List.sum_ofFn]
  simp [Function.comp_def,List.count_replicate]

/-- An increasing word is determined by its multiplicities. -/
theorem eq_powerWord_count_of_pairwise {m : ℕ} (is : List (Fin m))
    (hs : is.Pairwise (· ≤ ·)) :
    is = powerWord (fun i => is.count i) := by
  apply List.Perm.eq_of_pairwise' hs (powerWord_pairwise _)
  apply List.perm_iff_count.mpr
  intro i
  exact (count_powerWord (fun j => is.count j) i).symm

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- The first operator is outermost: this represents
`T 0 ^ n 0 * ... * T (m-1) ^ n (m-1)` applied to the seed. -/
def orderedPower {m : ℕ} (T : Fin m → Module.End k M)
    (n : Fin m → ℕ) (z : M) : M :=
  (List.finRange m).foldr (fun i v => (T i ^ n i) v) z

theorem operatorWord_append {ι : Type*} (T : ι → Module.End k M)
    (is js : List ι) (z : M) :
    operatorWord T (is ++ js) z = operatorWord T is (operatorWord T js z) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [List.cons_append,operatorWord,ih]

theorem operatorWord_replicate {ι : Type*} (T : ι → Module.End k M)
    (i : ι) (n : ℕ) (z : M) :
    operatorWord T (List.replicate n i) z = (T i ^ n) z := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.replicate_succ,operatorWord,ih,pow_succ',Module.End.mul_apply]

theorem operatorWord_power_blocks {ι : Type*} (T : ι → Module.End k M)
    (n : ι → ℕ) (is : List ι) (z : M) :
    operatorWord T (is.flatMap (fun i => List.replicate (n i) i)) z =
      is.foldr (fun i v => (T i ^ n i) v) z := by
  induction is with
  | nil => rfl
  | cons i is ih =>
      rw [List.flatMap_cons,operatorWord_append,operatorWord_replicate,ih]
      rfl

theorem operatorWord_powerWord {m : ℕ} (T : Fin m → Module.End k M)
    (n : Fin m → ℕ) (z : M) :
    operatorWord T (powerWord n) z = orderedPower T n z :=
  operatorWord_power_blocks T n (List.finRange m) z

theorem operatorWord_eq_orderedPower_count {m : ℕ} (T : Fin m → Module.End k M)
    (is : List (Fin m)) (hs : is.Pairwise (· ≤ ·)) (z : M) :
    operatorWord T is z = orderedPower T (fun i => is.count i) z := by
  conv_lhs => rw [eq_powerWord_count_of_pairwise is hs]
  exact operatorWord_powerWord T _ z

def orderedPowerImages {m : ℕ} (T : Fin m → Module.End k M) (R : Set M) : Set M :=
  {z | ∃ n : Fin m → ℕ, ∃ r ∈ R, z = orderedPower T n r}

def orderedPowerSpan {m : ℕ} (T : Fin m → Module.End k M) (R : Set M) : Submodule k M :=
  Submodule.span k (orderedPowerImages T R)

/-- Ordered words and ordered power blocks give exactly the same vectors. -/
theorem orderedWordImages_eq_orderedPowerImages {m : ℕ}
    (T : Fin m → Module.End k M) (R : Set M) :
    Closure.OrderedOperators.orderedWordImages T R = orderedPowerImages T R := by
  ext z
  constructor
  · rintro ⟨is,hs,r,hr,hz⟩
    exact ⟨(fun i => is.count i),r,hr,
      hz.trans (operatorWord_eq_orderedPower_count T is hs r)⟩
  · rintro ⟨n,r,hr,hz⟩
    exact ⟨powerWord n,powerWord_pairwise n,r,hr,
      hz.trans (operatorWord_powerWord T n r).symm⟩

theorem orderedOperatorSpan_eq_orderedPowerSpan {m : ℕ}
    (T : Fin m → Module.End k M) (R : Set M) :
    Closure.OrderedOperators.orderedOperatorSpan T R = orderedPowerSpan T R := by
  unfold Closure.OrderedOperators.orderedOperatorSpan orderedPowerSpan
  rw [orderedWordImages_eq_orderedPowerImages]

/-- With scalar-and-generator commutators, all mixed operator words span
exactly the ordered power-block vectors. No finite-dimensionality is assumed. -/
theorem operatorSpan_eq_orderedPowerSpan {m : ℕ}
    (T : Fin m → Module.End k M)
    (hcomm : Closure.OrderedOperators.LinearCommutators T) (R : Set M) :
    operatorSpan T R = orderedPowerSpan T R :=
  (Closure.OrderedOperators.operatorSpan_eq_orderedOperatorSpan T hcomm R).trans
    (orderedOperatorSpan_eq_orderedPowerSpan T R)

end
end Closure.OrderedPowers
