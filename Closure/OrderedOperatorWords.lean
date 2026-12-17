module

public import Closure.CharacterStableGeneration
public import Mathlib.Data.List.Sort

@[expose] public section

/-!
# Ordered spanning for operators with linear commutators

If pairwise commutators lie in the linear span of the identity and the
original operators, arbitrary mixed words span the same subspace as
weakly increasing words. No finite-dimensionality hypothesis is used.
-/

namespace Closure.OrderedOperators

noncomputable section

open Closure.CharacterGeneration

variable {k M ι : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- A scalar-and-generator commutator condition, stated without any choice
of structure constants. -/
def LinearCommutators (T : ι → Module.End k M) : Prop :=
  ∀ i j, T i * T j - T j * T i ∈
    Submodule.span k (({1} : Set (Module.End k M)) ∪ Set.range T)

/-- Images of words with strictly bounded length. -/
def wordSpanBelow (T : ι → Module.End k M) (R : Set M) (n : ℕ) : Submodule k M :=
  Submodule.span k {z | ∃ is : List ι, is.length < n ∧ ∃ r ∈ R,
    z = operatorWord T is r}

/-- Every actual word with the required length belongs to the filtration. -/
theorem operatorWord_mem_wordSpanBelow (T : ι → Module.End k M) (R : Set M)
    (n : ℕ) (is : List ι) (r : M) (hr : r ∈ R) (hlen : is.length < n) :
    operatorWord T is r ∈ wordSpanBelow T R n :=
  Submodule.subset_span ⟨is,hlen,r,hr,rfl⟩

/-- Left application of one generator raises the strict length bound by one. -/
theorem generator_wordSpanBelow (T : ι → Module.End k M) (R : Set M)
    (n : ℕ) (i : ι) {z : M} (hz : z ∈ wordSpanBelow T R n) :
    T i z ∈ wordSpanBelow T R (n + 1) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨is,hlen,r,hr,rfl⟩ := hz
    exact operatorWord_mem_wordSpanBelow T R (n+1) (i :: is) r hr (by simp; omega)
  | zero => simpa only [map_zero] using (wordSpanBelow T R (n+1)).zero_mem
  | add z w hz hw ihz ihw =>
    simpa only [map_add] using (wordSpanBelow T R (n+1)).add_mem ihz ihw
  | smul c z hz ih =>
    simpa only [map_smul] using (wordSpanBelow T R (n+1)).smul_mem c ih

/-- A scalar-and-generator operator applied to a word has length at most
one more than that word. -/
theorem linearGenerator_word_mem_wordSpanBelow
    (T : ι → Module.End k M) (R : Set M) (is : List ι) (r : M) (hr : r ∈ R)
    {U : Module.End k M}
    (hU : U ∈ Submodule.span k (({1} : Set (Module.End k M)) ∪ Set.range T)) :
    U (operatorWord T is r) ∈ wordSpanBelow T R (is.length + 2) := by
  induction hU using Submodule.span_induction with
  | mem U hU =>
    rcases hU with hU | ⟨i,rfl⟩
    · have hU' : U = 1 := Set.mem_singleton_iff.mp hU
      subst U
      exact operatorWord_mem_wordSpanBelow T R (is.length+2) is r hr (by omega)
    · exact operatorWord_mem_wordSpanBelow T R (is.length+2) (i :: is) r hr
        (by simp)
  | zero => exact (wordSpanBelow T R (is.length+2)).zero_mem
  | add U V hU hV ihU ihV =>
    exact (wordSpanBelow T R (is.length+2)).add_mem ihU ihV
  | smul c U hU ih =>
    exact (wordSpanBelow T R (is.length+2)).smul_mem c ih

/-- Swapping and permuting factors changes a word only by a combination
of strictly shorter words. -/
theorem operatorWord_perm_sub_mem_wordSpanBelow
    (T : ι → Module.End k M) (hcomm : LinearCommutators T)
    (R : Set M) (r : M) (hr : r ∈ R)
    {is js : List ι} (hp : is.Perm js) :
    operatorWord T is r - operatorWord T js r ∈ wordSpanBelow T R is.length := by
  induction hp with
  | nil =>
    simp only [operatorWord,sub_self]
    exact (wordSpanBelow T R 0).zero_mem
  | @cons i is js hp ih =>
    simpa only [operatorWord,← map_sub,List.length_cons] using
      generator_wordSpanBelow T R is.length i ih
  | swap i j is =>
    exact linearGenerator_word_mem_wordSpanBelow T R is r hr (hcomm j i)
  | @trans is js ks h₁ h₂ ih₁ ih₂ =>
    have h₂' : operatorWord T js r - operatorWord T ks r ∈
        wordSpanBelow T R is.length := by
      simpa only [h₁.length_eq] using ih₂
    simpa only [sub_add_sub_cancel] using (wordSpanBelow T R is.length).add_mem ih₁ h₂'

variable [LinearOrder ι]

/-- Ordered words, with smaller indices applied outermost. -/
def orderedWordImages (T : ι → Module.End k M) (R : Set M) : Set M :=
  {z | ∃ is : List ι, is.Pairwise (· ≤ ·) ∧ ∃ r ∈ R, z = operatorWord T is r}

def orderedOperatorSpan (T : ι → Module.End k M) (R : Set M) : Submodule k M :=
  Submodule.span k (orderedWordImages T R)

/-- Ordered words are particular mixed words. -/
theorem orderedOperatorSpan_le_operatorSpan (T : ι → Module.End k M) (R : Set M) :
    orderedOperatorSpan T R ≤ operatorSpan T R := by
  apply Submodule.span_le.mpr
  rintro z ⟨is,hs,r,hr,rfl⟩
  exact Submodule.subset_span ⟨is,r,hr,rfl⟩

/-- The spanning half of PBW for operators with scalar-and-linear
commutators. The word length induction uses only shorter-word errors. -/
theorem operatorWord_mem_orderedOperatorSpan
    (T : ι → Module.End k M) (hcomm : LinearCommutators T)
    (R : Set M) (is : List ι) (r : M) (hr : r ∈ R) :
    operatorWord T is r ∈ orderedOperatorSpan T R := by
  have main : ∀ n : ℕ, ∀ is : List ι, is.length = n →
      ∀ r ∈ R, operatorWord T is r ∈ orderedOperatorSpan T R := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro is hlen r hr
      let js := is.mergeSort (fun a b => decide (a ≤ b))
      have hsorted : js.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) is
      have hperm : is.Perm js := (List.mergeSort_perm is _).symm
      have hdiff := operatorWord_perm_sub_mem_wordSpanBelow T hcomm R r hr hperm
      have hshort : wordSpanBelow T R is.length ≤ orderedOperatorSpan T R := by
        apply Submodule.span_le.mpr
        rintro z ⟨ks,hks,s,hs,rfl⟩
        exact ih ks.length (by omega) ks rfl s hs
      have hmem : operatorWord T js r ∈ orderedOperatorSpan T R :=
        Submodule.subset_span ⟨js,hsorted,r,hr,rfl⟩
      simpa only [sub_add_cancel] using (orderedOperatorSpan T R).add_mem (hshort hdiff) hmem
  exact main is.length is rfl r hr

/-- Arbitrary mixed words and weakly increasing words have exactly the
same span on any seed set, including in infinite-dimensional spaces. -/
theorem operatorSpan_eq_orderedOperatorSpan
    (T : ι → Module.End k M) (hcomm : LinearCommutators T) (R : Set M) :
    operatorSpan T R = orderedOperatorSpan T R := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨is,r,hr,rfl⟩
    exact operatorWord_mem_orderedOperatorSpan T hcomm R is r hr
  · exact orderedOperatorSpan_le_operatorSpan T R

end
end Closure.OrderedOperators
