module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The multiplicity-counting step in the planar local dichotomy

A nonzero binary form of degree d is represented in an affine chart by
a nonzero polynomial p of degree at most d.  Its roots at finite points
have their usual polynomial multiplicities; the remaining multiplicity
d - natDegree p belongs to the line at infinity.

This file proves the complete counting argument, independently of the
still separate construction of this data from homogeneous vector fields.
-/

namespace Closure.Plane

noncomputable section

/-- Coefficient data of a nonzero binary form in one projective chart. -/
structure BinaryFormData (k : Type*) [Field k] where
  degree : ℕ
  affine : Polynomial k
  affine_ne_zero : affine ≠ 0
  degree_le : affine.natDegree ≤ degree

namespace BinaryFormData

variable {k : Type*} [Field k] [IsAlgClosed k]

/-- `none` is the point at infinity, and `some a` is the finite point a. -/
def divisor (F : BinaryFormData k) : Multiset (Option k) :=
  F.affine.roots.map some +
    Multiset.replicate (F.degree - F.affine.natDegree) none

def multiplicity (F : BinaryFormData k) (p : Option k) : ℕ :=
  by classical exact F.divisor.count p

theorem multiplicity_some (F : BinaryFormData k) (a : k) :
    F.multiplicity (some a) = F.affine.rootMultiplicity a := by
  classical
  simp only [multiplicity, divisor, Multiset.count_add,
    Multiset.count_map_eq_count' some _ (Option.some_injective k)]
  simp [Polynomial.count_roots, Multiset.mem_replicate]

theorem multiplicity_none (F : BinaryFormData k) :
    F.multiplicity none = F.degree - F.affine.natDegree := by
  classical
  have hnone : (F.affine.roots.map some).count none = 0 := by simp
  simp [multiplicity, divisor, hnone]

theorem divisor_card (F : BinaryFormData k) : F.divisor.card = F.degree := by
  simp only [divisor, Multiset.card_add, Multiset.card_map,
    Multiset.card_replicate, IsAlgClosed.card_roots_eq_natDegree]
  exact Nat.add_sub_of_le F.degree_le

/-- The affine chart and its point at infinity account for every degree. -/
theorem exists_multiplicity_defect (F G H : BinaryFormData k)
    (hdegree : H.degree < F.degree + G.degree) :
    ∃ p : Option k,
      (0 < F.multiplicity p ∨ 0 < G.multiplicity p) ∧
        H.multiplicity p < F.multiplicity p + G.multiplicity p := by
  classical
  have hnot : ¬ F.divisor + G.divisor ≤ H.divisor := by
    intro hle
    have hc := Multiset.card_le_card hle
    simp only [Multiset.card_add, divisor_card] at hc
    omega
  have hex : ∃ p, H.divisor.count p < (F.divisor + G.divisor).count p := by
    by_contra hn
    apply hnot
    apply Multiset.le_iff_count.mpr
    intro p
    have hp : ¬ H.divisor.count p < (F.divisor + G.divisor).count p := by
      intro hp
      exact hn ⟨p, hp⟩
    omega
  obtain ⟨p, hp⟩ := hex
  simp only [Multiset.count_add] at hp
  refine ⟨p, ?_, hp⟩
  change 0 < F.divisor.count p ∨ 0 < G.divisor.count p
  omega

/-- The exact deficit of two used for the bracket of two homogeneous fields. -/
theorem exists_multiplicity_defect_of_reduced_degrees
    (F G H : BinaryFormData k) (m n : ℕ)
    (hF : F.degree = m + 2) (hG : G.degree = n + 2)
    (hH : H.degree = m + n + 2) :
    ∃ p : Option k,
      (0 < F.multiplicity p ∨ 0 < G.multiplicity p) ∧
        H.multiplicity p < F.multiplicity p + G.multiplicity p := by
  apply exists_multiplicity_defect
  omega

end BinaryFormData

end
end Closure.Plane
