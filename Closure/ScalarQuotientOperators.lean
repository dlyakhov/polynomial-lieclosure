module

public import Closure.CharacterStableGeneration
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.OfAssociative

@[expose] public section

/-!
# Operators from a quotient with scalar ideal action

If an ideal acts by ground-field scalar operators, representatives which
span the quotient determine the entire represented action together with
the identity. Their commutators stay in this same operator span. Moreover,
the representatives generate exactly the same stable subspaces as any
Lie-generating family of the original algebra.

The representation is on the specified module `M`. In the polynomial
application this is the scalar image of the actual abelian ideal, and no
scalar-action assertion on a larger rational function field is required.
-/

namespace Closure.ScalarQuotientOperators

noncomputable section

open Closure.CharacterGeneration

variable {k A M ι κ : Type*} [Field k]
  [LieRing A] [LieAlgebra k A] [AddCommGroup M] [Module k M]

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

/-- The linear span of a family of endomorphisms and the identity. -/
def scalarOperatorSpan (T : κ → Module.End k M) : Submodule k (Module.End k M) :=
  Submodule.span k (({LinearMap.id} : Set (Module.End k M)) ∪ Set.range T)

theorem id_mem_scalarOperatorSpan (T : κ → Module.End k M) :
    (LinearMap.id : Module.End k M) ∈ scalarOperatorSpan T :=
  Submodule.subset_span (Or.inl rfl)

theorem operator_mem_scalarOperatorSpan (T : κ → Module.End k M) (i : κ) :
    T i ∈ scalarOperatorSpan T :=
  Submodule.subset_span (Or.inr ⟨i,rfl⟩)

theorem scalarOperatorSpan_finiteDimensional [Finite κ] (T : κ → Module.End k M) :
    FiniteDimensional k (scalarOperatorSpan T) :=
  FiniteDimensional.span_of_finite k
    ((Set.finite_singleton (LinearMap.id : Module.End k M)).union (Set.finite_range T))

/-- A subspace stable under the family is stable under its scalar operator
span; the identity introduces no additional stability requirement. -/
theorem apply_mem_of_mem_scalarOperatorSpan
    (T : κ → Module.End k M) (W : Submodule k M) (hW : OperatorStable T W)
    {S : Module.End k M} (hS : S ∈ scalarOperatorSpan T) {z : M} (hz : z ∈ W) :
    S z ∈ W := by
  induction hS using Submodule.span_induction with
  | mem S hS =>
      rcases hS with hS | ⟨i,rfl⟩
      · obtain rfl := hS
        exact hz
      · exact hW i z hz
  | zero => simpa only [LinearMap.zero_apply] using W.zero_mem
  | add S U hS hU ihS ihU =>
      simpa only [LinearMap.add_apply] using W.add_mem ihS ihU
  | smul c S hS ihS =>
      simpa only [LinearMap.smul_apply] using W.smul_mem c ihS

/-- Quotient representatives and a scalar ideal span every represented
operator. No choice of a quotient basis or splitting is needed. -/
theorem representation_mem_scalarOperatorSpan
    (ρ : A →ₗ⁅k⁆ Module.End k M) (I : LieIdeal k A) (Q : κ → A)
    (hspan : Submodule.span k (Set.range Q) ⊔ I.toSubmodule = ⊤)
    (hscalar : ∀ Z : I, ∃ c : k, ρ (Z : A) = c • (LinearMap.id : Module.End k M))
    (X : A) : ρ X ∈ scalarOperatorSpan (fun i => ρ (Q i)) := by
  let P : Submodule k A :=
    (scalarOperatorSpan (fun i => ρ (Q i))).comap ρ.toLinearMap
  have hQ : Submodule.span k (Set.range Q) ≤ P := by
    apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    exact operator_mem_scalarOperatorSpan (fun j => ρ (Q j)) i
  have hI : I.toSubmodule ≤ P := by
    intro z hz
    obtain ⟨c,hc⟩ := hscalar ⟨z,hz⟩
    change ρ z ∈ scalarOperatorSpan (fun i => ρ (Q i))
    rw [hc]
    exact (scalarOperatorSpan (fun i => ρ (Q i))).smul_mem c
      (id_mem_scalarOperatorSpan _)
  have htop : (⊤ : Submodule k A) ≤ P := by
    rw [← hspan]
    exact sup_le hQ hI
  exact htop (Submodule.mem_top : X ∈ (⊤ : Submodule k A))

/-- The commutator relation has coefficients in the ground field and
allows an identity term. -/
theorem commutator_mem_scalarOperatorSpan
    (ρ : A →ₗ⁅k⁆ Module.End k M) (I : LieIdeal k A) (Q : κ → A)
    (hspan : Submodule.span k (Set.range Q) ⊔ I.toSubmodule = ⊤)
    (hscalar : ∀ Z : I, ∃ c : k, ρ (Z : A) = c • (LinearMap.id : Module.End k M))
    (i j : κ) : ⁅ρ (Q i),ρ (Q j)⁆ ∈ scalarOperatorSpan (fun t => ρ (Q t)) := by
  rw [← ρ.map_lie]
  exact representation_mem_scalarOperatorSpan ρ I Q hspan hscalar ⁅Q i,Q j⁆

/-- Explicit associative-algebra form for the ordered-word reduction. -/
theorem commutator_mem_span_one_operators
    (ρ : A →ₗ⁅k⁆ Module.End k M) (I : LieIdeal k A) (Q : κ → A)
    (hspan : Submodule.span k (Set.range Q) ⊔ I.toSubmodule = ⊤)
    (hscalar : ∀ Z : I, ∃ c : k, ρ (Z : A) = c • (LinearMap.id : Module.End k M))
    (i j : κ) :
    ρ (Q i) * ρ (Q j) - ρ (Q j) * ρ (Q i) ∈
      Submodule.span k (({1} : Set (Module.End k M)) ∪ Set.range (fun t => ρ (Q t))) :=
  commutator_mem_scalarOperatorSpan ρ I Q hspan hscalar i j

/-- The elements whose represented operators preserve a subspace form a
Lie subalgebra. -/
def representationStabilizer (ρ : A →ₗ⁅k⁆ Module.End k M) (W : Submodule k M) :
    LieSubalgebra k A where
  carrier := {X | ∀ z ∈ W, ρ X z ∈ W}
  zero_mem' := by
    intro z hz
    simpa only [map_zero,LinearMap.zero_apply] using W.zero_mem
  add_mem' := by
    intro X Y hX hY z hz
    simpa only [map_add,LinearMap.add_apply] using W.add_mem (hX z hz) (hY z hz)
  smul_mem' := by
    intro c X hX z hz
    simpa only [map_smul,LinearMap.smul_apply] using W.smul_mem c (hX z hz)
  lie_mem' := by
    intro X Y hX hY z hz
    rw [ρ.map_lie]
    change ρ X (ρ Y z) - ρ Y (ρ X z) ∈ W
    exact W.sub_mem (hX _ (hY z hz)) (hY _ (hX z hz))

/-- Stability under a Lie-generating family implies stability under the
entire represented algebra, including in infinite dimension. -/
theorem operatorStable_of_lieSpan_eq_top
    (ρ : A →ₗ⁅k⁆ Module.End k M) (X : ι → A)
    (hgen : LieSubalgebra.lieSpan k A (Set.range X) = ⊤)
    (W : Submodule k M) (hW : OperatorStable (fun i => ρ (X i)) W) :
    OperatorStable (fun a : A => ρ a) W := by
  have hle : LieSubalgebra.lieSpan k A (Set.range X) ≤ representationStabilizer ρ W := by
    apply LieSubalgebra.lieSpan_le.mpr
    rintro x ⟨i,rfl⟩
    exact hW i
  rw [hgen] at hle
  intro a z hz
  exact hle (LieSubalgebra.mem_top a) z hz

theorem operatorStable_of_quotient_representatives
    (ρ : A →ₗ⁅k⁆ Module.End k M) (I : LieIdeal k A) (Q : κ → A)
    (hspan : Submodule.span k (Set.range Q) ⊔ I.toSubmodule = ⊤)
    (hscalar : ∀ Z : I, ∃ c : k, ρ (Z : A) = c • (LinearMap.id : Module.End k M))
    (W : Submodule k M) (hW : OperatorStable (fun i => ρ (Q i)) W) :
    OperatorStable (fun a : A => ρ a) W := by
  intro a z hz
  exact apply_mem_of_mem_scalarOperatorSpan (fun i => ρ (Q i)) W hW
    (representation_mem_scalarOperatorSpan ρ I Q hspan hscalar a) hz

theorem operatorStable_iff_quotient_representatives
    (ρ : A →ₗ⁅k⁆ Module.End k M) (I : LieIdeal k A) (Q : κ → A)
    (hspan : Submodule.span k (Set.range Q) ⊔ I.toSubmodule = ⊤)
    (hscalar : ∀ Z : I, ∃ c : k, ρ (Z : A) = c • (LinearMap.id : Module.End k M))
    (X : ι → A) (hgen : LieSubalgebra.lieSpan k A (Set.range X) = ⊤)
    (W : Submodule k M) :
    OperatorStable (fun i => ρ (X i)) W ↔ OperatorStable (fun j => ρ (Q j)) W := by
  constructor
  · intro hW j z hz
    exact operatorStable_of_lieSpan_eq_top ρ X hgen W hW (Q j) z hz
  · intro hW i z hz
    exact operatorStable_of_quotient_representatives ρ I Q hspan hscalar W hW (X i) z hz

/-- All seed sets have identical operator-word spans for the original
Lie generators and the quotient representatives. -/
theorem operatorSpan_eq_quotient_representatives
    (ρ : A →ₗ⁅k⁆ Module.End k M) (I : LieIdeal k A) (Q : κ → A)
    (hspan : Submodule.span k (Set.range Q) ⊔ I.toSubmodule = ⊤)
    (hscalar : ∀ Z : I, ∃ c : k, ρ (Z : A) = c • (LinearMap.id : Module.End k M))
    (X : ι → A) (hgen : LieSubalgebra.lieSpan k A (Set.range X) = ⊤)
    (R : Set M) :
    operatorSpan (fun i => ρ (X i)) R = operatorSpan (fun j => ρ (Q j)) R := by
  apply le_antisymm
  · apply operatorSpan_le_of_stable
    · exact fun r hr => residual_mem_operatorSpan _ _ hr
    · exact (operatorStable_iff_quotient_representatives ρ I Q hspan hscalar X hgen _).mpr
        (operatorSpan_stable _ _)
  · apply operatorSpan_le_of_stable
    · exact fun r hr => residual_mem_operatorSpan _ _ hr
    · exact (operatorStable_iff_quotient_representatives ρ I Q hspan hscalar X hgen _).mp
        (operatorSpan_stable _ _)

end
end Closure.ScalarQuotientOperators
