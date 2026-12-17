module

public import Closure.AbelianScalarCoordinates
public import Mathlib.Algebra.Lie.OfAssociative

@[expose] public section

/-!
# Scalar operators induced by an actual ideal

The normalizing coefficient gives the operator `g ↦ ρ X g + a_X * g`.
Its Lie representation law and its agreement with the actual adjoint
action follow from the represented derivations. No finite-dimensionality
or faithfulness assumption is needed for these identities.
-/

namespace Closure.AbelianScalar

noncomputable section

open Closure.Tangent Closure.IdealWords Closure.CharacterGeneration

variable {k F A : Type*} [Field k] [Field F] [Algebra k F]
  [LieRing A] [LieAlgebra k A]

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Coordinates

variable {ρ : A →ₗ⁅k⁆ Derivation k F F} {J : LieIdeal k A}
  (C : Coordinates ρ J)

theorem normalizingCoefficient_add (X Y : A) :
    C.normalizingCoefficient (X + Y) =
      C.normalizingCoefficient X + C.normalizingCoefficient Y := by
  have h : idealAdjoint J (X + Y) C.base =
      idealAdjoint J X C.base + idealAdjoint J Y C.base := by
    apply Subtype.ext
    exact add_lie X Y (C.base : A)
  exact (congrArg C.coefficient h).trans (C.coefficient.map_add _ _)

theorem normalizingCoefficient_smul (c : k) (X : A) :
    C.normalizingCoefficient (c • X) = c • C.normalizingCoefficient X := by
  have h : idealAdjoint J (c • X) C.base = c • idealAdjoint J X C.base := by
    apply Subtype.ext
    exact smul_lie c X (C.base : A)
  exact (congrArg C.coefficient h).trans (C.coefficient.map_smul c _)

/-- The concrete scalar differential operator. -/
def scalarOperator (X : A) : Module.End k F :=
  (ρ X).toLinearMap + LinearMap.mulLeft k (C.normalizingCoefficient X)

@[simp] theorem scalarOperator_apply (X : A) (g : F) :
    C.scalarOperator X g = (ρ X) g + C.normalizingCoefficient X * g := rfl

/-- The scalar operator is exactly the adjoint action in coordinates. -/
theorem scalarOperator_coefficient (X : A) (Z : J) :
    C.scalarOperator X (C.coefficient Z) =
      C.coefficient (idealAdjoint J X Z) := by
  apply tangent_multiplier_injective C.direction_ne_zero
  calc
    C.scalarOperator X (C.coefficient Z) • C.direction =
        ⁅ρ X, C.coefficient Z • C.direction⁆ :=
      (normalizer_tangent_action C.direction (ρ X)
        (C.normalizingCoefficient X) (C.coefficient Z)
        (C.normalizingCoefficient_spec X)).symm
    _ = ρ (idealAdjoint J X Z : A) := by
      have hZ : ρ (Z : A) = C.coefficient Z • C.direction := C.coefficient_spec Z
      rw [← hZ]
      exact (ρ.map_lie X (Z : A)).symm
    _ = C.coefficient (idealAdjoint J X Z) • C.direction :=
      C.coefficient_spec (idealAdjoint J X Z)

/-- The normalizing coefficients satisfy the derivation cocycle law. -/
theorem normalizingCoefficient_lie (X Y : A) :
    C.normalizingCoefficient ⁅X,Y⁆ =
      (ρ X) (C.normalizingCoefficient Y) -
        (ρ Y) (C.normalizingCoefficient X) := by
  have h : idealAdjoint J ⁅X,Y⁆ C.base =
      idealAdjoint J X (idealAdjoint J Y C.base) -
        idealAdjoint J Y (idealAdjoint J X C.base) := by
    apply Subtype.ext
    exact lie_lie X Y (C.base : A)
  calc
    C.normalizingCoefficient ⁅X,Y⁆ =
        C.coefficient (idealAdjoint J X (idealAdjoint J Y C.base) -
          idealAdjoint J Y (idealAdjoint J X C.base)) := congrArg C.coefficient h
    _ = C.scalarOperator X (C.normalizingCoefficient Y) -
        C.scalarOperator Y (C.normalizingCoefficient X) := by
      rw [map_sub, ← C.scalarOperator_coefficient X (idealAdjoint J Y C.base),
        ← C.scalarOperator_coefficient Y (idealAdjoint J X C.base)]
      rfl
    _ = (ρ X) (C.normalizingCoefficient Y) -
        (ρ Y) (C.normalizingCoefficient X) := by
      simp only [scalarOperator_apply]
      ring

/-- A genuine representation on the ambient differential field. -/
def scalarAction : A →ₗ⁅k⁆ Module.End k F where
  toFun := C.scalarOperator
  map_add' X Y := by
    apply LinearMap.ext
    intro g
    change C.scalarOperator (X + Y) g = C.scalarOperator X g + C.scalarOperator Y g
    simp only [scalarOperator_apply, C.normalizingCoefficient_add, map_add,
      Derivation.add_apply]
    ring
  map_smul' c X := by
    apply LinearMap.ext
    intro g
    change C.scalarOperator (c • X) g = c • C.scalarOperator X g
    simp only [scalarOperator_apply, C.normalizingCoefficient_smul, map_smul,
      Derivation.smul_apply, smul_add, smul_mul_assoc]
  map_lie' {X Y} := by
    apply LinearMap.ext
    intro g
    change C.scalarOperator ⁅X,Y⁆ g =
      C.scalarOperator X (C.scalarOperator Y g) -
        C.scalarOperator Y (C.scalarOperator X g)
    simp only [scalarOperator_apply, C.normalizingCoefficient_lie, ρ.map_lie,
      Derivation.commutator_apply, map_add, Derivation.leibniz, smul_eq_mul]
    ring

@[simp] theorem scalarAction_apply (X : A) (g : F) :
    C.scalarAction X g = (ρ X) g + C.normalizingCoefficient X * g := rfl

theorem scalarAction_coefficient (X : A) (Z : J) :
    C.scalarAction X (C.coefficient Z) =
      C.coefficient (idealAdjoint J X Z) := C.scalarOperator_coefficient X Z

theorem scalarAction_mem_space (X : A) {g : F} (hg : g ∈ C.space) :
    C.scalarAction X g ∈ C.space := by
  obtain ⟨Z,rfl⟩ := hg
  rw [C.scalarAction_coefficient]
  exact C.coefficient_mem_space _

/-- Restriction to the scalar image of the ideal. -/
def spaceAction : A →ₗ⁅k⁆ Module.End k C.space where
  toFun X :=
    { toFun g := ⟨C.scalarAction X (g : F), C.scalarAction_mem_space X g.property⟩
      map_add' g h := by apply Subtype.ext; exact (C.scalarAction X).map_add _ _
      map_smul' c g := by apply Subtype.ext; exact (C.scalarAction X).map_smul c _ }
  map_add' X Y := by
    apply LinearMap.ext
    intro g
    apply Subtype.ext
    exact congrArg (fun T : Module.End k F => T (g : F)) (C.scalarAction.map_add X Y)
  map_smul' c X := by
    apply LinearMap.ext
    intro g
    apply Subtype.ext
    exact congrArg (fun T : Module.End k F => T (g : F)) (C.scalarAction.map_smul c X)
  map_lie' {X Y} := by
    apply LinearMap.ext
    intro g
    apply Subtype.ext
    exact congrArg (fun T : Module.End k F => T (g : F)) (C.scalarAction.map_lie X Y)

@[simp] theorem spaceAction_apply (X : A) (g : C.space) :
    (C.spaceAction X g : F) = (ρ X) (g : F) + C.normalizingCoefficient X * (g : F) := rfl

theorem coefficientEquiv_intertwines (hρ : Function.Injective ρ) (X : A) (Z : J) :
    C.coefficientEquiv hρ (idealAdjoint J X Z) =
      C.spaceAction X (C.coefficientEquiv hρ Z) := by
  apply Subtype.ext
  exact (C.scalarAction_coefficient X Z).symm

theorem normalizingCoefficient_mem_constants (habel : IsLieAbelian J) (X : A) :
    C.normalizingCoefficient X ∈ constantsField C.direction :=
  C.space_subset_constants habel (C.normalizingCoefficient_mem_space X)

/-- Normalizer derivations preserve the constants field, even before the
abelian hypothesis is imposed on the ideal. -/
theorem representedAction_mem_constants (X : A) {g : F}
    (hg : g ∈ constantsField C.direction) :
    (ρ X) g ∈ constantsField C.direction :=
  normalizer_preserves_constants C.direction (ρ X) (C.normalizingCoefficient X)
    (C.normalizingCoefficient_spec X) hg

theorem scalarAction_mem_constants (habel : IsLieAbelian J) (X : A) {g : F}
    (hg : g ∈ constantsField C.direction) :
    C.scalarAction X g ∈ constantsField C.direction :=
  (constantsField C.direction).add_mem (C.representedAction_mem_constants X hg)
    ((constantsField C.direction).mul_mem (C.normalizingCoefficient_mem_constants habel X) hg)

/-- The scalar representation restricted to the actual field of constants. -/
def constantsAction (habel : IsLieAbelian J) :
    A →ₗ⁅k⁆ Module.End k (constantsField C.direction) where
  toFun X :=
    { toFun g := ⟨C.scalarAction X (g : F), C.scalarAction_mem_constants habel X g.property⟩
      map_add' g h := by apply Subtype.ext; exact (C.scalarAction X).map_add _ _
      map_smul' c g := by apply Subtype.ext; exact (C.scalarAction X).map_smul c _ }
  map_add' X Y := by
    apply LinearMap.ext
    intro g
    apply Subtype.ext
    exact congrArg (fun T : Module.End k F => T (g : F)) (C.scalarAction.map_add X Y)
  map_smul' c X := by
    apply LinearMap.ext
    intro g
    apply Subtype.ext
    exact congrArg (fun T : Module.End k F => T (g : F)) (C.scalarAction.map_smul c X)
  map_lie' {X Y} := by
    apply LinearMap.ext
    intro g
    apply Subtype.ext
    exact congrArg (fun T : Module.End k F => T (g : F)) (C.scalarAction.map_lie X Y)

@[simp] theorem constantsAction_apply (habel : IsLieAbelian J) (X : A)
    (g : constantsField C.direction) :
    (C.constantsAction habel X g : F) =
      (ρ X) (g : F) + C.normalizingCoefficient X * (g : F) := rfl

theorem normalizingCoefficient_ideal_eq_zero (habel : IsLieAbelian J) (Z : J) :
    C.normalizingCoefficient (Z : A) = 0 := by
  apply tangent_multiplier_injective C.direction_ne_zero
  change C.normalizingCoefficient (Z : A) • C.direction = (0 : F) • C.direction
  rw [zero_smul, ← C.normalizingCoefficient_spec]
  exact image_lie_eq_zero (ρ := ρ) habel Z C.base

/-- A represented field parallel to the chosen direction acts by scalar
multiplication on every first integral. -/
theorem scalarAction_eq_mul_of_tangent (X : A) (f : F)
    (hX : ρ X = f • C.direction) {g : F}
    (hg : g ∈ constantsField C.direction) :
    C.scalarAction X g = C.normalizingCoefficient X * g := by
  rw [scalarAction_apply, hX, tangent_annihilates_constants C.direction f hg, zero_add]

theorem scalarAction_eq_mul_on_space_of_tangent (habel : IsLieAbelian J)
    (X : A) (f : F) (hX : ρ X = f • C.direction) {g : F} (hg : g ∈ C.space) :
    C.scalarAction X g = C.normalizingCoefficient X * g :=
  C.scalarAction_eq_mul_of_tangent X f hX (C.space_subset_constants habel hg)

/-- Every element of the abelian ideal acts trivially on all constants. -/
theorem scalarAction_ideal_eq_zero_on_constants (habel : IsLieAbelian J)
    (Z : J) {g : F} (hg : g ∈ constantsField C.direction) :
    C.scalarAction (Z : A) g = 0 := by
  rw [C.scalarAction_eq_mul_of_tangent (Z : A) (C.coefficient Z)
    (C.coefficient_spec Z) hg, C.normalizingCoefficient_ideal_eq_zero habel, zero_mul]

theorem scalarAction_ideal_eq_zero_on_space (habel : IsLieAbelian J)
    (Z : J) {g : F} (hg : g ∈ C.space) :
    C.scalarAction (Z : A) g = 0 :=
  C.scalarAction_ideal_eq_zero_on_constants habel Z (C.space_subset_constants habel hg)

theorem spaceAction_ideal_eq_zero (habel : IsLieAbelian J) (Z : J) :
    C.spaceAction (Z : A) = 0 := by
  apply LinearMap.ext
  intro g
  apply Subtype.ext
  exact C.scalarAction_ideal_eq_zero_on_space habel Z g.property

theorem constantsAction_ideal_eq_zero (habel : IsLieAbelian J) (Z : J) :
    C.constantsAction habel (Z : A) = 0 := by
  apply LinearMap.ext
  intro g
  apply Subtype.ext
  exact C.scalarAction_ideal_eq_zero_on_constants habel Z g.property

end Coordinates
end
end Closure.AbelianScalar
