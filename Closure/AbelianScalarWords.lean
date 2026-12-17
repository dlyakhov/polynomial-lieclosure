module

public import Closure.AbelianScalarAction

@[expose] public section

/-!
# Finite scalar generators transported from the actual ideal

Every mixed adjoint word has the same scalar coordinate as the
corresponding differential-operator word. The equality of stable spans
transports finite residual generation; no assumption of finite dimension
is used.
-/

namespace Closure.AbelianScalar

noncomputable section

open Closure.Tangent Closure.IdealWords Closure.CharacterGeneration

variable {k F A ι : Type*} [Field k] [Field F] [Algebra k F]
  [LieRing A] [LieAlgebra k A]

namespace Coordinates

variable {ρ : A →ₗ⁅k⁆ Derivation k F F} {J : LieIdeal k A}
  (C : Coordinates ρ J)

theorem coefficient_operatorWord (X : ι → A) (is : List ι) (Z : J) :
    C.coefficient (operatorWord (fun i => idealAdjoint J (X i)) is Z) =
      operatorWord (fun i => C.scalarAction (X i)) is (C.coefficient Z) :=
  operatorWord_intertwines C.coefficient _ _
    (fun i Z => (C.scalarAction_coefficient (X i) Z).symm) is Z

/-- Scalar coordinates commute with the entire operator-word span. -/
theorem coefficient_operatorSpan (X : ι → A) (R : Set J) :
    (operatorSpan (fun i => idealAdjoint J (X i)) R).map C.coefficient =
      operatorSpan (fun i => C.scalarAction (X i)) (C.coefficient '' R) :=
  operatorSpan_map C.coefficient _ _
    (fun i Z => (C.scalarAction_coefficient (X i) Z).symm) R

theorem scalar_operatorSpan_eq_space (X : ι → A) (R : Set J)
    (hgen : operatorSpan (fun i => idealAdjoint J (X i)) R = ⊤) :
    operatorSpan (fun i => C.scalarAction (X i)) (C.coefficient '' R) = C.space := by
  rw [← C.coefficient_operatorSpan, hgen, Submodule.map_top]
  rfl

/-- With a faithful representation, scalar stable generation is also
sufficient for generation of the original ideal. -/
theorem scalar_operatorSpan_eq_space_iff (hρ : Function.Injective ρ)
    (X : ι → A) (R : Set J) :
    operatorSpan (fun i => C.scalarAction (X i)) (C.coefficient '' R) = C.space ↔
      operatorSpan (fun i => idealAdjoint J (X i)) R = ⊤ := by
  constructor
  · intro h
    apply top_le_iff.mp
    intro Z hZ
    have hmem : C.coefficient Z ∈
        (operatorSpan (fun i => idealAdjoint J (X i)) R).map C.coefficient := by
      rw [C.coefficient_operatorSpan, h]
      exact C.coefficient_mem_space Z
    obtain ⟨W,hW,hWZ⟩ := Submodule.mem_map.mp hmem
    exact C.coefficient_injective hρ hWZ ▸ hW
  · exact C.scalar_operatorSpan_eq_space X R

theorem coefficientEquiv_operatorWord (hρ : Function.Injective ρ)
    (X : ι → A) (is : List ι) (Z : J) :
    C.coefficientEquiv hρ (operatorWord (fun i => idealAdjoint J (X i)) is Z) =
      operatorWord (fun i => C.spaceAction (X i)) is (C.coefficientEquiv hρ Z) :=
  operatorWord_intertwines (C.coefficientEquiv hρ).toLinearMap _ _
    (fun i Z => C.coefficientEquiv_intertwines hρ (X i) Z) is Z

theorem coefficientEquiv_operatorSpan (hρ : Function.Injective ρ)
    (X : ι → A) (R : Set J) :
    (operatorSpan (fun i => idealAdjoint J (X i)) R).map
        (C.coefficientEquiv hρ).toLinearMap =
      operatorSpan (fun i => C.spaceAction (X i)) (C.coefficientEquiv hρ '' R) :=
  operatorSpan_map (C.coefficientEquiv hρ).toLinearMap _ _
    (fun i Z => C.coefficientEquiv_intertwines hρ (X i) Z) R

theorem space_operatorSpan_eq_top (hρ : Function.Injective ρ)
    (X : ι → A) (R : Set J)
    (hgen : operatorSpan (fun i => idealAdjoint J (X i)) R = ⊤) :
    operatorSpan (fun i => C.spaceAction (X i)) (C.coefficientEquiv hρ '' R) = ⊤ := by
  rw [← C.coefficientEquiv_operatorSpan hρ, hgen, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (C.coefficientEquiv hρ).surjective

theorem finite_scalar_generators (X : ι → A) (R : Set J) (hR : R.Finite)
    (hgen : operatorSpan (fun i => idealAdjoint J (X i)) R = ⊤) :
    ∃ G₀ : Set F, G₀.Finite ∧ G₀ ⊆ C.space ∧
      operatorSpan (fun i => C.scalarAction (X i)) G₀ = C.space := by
  refine ⟨C.coefficient '' R, hR.image _, ?_, C.scalar_operatorSpan_eq_space X R hgen⟩
  rintro g ⟨Z,hZ,rfl⟩
  exact C.coefficient_mem_space Z

/-- Version accepting the residuals as actual elements of the ambient
Lie algebra, as produced by quotient-relation generation. -/
theorem finite_scalar_generators_of_adjointSpan (X : ι → A)
    (R : Set A) (hR : R.Finite) (hRJ : R ⊆ J)
    (hgen : adjointSpan (Set.range X) R = J.toSubmodule) :
    ∃ G₀ : Set F, G₀.Finite ∧ G₀ ⊆ C.space ∧
      operatorSpan (fun i => C.scalarAction (X i)) G₀ = C.space :=
  C.finite_scalar_generators X (liftResiduals J R)
    (liftResiduals_finite J R hR)
    (operatorSpan_liftResiduals_eq_top J X R hRJ hgen)

/-- In the abelian case the finite scalar residuals are actual first
integrals, and their operator words generate the full scalar ideal. -/
theorem finite_constant_generators_of_adjointSpan (habel : IsLieAbelian J)
    (X : ι → A) (R : Set A) (hR : R.Finite) (hRJ : R ⊆ J)
    (hgen : adjointSpan (Set.range X) R = J.toSubmodule) :
    ∃ G₀ : Set F, G₀.Finite ∧ G₀ ⊆ C.space ∧
      G₀ ⊆ constantsField C.direction ∧
      operatorSpan (fun i => C.scalarAction (X i)) G₀ = C.space := by
  obtain ⟨G₀,hfin,hsub,hspan⟩ :=
    C.finite_scalar_generators_of_adjointSpan X R hR hRJ hgen
  exact ⟨G₀,hfin,hsub,fun _ hg => C.space_subset_constants habel (hsub hg),hspan⟩

end Coordinates
end
end Closure.AbelianScalar
