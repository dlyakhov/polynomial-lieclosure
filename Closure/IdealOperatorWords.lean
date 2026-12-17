module

public import Closure.TangentIdealGeneration
public import Closure.CharacterStableGeneration

@[expose] public section

/-!
# Adjoints on an actual ideal and their operator words

The intrinsic operator-word span inside a Lie ideal maps exactly to the
ambient adjoint-word span. This connects quotient residual generation
with finite stable generation of a scalar character kernel.
-/

namespace Closure.IdealWords

noncomputable section

open Closure.Tangent Closure.CharacterGeneration

variable {k A ι : Type*} [Field k] [LieRing A] [LieAlgebra k A]

/-- The actual adjoint action restricted to the ideal. -/
def idealAdjoint (I : LieIdeal k A) (x : A) : Module.End k I where
  toFun z := ⟨⁅x,(z : A)⁆,I.lie_mem z.property⟩
  map_add' z w := by apply Subtype.ext; exact lie_add x (z : A) (w : A)
  map_smul' c z := by apply Subtype.ext; exact lie_smul c x (z : A)

@[simp] theorem idealAdjoint_coe (I : LieIdeal k A) (x : A) (z : I) :
    (idealAdjoint I x z : A) = ⁅x,(z : A)⁆ := rfl

/-- The intrinsic and ambient notions of finite adjoint-word generation
agree, without making any choices of generator indices. -/
theorem map_operatorSpan_eq_adjointSpan (I : LieIdeal k A)
    (X : ι → A) (R : Set I) :
    (operatorSpan (fun i => idealAdjoint I (X i)) R).map I.toSubmodule.subtype =
      adjointSpan (Set.range X) ((fun z : I => (z : A)) '' R) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    apply operatorSpan_le_of_stable
    · intro r hr
      exact residual_mem_adjointSpan _ _ ⟨r,hr,rfl⟩
    · intro i z hz
      exact adjointSpan_generatorStable (Set.range X)
        ((fun z : I => (z : A)) '' R) (X i) ⟨i,rfl⟩ (z : A) hz
  · apply adjointSpan_le_of_stable
    · rintro r ⟨z,hz,rfl⟩
      exact Submodule.mem_map.mpr ⟨z,residual_mem_operatorSpan _ _ hz,rfl⟩
    · rintro x ⟨i,rfl⟩ y hy
      obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hy
      exact Submodule.mem_map.mpr
        ⟨idealAdjoint I (X i) z,operatorSpan_stable _ _ i z hz,rfl⟩

/-- Ambient generation of the entire ideal gives intrinsic operator
generation of its entire underlying vector space. -/
theorem operatorSpan_eq_top_of_adjointSpan_eq (I : LieIdeal k A)
    (X : ι → A) (R : Set I)
    (hgen : adjointSpan (Set.range X) ((fun z : I => (z : A)) '' R) =
      I.toSubmodule) :
    operatorSpan (fun i => idealAdjoint I (X i)) R = ⊤ := by
  apply top_le_iff.mp
  intro z hz
  have hzm : (z : A) ∈
      (operatorSpan (fun i => idealAdjoint I (X i)) R).map I.toSubmodule.subtype := by
    rw [map_operatorSpan_eq_adjointSpan, hgen]
    exact z.property
  obtain ⟨w,hw,hwz⟩ := Submodule.mem_map.mp hzm
  have hwz' : w = z := Subtype.ext hwz
  exact hwz' ▸ hw

/-- Residual elements recorded in the ambient algebra, regarded inside I. -/
def liftResiduals (I : LieIdeal k A) (R : Set A) : Set I :=
  (fun z : I => (z : A)) ⁻¹' R

theorem liftResiduals_finite (I : LieIdeal k A) (R : Set A) (hR : R.Finite) :
    (liftResiduals I R).Finite :=
  hR.preimage (Subtype.val_injective.injOn)

theorem image_liftResiduals (I : LieIdeal k A) (R : Set A) (hR : R ⊆ I) :
    (fun z : I => (z : A)) '' liftResiduals I R = R := by
  apply Set.Subset.antisymm
  · rintro z ⟨w,hw,rfl⟩
    exact hw
  · intro z hz
    exact ⟨⟨z,hR hz⟩,hz,rfl⟩

/-- Version accepting residuals in their original ambient representation. -/
theorem operatorSpan_liftResiduals_eq_top (I : LieIdeal k A)
    (X : ι → A) (R : Set A) (hR : R ⊆ I)
    (hgen : adjointSpan (Set.range X) R = I.toSubmodule) :
    operatorSpan (fun i => idealAdjoint I (X i)) (liftResiduals I R) = ⊤ := by
  apply operatorSpan_eq_top_of_adjointSpan_eq
  rw [image_liftResiduals I R hR]
  exact hgen

end
end Closure.IdealWords
