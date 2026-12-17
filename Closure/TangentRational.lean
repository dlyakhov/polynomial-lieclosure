module

public import Closure.GenericPrimitiveNormalization
public import Mathlib.FieldTheory.IntermediateField.Basic

@[expose] public section

/-!
# Tangent fields over a differential field

The constants are the actual kernel of a derivation, equipped with its
intermediate-field structure. All bracket and quotient identities are proved
for concrete derivations.
-/

namespace Closure.Tangent

noncomputable section

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The field of constants of an actual derivation. -/
def constantsField (δ : Derivation k F F) : IntermediateField k F where
  carrier := {u | δ u = 0}
  zero_mem' := map_zero δ
  one_mem' := δ.map_one_eq_zero
  add_mem' {u v} hu hv := by
    change δ u = 0 at hu
    change δ v = 0 at hv
    change δ (u+v) = 0
    simp only [map_add, hu, hv, add_zero]
  mul_mem' {u v} hu hv := by
    change δ u = 0 at hu
    change δ v = 0 at hv
    change δ (u*v) = 0
    simp only [Derivation.leibniz, hu, hv, smul_zero, add_zero]
  algebraMap_mem' a := δ.map_algebraMap a
  inv_mem' u hu := by
    change δ u = 0 at hu
    change δ u⁻¹ = 0
    simp only [Derivation.leibniz_inv, hu, smul_zero]

@[simp] theorem mem_constantsField (δ : Derivation k F F) (u : F) :
    u ∈ constantsField δ ↔ δ u = 0 := Iff.rfl

theorem tangent_annihilates_constants (δ : Derivation k F F) (f : F)
    {u : F} (hu : u ∈ constantsField δ) : (f • δ) u = 0 := by
  change δ u = 0 at hu
  simp only [Derivation.smul_apply, hu, smul_zero]

theorem derivation_bracket_smul_right (X Y : Derivation k F F) (f : F) :
    ⁅X, f • Y⁆ = X f • Y + f • ⁅X,Y⁆ := by
  apply Derivation.ext
  intro g
  simp only [Derivation.commutator_apply, Derivation.smul_apply,
    Derivation.add_apply, smul_eq_mul, Derivation.leibniz]
  ring

theorem tangent_bracket (δ : Derivation k F F) (f g : F) :
    ⁅f • δ, g • δ⁆ = (f * δ g - g * δ f) • δ := by
  apply Derivation.ext
  intro u
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul,
    Derivation.leibniz]
  ring

theorem tangent_multiplier_injective {δ : Derivation k F F} (hδ : δ ≠ 0) :
    Function.Injective (fun f : F => f • δ) := smul_left_injective F hδ

theorem tangent_bracket_ratio (δ : Derivation k F F) (f g : F) (hf : f ≠ 0) :
    ⁅f • δ, g • δ⁆ = (f ^ 2 * δ (g / f)) • δ := by
  rw [tangent_bracket, Derivation.leibniz_div]
  congr 1
  simp only [smul_eq_mul]
  field_simp

/-- Commutation is exactly dependence over the constants field. -/
theorem tangent_commute_iff_ratio_constant {δ : Derivation k F F}
    (hδ : δ ≠ 0) (f g : F) (hf : f ≠ 0) :
    ⁅f • δ, g • δ⁆ = 0 ↔ g / f ∈ constantsField δ := by
  rw [tangent_bracket_ratio δ f g hf, smul_eq_zero, mem_constantsField]
  simp only [hδ, or_false, mul_eq_zero, pow_ne_zero 2 hf, false_or]

theorem tangent_bracket_constants (δ : Derivation k F F) (f g : F)
    (u v : constantsField δ) :
    ⁅((u : F) * f) • δ, ((v : F) * g) • δ⁆ =
      ((u : F) * (v : F)) • ⁅f • δ, g • δ⁆ := by
  have hu : δ (u : F) = 0 := u.property
  have hv : δ (v : F) = 0 := v.property
  rw [tangent_bracket, tangent_bracket]
  simp only [Derivation.leibniz, hu, hv, smul_eq_mul, mul_zero,
    add_zero, smul_smul]
  congr 1
  ring

/-- A normalizer preserves the actual field of constants. -/
theorem normalizer_preserves_constants (δ X : Derivation k F F) (a : F)
    (h : ⁅X,δ⁆ = a • δ) {u : F} (hu : u ∈ constantsField δ) :
    X u ∈ constantsField δ := by
  change δ u = 0 at hu
  change δ (X u) = 0
  have he := congrArg (fun D : Derivation k F F => D u) h
  simp only [Derivation.commutator_apply, Derivation.smul_apply, hu, map_zero,
    smul_zero, zero_sub, neg_eq_zero] at he
  exact he

theorem normalizer_tangent_action (δ X : Derivation k F F) (a f : F)
    (h : ⁅X,δ⁆ = a • δ) :
    ⁅X, f • δ⁆ = (X f + a * f) • δ := by
  rw [derivation_bracket_smul_right, h, smul_smul, ← add_smul, mul_comm f a]

end
end Closure.Tangent
