module

public import Closure.GenericPrimitiveNormalization

@[expose] public section

/-!
# Polynomial tangent fields and their normalizer

The tangent space consists of actual polynomial multiples of a fixed field.
For a primitive field this is exactly the kernel of the coefficient determinant.
The normalizer is a Lie subalgebra, so normalization of generators extends to
the Lie algebra they generate.
-/

namespace Closure.Tangent

noncomputable section

open MvPolynomial Closure.Generic

variable {k : Type*} [Field k]

def IsTangent (V D : PolyDer k) : Prop := ∃ f : Poly k, D = f • V

def Normalizes (D V : PolyDer k) : Prop := IsTangent V ⁅D,V⁆

theorem polynomial_tangent_bracket (V : PolyDer k) (f g : Poly k) :
    ⁅f • V, g • V⁆ = (f * V g - g * V f) • V := by
  apply Derivation.ext
  intro h
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul,
    Derivation.leibniz]
  ring

theorem normalizer_action {D V : PolyDer k} {a : Poly k}
    (ha : ⁅D,V⁆ = a • V) (f : Poly k) :
    ⁅D,f • V⁆ = (D f + a * f) • V := by
  rw [bracket_poly_smul, ha]
  simp only [smul_smul, ← add_smul]
  congr 1
  ring

theorem normalizer_bracket {D E V : PolyDer k} {a b : Poly k}
    (ha : ⁅D,V⁆ = a • V) (hb : ⁅E,V⁆ = b • V) :
    ⁅⁅D,E⁆,V⁆ = (D b - E a) • V := by
  have hj : ⁅⁅D,E⁆,V⁆ = ⁅D,⁅E,V⁆⁆ - ⁅E,⁅D,V⁆⁆ := by
    apply Derivation.ext
    intro f
    simp only [Derivation.commutator_apply, Derivation.sub_apply, map_sub]
    ring
  rw [hj, hb, ha, normalizer_action ha, normalizer_action hb]
  apply Derivation.ext
  intro f
  simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
  ring

def tangentSubspace (V : PolyDer k) : Submodule k (PolyDer k) where
  carrier := {D | IsTangent V D}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro D E ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f+g, (add_smul f g V).symm⟩
  smul_mem' := by
    rintro c D ⟨f,rfl⟩
    exact ⟨c • f, (smul_assoc c f V).symm⟩

@[simp] theorem mem_tangentSubspace (V D : PolyDer k) :
    D ∈ tangentSubspace V ↔ IsTangent V D := Iff.rfl

def tangentAlgebra (V : PolyDer k) : LieSubalgebra k (PolyDer k) where
  toSubmodule := tangentSubspace V
  lie_mem' := by
    rintro D E ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f * V g - g * V f, polynomial_tangent_bracket V f g⟩

def normalizerAlgebra (V : PolyDer k) : LieSubalgebra k (PolyDer k) where
  carrier := {D | Normalizes D V}
  zero_mem' := by
    refine ⟨0, ?_⟩
    apply Derivation.ext
    intro f
    simp [Derivation.commutator_apply]
  add_mem' := by
    rintro D E ⟨a,ha⟩ ⟨b,hb⟩
    have he : ⁅D+E,V⁆ = ⁅D,V⁆ + ⁅E,V⁆ := by
      apply Derivation.ext
      intro f
      simp only [Derivation.commutator_apply, Derivation.add_apply, map_add]
      ring
    exact ⟨a+b, by rw [he, ha, hb, add_smul]⟩
  smul_mem' := by
    rintro c D ⟨a,ha⟩
    refine ⟨c • a, ?_⟩
    have he : ⁅c • D,V⁆ = c • ⁅D,V⁆ := by
      apply Derivation.ext
      intro f
      simp [Derivation.commutator_apply, Derivation.smul_apply, smul_sub]
    rw [he, ha, smul_assoc]
  lie_mem' := by
    rintro D E ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨D b - E a, normalizer_bracket ha hb⟩

@[simp] theorem mem_normalizerAlgebra (V D : PolyDer k) :
    D ∈ normalizerAlgebra V ↔ Normalizes D V := Iff.rfl

theorem tangent_le_normalizer (V : PolyDer k) : tangentAlgebra V ≤ normalizerAlgebra V := by
  rintro D ⟨f,rfl⟩
  refine ⟨-V f, ?_⟩
  have he := polynomial_tangent_bracket V f 1
  simpa using he

theorem tangent_iff_determinant_eq_zero {V D : PolyDer k} (hV : PrimitiveField V) :
    IsTangent V D ↔ polynomialDeterminant V D = 0 := by
  constructor
  · rintro ⟨f,rfl⟩
    simp only [polynomialDeterminant, Derivation.smul_apply, smul_eq_mul]
    ring
  · exact hV.multiple_of_determinant_zero

theorem polynomial_smul_injective {V : PolyDer k} (hV : V ≠ 0) :
    Function.Injective (fun f : Poly k => f • V) := by
  intro f g hfg
  rcases field_coefficients_ne_zero hV with h0 | h1
  · have he := congrArg (fun D : PolyDer k => D (X 0)) hfg
    exact mul_right_cancel₀ h0 he
  · have he := congrArg (fun D : PolyDer k => D (X 1)) hfg
    exact mul_right_cancel₀ h1 he

theorem normalizer_coefficient_unique {D V : PolyDer k} (hV : V ≠ 0)
    {a b : Poly k} (ha : ⁅D,V⁆ = a • V) (hb : ⁅D,V⁆ = b • V) : a = b :=
  polynomial_smul_injective hV (ha.symm.trans hb)

theorem generated_normalizes (V : PolyDer k) (S : Set (PolyDer k))
    (hS : ∀ D ∈ S, Normalizes D V) :
    ∀ D ∈ LieSubalgebra.lieSpan k (PolyDer k) S, Normalizes D V := by
  have hs : LieSubalgebra.lieSpan k (PolyDer k) S ≤ normalizerAlgebra V :=
    LieSubalgebra.lieSpan_le.mpr hS
  exact fun D hD => hs hD

end
end Closure.Tangent
