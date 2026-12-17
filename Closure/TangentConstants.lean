module

public import Closure.TangentRationalExtension

@[expose] public section

/-!
# Constants-field linearity and restriction of normalizers
-/

namespace Closure.Tangent

noncomputable section

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The same differential operator, now linear over its actual constants. -/
def derivationOverConstants (δ : Derivation k F F) :
    Derivation (constantsField δ) F F where
  toFun := δ
  map_add' := map_add δ
  map_smul' u f := by
    have hu : δ (u : F) = 0 := u.property
    change δ ((u : F) * f) = (u : F) * δ f
    simp only [Derivation.leibniz, hu, smul_eq_mul, mul_zero, add_zero]
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' := δ.leibniz

@[simp] theorem derivationOverConstants_apply (δ : Derivation k F F) (f : F) :
    derivationOverConstants δ f = δ f := rfl

theorem derivationOverConstants_restrictScalars (δ : Derivation k F F) :
    (derivationOverConstants δ).restrictScalars k = δ := by
  apply Derivation.ext
  intro f
  rfl

/-- Rational tangent fields form an actual Lie algebra over the constants
field. Its bracket is inherited from derivations over that field. -/
def constantsTangentAlgebra (δ : Derivation k F F) :
    LieSubalgebra (constantsField δ) (Derivation (constantsField δ) F F) where
  carrier := {D | ∃ f : F, D = f • derivationOverConstants δ}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro D E ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f+g, by rw [add_smul]⟩
  smul_mem' := by
    rintro u D ⟨f,rfl⟩
    refine ⟨(u : F)*f, ?_⟩
    apply Derivation.ext
    intro g
    change (u : F) * (f * δ g) = ((u : F)*f) * δ g
    ring
  lie_mem' := by
    rintro D E ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f * δ g - g * δ f, tangent_bracket (derivationOverConstants δ) f g⟩

theorem constantsTangentAlgebra_restrictScalars (δ : Derivation k F F)
    (D : constantsTangentAlgebra δ) :
    ∃ f : F, ((D : Derivation (constantsField δ) F F).restrictScalars k) = f • δ := by
  obtain ⟨f,hf⟩ := D.property
  refine ⟨f, ?_⟩
  apply Derivation.ext
  intro g
  change (D : Derivation (constantsField δ) F F) g = f * δ g
  rw [hf]
  rfl

/-- Preservation of constants is the only condition needed to restrict an
ambient derivation to the constants subfield. -/
def restrictToConstants (δ X : Derivation k F F)
    (hX : ∀ u ∈ constantsField δ, X u ∈ constantsField δ) :
    Derivation k (constantsField δ) (constantsField δ) where
  toFun u := ⟨X (u : F), hX u u.property⟩
  map_add' u v := by apply Subtype.ext; exact map_add X _ _
  map_smul' a u := by apply Subtype.ext; exact X.map_smul a (u : F)
  map_one_eq_zero' := by apply Subtype.ext; exact X.map_one_eq_zero
  leibniz' u v := by apply Subtype.ext; exact X.leibniz (u : F) (v : F)

@[simp] theorem restrictToConstants_apply (δ X : Derivation k F F)
    (hX : ∀ u ∈ constantsField δ, X u ∈ constantsField δ) (u : constantsField δ) :
    ((restrictToConstants δ X hX u : constantsField δ) : F) = X (u : F) := rfl

def normalizerRestriction (δ X : Derivation k F F) (a : F) (h : ⁅X,δ⁆ = a • δ) :
    Derivation k (constantsField δ) (constantsField δ) :=
  restrictToConstants δ X (fun _ hu => normalizer_preserves_constants δ X a h hu)

theorem restriction_tangent_zero (δ : Derivation k F F) (f : F)
    (hX : ∀ u ∈ constantsField δ, (f • δ) u ∈ constantsField δ) :
    restrictToConstants δ (f • δ) hX = 0 := by
  apply Derivation.ext
  intro u
  apply Subtype.ext
  exact tangent_annihilates_constants δ f u.property

open Closure.Generic

/-- The induced action of the actual polynomial algebra on the rational
first-integral field. -/
def firstIntegralRestriction (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : ∀ X ∈ A, ∃ a : Poly k, ⁅X,V⁆ = a • V) :
    A →ₗ⁅k⁆ Derivation k (firstIntegrals V) (firstIntegrals V) where
  toFun X := restrictToConstants (rationalExtension V) (rationalExtension (X : PolyDer k))
    (by
      intro u hu
      obtain ⟨a,ha⟩ := hnorm X X.property
      exact polynomial_normalizer_preserves_firstIntegrals ha hu)
  map_add' X Y := by
    apply Derivation.ext
    intro u
    apply Subtype.ext
    change rationalExtension ((X : PolyDer k)+(Y : PolyDer k)) (u : ParamField k) = _
    rw [rationalExtension_add]
    rfl
  map_smul' a X := by
    apply Derivation.ext
    intro u
    apply Subtype.ext
    change rationalExtension (a • (X : PolyDer k)) (u : ParamField k) = _
    rw [rationalExtension_smul]
    rfl
  map_lie' {X Y} := by
    apply Derivation.ext
    intro u
    apply Subtype.ext
    change rationalExtension ⁅(X : PolyDer k),(Y : PolyDer k)⁆ (u : ParamField k) = _
    rw [rationalExtension_lie]
    rfl

@[simp] theorem firstIntegralRestriction_apply
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : ∀ X ∈ A, ∃ a : Poly k, ⁅X,V⁆ = a • V)
    (X : A) (u : firstIntegrals V) :
    ((firstIntegralRestriction A V hnorm X u : firstIntegrals V) : ParamField k) =
      rationalExtension (X : PolyDer k) (u : ParamField k) := rfl

/-- Every polynomial tangent field lies in the kernel of restriction. -/
theorem firstIntegralRestriction_tangent_zero
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : ∀ X ∈ A, ∃ a : Poly k, ⁅X,V⁆ = a • V)
    (X : A) (hX : ∃ f : Poly k, (X : PolyDer k) = f • V) :
    firstIntegralRestriction A V hnorm X = 0 := by
  obtain ⟨f,hf⟩ := hX
  apply Derivation.ext
  intro u
  apply Subtype.ext
  change rationalExtension (X : PolyDer k) (u : ParamField k) = 0
  rw [hf, rationalExtension_poly_smul]
  exact tangent_annihilates_constants (rationalExtension V) (parameterEmbedding k f) u.property

end
end Closure.Tangent
