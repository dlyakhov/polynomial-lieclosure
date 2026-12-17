module

public import Closure.TangentPolynomial
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.Quotient

@[expose] public section

/-!
# The tangent ideal in a normalized polynomial Lie algebra

The ideal is constructed as an actual Lie ideal of the original algebra A.
Its scalar coefficient space is linearly equivalent to it when V is nonzero.
-/

namespace Closure.Tangent

noncomputable section

open Closure.Generic

variable {k : Type*} [Field k]

def NormalizedBy (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) : Prop :=
  ∀ D ∈ A, Normalizes D V

theorem normalizedBy_generated (V : PolyDer k) (S : Set (PolyDer k))
    (hS : ∀ D ∈ S, Normalizes D V) :
    NormalizedBy (LieSubalgebra.lieSpan k (PolyDer k) S) V :=
  generated_normalizes V S hS

/-- The intersection A ∩ k[x,y]V, equipped with its proved Lie ideal structure. -/
def tangentIdeal (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) : LieIdeal k A where
  toSubmodule := (tangentSubspace V).comap A.toSubmodule.subtype
  lie_mem {D E} hE := by
    change IsTangent V (E : PolyDer k) at hE
    obtain ⟨f,hf⟩ := hE
    obtain ⟨a,ha⟩ := hnorm (D : PolyDer k) D.property
    change IsTangent V ⁅(D : PolyDer k),(E : PolyDer k)⁆
    refine ⟨D.val f + a*f, ?_⟩
    rw [hf]
    exact normalizer_action ha f

@[simp] theorem mem_tangentIdeal (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (D : A) :
    D ∈ tangentIdeal A V hnorm ↔ IsTangent V (D : PolyDer k) := Iff.rfl

theorem tangentIdeal_ambient_eq_inf (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) :
    (tangentIdeal A V hnorm).toSubmodule.map A.toSubmodule.subtype =
      A.toSubmodule ⊓ tangentSubspace V := by
  ext D
  constructor
  · rintro ⟨E,hE,rfl⟩
    exact ⟨E.property,hE⟩
  · rintro ⟨hDA,hD⟩
    exact ⟨⟨D,hDA⟩,hD,rfl⟩

theorem tangentIdeal_lie_mem (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (D E : A) (hE : E ∈ tangentIdeal A V hnorm) :
    ⁅D,E⁆ ∈ tangentIdeal A V hnorm := (tangentIdeal A V hnorm).lie_mem hE

def polynomialMultiplier (V : PolyDer k) : Poly k →ₗ[k] PolyDer k where
  toFun f := f • V
  map_add' f g := add_smul f g V
  map_smul' c f := smul_assoc c f V

@[simp] theorem polynomialMultiplier_apply (V : PolyDer k) (f : Poly k) :
    polynomialMultiplier V f = f • V := rfl

def tangentCoefficients (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) :
    Submodule k (Poly k) := A.toSubmodule.comap (polynomialMultiplier V)

@[simp] theorem mem_tangentCoefficients (A : LieSubalgebra k (PolyDer k))
    (V : PolyDer k) (f : Poly k) : f ∈ tangentCoefficients A V ↔ f • V ∈ A := Iff.rfl

def coefficientsToIdeal (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) :
    tangentCoefficients A V →ₗ[k] tangentIdeal A V hnorm where
  toFun f := ⟨⟨f.val • V,f.property⟩,⟨f.val,rfl⟩⟩
  map_add' f g := by
    apply Subtype.ext
    apply Subtype.ext
    exact add_smul f.val g.val V
  map_smul' c f := by
    apply Subtype.ext
    apply Subtype.ext
    exact smul_assoc c f.val V

theorem coefficientsToIdeal_bijective (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V) :
    Function.Bijective (coefficientsToIdeal A V hnorm) := by
  constructor
  · intro f g hfg
    apply Subtype.ext
    apply polynomial_smul_injective hV
    exact congrArg (fun Y : tangentIdeal A V hnorm => ((Y : A) : PolyDer k)) hfg
  · intro Y
    obtain ⟨f,hf⟩ := Y.property
    have hAf : f ∈ tangentCoefficients A V := by
      change f • V ∈ A
      rw [← hf]
      exact Y.val.property
    refine ⟨⟨f,hAf⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hf.symm

/-- Scalar coefficient functions describe the actual ideal without redundancy. -/
def coefficientsEquivIdeal (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V) :
    tangentCoefficients A V ≃ₗ[k] tangentIdeal A V hnorm :=
  LinearEquiv.ofBijective (coefficientsToIdeal A V hnorm)
    (coefficientsToIdeal_bijective A V hV hnorm)

theorem tangentCoefficients_stable (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    {D : PolyDer k} (hDA : D ∈ A)
    {a : Poly k} (ha : ⁅D,V⁆ = a • V) {f : Poly k} (hf : f ∈ tangentCoefficients A V) :
    D f + a*f ∈ tangentCoefficients A V := by
  change (D f+a*f) • V ∈ A
  rw [← normalizer_action ha f]
  exact A.lie_mem hDA hf

theorem tangentCoefficients_bracket (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    {f g : Poly k} (hf : f ∈ tangentCoefficients A V) (hg : g ∈ tangentCoefficients A V) :
    f * V g - g * V f ∈ tangentCoefficients A V := by
  change (f * V g - g * V f) • V ∈ A
  rw [← polynomial_tangent_bracket V f g]
  exact A.lie_mem hf hg

theorem tangentCoefficients_finiteDimensional_iff (A : LieSubalgebra k (PolyDer k))
    (V : PolyDer k) (hV : V ≠ 0) (hnorm : NormalizedBy A V) :
    FiniteDimensional k (tangentCoefficients A V) ↔
      FiniteDimensional k (tangentIdeal A V hnorm) := by
  constructor
  · intro h
    let := h
    exact (coefficientsEquivIdeal A V hV hnorm).finiteDimensional
  · intro h
    let := h
    exact (coefficientsEquivIdeal A V hV hnorm).symm.finiteDimensional

theorem tangentCoefficients_finrank (A : LieSubalgebra k (PolyDer k))
    (V : PolyDer k) (hV : V ≠ 0) (hnorm : NormalizedBy A V) :
    Module.finrank k (tangentCoefficients A V) = Module.finrank k (tangentIdeal A V hnorm) :=
  (coefficientsEquivIdeal A V hV hnorm).finrank_eq

end
end Closure.Tangent
