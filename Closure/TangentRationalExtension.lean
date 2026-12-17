module

public import Closure.TangentRational

@[expose] public section

/-!
# Extending polynomial fields to the actual rational function field

The extension is the sum of coefficient multiples of the localized partial
derivatives constructed in Stage 5. Agreement on the polynomial ring implies
agreement on its fraction field by the quotient rule.
-/

namespace Closure.Tangent

noncomputable section

open MvPolynomial Closure.Generic

variable {k : Type*} [Field k]

abbrev RationalDerivation (k : Type*) [Field k] :=
  Derivation k (ParamField k) (ParamField k)

def rationalExtension (V : PolyDer k) : RationalDerivation k :=
  ∑ i : Fin 2, rationalCoefficients V i • parameterPartial k i

@[simp] theorem rationalExtension_genericPoint (V : PolyDer k) (j : Fin 2) :
    rationalExtension V (genericPoint k j) = rationalCoefficients V j := by
  fin_cases j <;> simp [rationalExtension, Fin.sum_univ_two,
    Derivation.smul_apply, smul_eq_mul]

/-- The constructed rational derivation extends the original polynomial one. -/
@[simp] theorem rationalExtension_embedding (V : PolyDer k) (f : Poly k) :
    rationalExtension V (parameterEmbedding k f) = parameterEmbedding k (V f) := by
  rw [derivation_apply_two V f]
  simp only [rationalExtension, Fin.sum_univ_two, Derivation.add_apply,
    Derivation.smul_apply, parameterPartial_embedding, rationalCoefficients,
    smul_eq_mul, map_add, map_mul]

theorem rationalDerivation_ext {D E : RationalDerivation k}
    (h : ∀ f : Poly k, D (parameterEmbedding k f) = E (parameterEmbedding k f)) : D = E := by
  apply Derivation.ext
  intro z
  obtain ⟨f,g,hg,rfl⟩ := IsFractionRing.div_surjective (Poly k) z
  change D (parameterEmbedding k f / parameterEmbedding k g) =
    E (parameterEmbedding k f / parameterEmbedding k g)
  rw [Derivation.leibniz_div, Derivation.leibniz_div, h f, h g]

theorem rationalExtension_injective : Function.Injective (rationalExtension (k := k)) := by
  intro V W h
  apply MvPolynomial.derivation_ext
  intro i
  apply parameterEmbedding_injective k
  have hi := congrArg (fun D : RationalDerivation k => D (genericPoint k i)) h
  simpa only [rationalExtension_genericPoint, rationalCoefficients] using hi

@[simp] theorem rationalExtension_zero : rationalExtension (0 : PolyDer k) = 0 := by
  apply rationalDerivation_ext
  intro f
  simp

theorem rationalExtension_ne_zero {V : PolyDer k} (hV : V ≠ 0) : rationalExtension V ≠ 0 := by
  intro hz
  exact hV (rationalExtension_injective (hz.trans rationalExtension_zero.symm))

@[simp] theorem rationalExtension_add (V W : PolyDer k) :
    rationalExtension (V+W) = rationalExtension V + rationalExtension W := by
  apply rationalDerivation_ext
  intro f
  simp

@[simp] theorem rationalExtension_smul (a : k) (V : PolyDer k) :
    rationalExtension (a • V) = a • rationalExtension V := by
  apply rationalDerivation_ext
  intro f
  simp

theorem rationalExtension_poly_smul (f : Poly k) (V : PolyDer k) :
    rationalExtension (f • V) = parameterEmbedding k f • rationalExtension V := by
  apply rationalDerivation_ext
  intro g
  simp only [rationalExtension_embedding, Derivation.smul_apply, smul_eq_mul, map_mul]

@[simp] theorem rationalExtension_lie (V W : PolyDer k) :
    rationalExtension ⁅V,W⁆ = ⁅rationalExtension V, rationalExtension W⁆ := by
  apply rationalDerivation_ext
  intro f
  simp only [rationalExtension_embedding, Derivation.commutator_apply, map_sub]

/-- Extension is an injective Lie algebra homomorphism over the input field. -/
def rationalExtensionHom : PolyDer k →ₗ⁅k⁆ RationalDerivation k where
  toFun := rationalExtension
  map_add' := rationalExtension_add
  map_smul' := rationalExtension_smul
  map_lie' {V W} := rationalExtension_lie V W

/-- Polynomial normalization carries over to the fraction field. -/
theorem rationalExtension_normalizes {X V : PolyDer k} {a : Poly k}
    (h : ⁅X,V⁆ = a • V) :
    ⁅rationalExtension X, rationalExtension V⁆ =
      parameterEmbedding k a • rationalExtension V := by
  rw [← rationalExtension_lie, h, rationalExtension_poly_smul]

/-- The actual rational first-integral field of a polynomial direction. -/
def firstIntegrals (V : PolyDer k) : IntermediateField k (ParamField k) :=
  constantsField (rationalExtension V)

theorem polynomial_normalizer_preserves_firstIntegrals {X V : PolyDer k} {a : Poly k}
    (h : ⁅X,V⁆ = a • V) {u : ParamField k} (hu : u ∈ firstIntegrals V) :
    rationalExtension X u ∈ firstIntegrals V :=
  normalizer_preserves_constants (rationalExtension V) (rationalExtension X)
    (parameterEmbedding k a) (rationalExtension_normalizes h) hu

theorem rational_tangent_commute_iff {V : PolyDer k} (hV : V ≠ 0)
    (f g : ParamField k) (hf : f ≠ 0) :
    ⁅f • rationalExtension V, g • rationalExtension V⁆ = 0 ↔ g/f ∈ firstIntegrals V :=
  tangent_commute_iff_ratio_constant (rationalExtension_ne_zero hV) f g hf

end
end Closure.Tangent
