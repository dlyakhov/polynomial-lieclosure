module

public import Closure.TangentConstantsSpan
public import Closure.TangentCoefficientAction
public import Closure.TangentRankObstruction
public import Closure.RankTwoNormalizer

@[expose] public section

/-!
# Actual normalizer actions on the constants-field tangent span

The ambient adjoint action is linear over the ground field and semilinear
over the first-integral field. No finite-dimensionality of the original
coefficient space is assumed.
-/

namespace Closure.TangentSpan

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

open Closure.Tangent Closure.DifferentialTangent

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

def normalizerCoefficientAction (X : Derivation k F F) (a : F) : F →ₗ[k] F :=
  X.toLinearMap + LinearMap.mulLeft k a

@[simp] theorem normalizerCoefficientAction_apply
    (X : Derivation k F F) (a f : F) :
    normalizerCoefficientAction X a f = X f + a*f := rfl

theorem normalizerCoefficientAction_smul
    (δ X : Derivation k F F) (a : F) (c : constantsField δ) (f : F) :
    normalizerCoefficientAction X a (c • f) =
      X (c : F)*f + c • normalizerCoefficientAction X a f := by
  change X ((c : F)*f) + a*((c : F)*f) = X (c : F)*f + (c : F)*(X f+a*f)
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

theorem normalizerCoefficientAction_preserves_span
    (δ X : Derivation k F F) (a : F) (hnorm : ⁅X,δ⁆ = a • δ)
    (W : Submodule k F)
    (hW : ∀ f ∈ W, normalizerCoefficientAction X a f ∈ W)
    {f : F} (hf : f ∈ constantsSpan δ W) :
    normalizerCoefficientAction X a f ∈ constantsSpan δ W := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact Submodule.subset_span (hW f hf)
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add f g hf hg ihf ihg =>
      rw [map_add]
      exact Submodule.add_mem _ ihf ihg
  | smul c f hf ih =>
      rw [normalizerCoefficientAction_smul]
      apply Submodule.add_mem
      · exact Submodule.smul_mem (constantsSpan δ W)
          (⟨X (c : F), normalizer_preserves_constants δ X a hnorm c.property⟩ :
            constantsField δ) hf
      · exact Submodule.smul_mem _ c ih

def coefficientSpanAction
    (δ X : Derivation k F F) (a : F) (hnorm : ⁅X,δ⁆ = a • δ)
    (W : Submodule k F)
    (hW : ∀ f ∈ W, normalizerCoefficientAction X a f ∈ W) :
    constantsSpan δ W →ₗ[k] constantsSpan δ W where
  toFun f := ⟨normalizerCoefficientAction X a f,
    normalizerCoefficientAction_preserves_span δ X a hnorm W hW f.property⟩
  map_add' f g := by
    apply Subtype.ext
    exact map_add (normalizerCoefficientAction X a) (f : F) (g : F)
  map_smul' c f := by
    apply Subtype.ext
    exact map_smul (normalizerCoefficientAction X a) c (f : F)

/-- Forgetting constants-field linearity gives an injective linear map into
the actual ambient derivations over the ground field. -/
def constantsLieSpanEmbedding (δ : Derivation k F F)
    (W : Submodule k F) (hW : BracketClosed δ W) :
    constantsLieSpan δ W hW →ₗ[k] Derivation k F F where
  toFun Z := (Z : Derivation (constantsField δ) F F).restrictScalars k
  map_add' Z U := by apply Derivation.ext; intro f; rfl
  map_smul' c Z := by apply Derivation.ext; intro f; rfl

theorem constantsLieSpanEmbedding_lie (δ : Derivation k F F)
    (W : Submodule k F) (hW : BracketClosed δ W)
    (Z U : constantsLieSpan δ W hW) :
    constantsLieSpanEmbedding δ W hW ⁅Z,U⁆ =
      ⁅constantsLieSpanEmbedding δ W hW Z, constantsLieSpanEmbedding δ W hW U⁆ := by
  apply Derivation.ext
  intro f
  rfl

theorem constantsLieSpanEmbedding_injective (δ : Derivation k F F)
    (W : Submodule k F) (hW : BracketClosed δ W) :
    Function.Injective (constantsLieSpanEmbedding δ W hW) := by
  intro Z U h
  apply Subtype.ext
  apply Derivation.ext
  intro f
  exact congrArg (fun D : Derivation k F F => D f) h

theorem constantsLieSpanEmbedding_smul (δ : Derivation k F F)
    (W : Submodule k F) (hW : BracketClosed δ W)
    (c : constantsField δ) (Z : constantsLieSpan δ W hW) :
    constantsLieSpanEmbedding δ W hW (c • Z : constantsLieSpan δ W hW) =
      (c : F) • constantsLieSpanEmbedding δ W hW Z := by
  apply Derivation.ext
  intro f
  rfl

theorem constantsLieSpanEmbedding_equiv {δ : Derivation k F F} (hδ : δ ≠ 0)
    (W : Submodule k F) (hW : BracketClosed δ W) (f : constantsSpan δ W) :
    constantsLieSpanEmbedding δ W hW (constantsSpanEquiv hδ W hW f) = (f : F) • δ := by
  apply Derivation.ext
  intro g
  rfl

/-- Explicit evaluation on the original coefficient subspace avoids
unfolding the inverse choices used in its range equivalence. -/
theorem constantsLieSpanEmbedding_coefficientsIntoSpan
    (δ : Derivation k F F) (W : Submodule k F) (hW : BracketClosed δ W) (f : W) :
    constantsLieSpanEmbedding δ W hW (coefficientsIntoSpan δ W hW f) =
      (f : F) • δ := by
  apply Derivation.ext
  intro g
  rfl

/-- The normalizer acts on the actual constants-field Lie algebra. -/
def constantsLieSpanAction
    {δ : Derivation k F F} (hδ : δ ≠ 0)
    (W : Submodule k F) (hW : BracketClosed δ W)
    (X : Derivation k F F) (a : F) (hnorm : ⁅X,δ⁆ = a • δ)
    (hstable : ∀ f ∈ W, normalizerCoefficientAction X a f ∈ W) :
    constantsLieSpan δ W hW →ₗ[k] constantsLieSpan δ W hW :=
  (constantsSpanEquiv hδ W hW).restrictScalars k |>.toLinearMap |>.comp
    ((coefficientSpanAction δ X a hnorm W hstable).comp
      ((constantsSpanEquiv hδ W hW).symm.restrictScalars k).toLinearMap)

theorem constantsLieSpanAction_equiv
    {δ : Derivation k F F} (hδ : δ ≠ 0)
    (W : Submodule k F) (hW : BracketClosed δ W)
    (X : Derivation k F F) (a : F) (hnorm : ⁅X,δ⁆ = a • δ)
    (hstable : ∀ f ∈ W, normalizerCoefficientAction X a f ∈ W)
    (f : constantsSpan δ W) :
    constantsLieSpanAction hδ W hW X a hnorm hstable
      (constantsSpanEquiv hδ W hW f) =
      constantsSpanEquiv hδ W hW (coefficientSpanAction δ X a hnorm W hstable f) := by
  simp only [constantsLieSpanAction, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply, LinearEquiv.symm_apply_apply]

theorem constantsLieSpanAction_intertwines
    {δ : Derivation k F F} (hδ : δ ≠ 0)
    (W : Submodule k F) (hW : BracketClosed δ W)
    (X : Derivation k F F) (a : F) (hnorm : ⁅X,δ⁆ = a • δ)
    (hstable : ∀ f ∈ W, normalizerCoefficientAction X a f ∈ W)
    (Z : constantsLieSpan δ W hW) :
    constantsLieSpanEmbedding δ W hW
      (constantsLieSpanAction hδ W hW X a hnorm hstable Z) =
      ⁅X, constantsLieSpanEmbedding δ W hW Z⁆ := by
  obtain ⟨f,rfl⟩ := (constantsSpanEquiv hδ W hW).surjective Z
  rw [constantsLieSpanAction_equiv, constantsLieSpanEmbedding_equiv,
    constantsLieSpanEmbedding_equiv]
  exact (normalizer_tangent_action δ X a (f : F) hnorm).symm

/-- The actual normalizer action satisfies both semilinear Leibniz rules. -/
theorem constantsLieSpanAction_semilinear
    {δ : Derivation k F F} (hδ : δ ≠ 0)
    (W : Submodule k F) (hW : BracketClosed δ W)
    (X : Derivation k F F) (a : F) (hnorm : ⁅X,δ⁆ = a • δ)
    (hstable : ∀ f ∈ W, normalizerCoefficientAction X a f ∈ W) :
    Closure.RankTwo.IsSemilinearLieDerivation
      (normalizerRestriction δ X a hnorm)
      (constantsLieSpanAction hδ W hW X a hnorm hstable) := by
  constructor
  · intro c Z
    apply constantsLieSpanEmbedding_injective δ W hW
    rw [constantsLieSpanAction_intertwines, constantsLieSpanEmbedding_smul,
      derivation_bracket_smul_right, map_add,
      constantsLieSpanEmbedding_smul, constantsLieSpanEmbedding_smul,
      constantsLieSpanAction_intertwines]
    rfl
  · intro Z U
    apply constantsLieSpanEmbedding_injective δ W hW
    rw [constantsLieSpanAction_intertwines, constantsLieSpanEmbedding_lie,
      map_add, constantsLieSpanEmbedding_lie, constantsLieSpanEmbedding_lie,
      constantsLieSpanAction_intertwines, constantsLieSpanAction_intertwines]
    exact leibniz_lie X _ _

open Closure.Generic

/-- Polynomial tangent coefficients are preserved by the rational
normalizer operator induced by every element of the original algebra. -/
theorem polynomial_normalizer_preserves_coefficients
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (X : A) :
    ∀ f ∈ tangentRationalCoefficients A V,
      normalizerCoefficientAction (rationalExtension (X : PolyDer k))
        (parameterEmbedding k (normalizingCoefficient A V hnorm X)) f ∈
          tangentRationalCoefficients A V := by
  rintro f ⟨p,hp,rfl⟩
  refine ⟨coefficientAction A V hnorm X p,
    coefficientAction_preserves_tangentCoefficients A V hnorm X hp, ?_⟩
  simp only [AlgHom.toLinearMap_apply, normalizerCoefficientAction_apply,
    coefficientAction_apply, map_add, map_mul, rationalExtension_embedding]

/-- The actual constants-field tangent Lie algebra of a polynomial algebra. -/
abbrev polynomialConstantsLieSpan (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) :=
  constantsLieSpan (rationalExtension V) (tangentRationalCoefficients A V)
    (tangentRationalCoefficients_bracketClosed A V)

def polynomialSpanAction
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) (hV : V ≠ 0)
    (hnorm : NormalizedBy A V) (X : A) :
    polynomialConstantsLieSpan A V →ₗ[k] polynomialConstantsLieSpan A V :=
  constantsLieSpanAction (rationalExtension_ne_zero hV)
    (tangentRationalCoefficients A V) (tangentRationalCoefficients_bracketClosed A V)
    (rationalExtension (X : PolyDer k))
    (parameterEmbedding k (normalizingCoefficient A V hnorm X))
    (rationalExtension_normalizes (normalizingCoefficient_spec A V hnorm X))
    (polynomial_normalizer_preserves_coefficients A V hnorm X)

theorem polynomialSpanAction_semilinear
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) (hV : V ≠ 0)
    (hnorm : NormalizedBy A V) (X : A) :
    Closure.RankTwo.IsSemilinearLieDerivation
      (show Derivation k (constantsField (rationalExtension V))
        (constantsField (rationalExtension V)) from firstIntegralRestriction A V hnorm X)
      (polynomialSpanAction A V hV hnorm X) := by
  exact constantsLieSpanAction_semilinear (rationalExtension_ne_zero hV)
    (tangentRationalCoefficients A V) (tangentRationalCoefficients_bracketClosed A V)
    (rationalExtension (X : PolyDer k))
    (parameterEmbedding k (normalizingCoefficient A V hnorm X))
    (rationalExtension_normalizes (normalizingCoefficient_spec A V hnorm X))
    (polynomial_normalizer_preserves_coefficients A V hnorm X)

end
end Closure.TangentSpan
