module

public import Closure.TangentSpanNormalizer
public import Closure.AffineBaseSubspace
public import Closure.IdealOperatorWords

@[expose] public section

/-!
# The affine normal form of the actual polynomial tangent ideal

All maps below start with the actual polynomial ideal. Its constants-field
span admits the affine normal form at rank two, and the original algebra
acts through the semilinear normalizers constructed for rational derivations.
-/

namespace Closure.TangentRankTwo

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

open Closure.Generic Closure.Tangent Closure.DifferentialTangent
open Closure.TangentSpan Closure.RankTwo Closure.IdealWords

variable {k : Type*} [Field k]

abbrev TangentConstants (V : PolyDer k) := constantsField (rationalExtension V)
abbrev TangentLieSpan (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) :=
  polynomialConstantsLieSpan A V

theorem parameterEmbedding_linear_injective :
    Function.Injective (parameterEmbedding k).toLinearMap := by
  intro f g h
  exact parameterEmbedding_injective k h

/-- Rank two means the actual constants-field tangent span is affine.
The original polynomial algebra need not be finite dimensional. -/
theorem exists_affineBasis_of_tangent_rank_two
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) (hV : V ≠ 0)
    (hdim : Module.finrank (TangentConstants V)
      (constantsSpan (rationalExtension V) (tangentRationalCoefficients A V)) = 2) :
    Nonempty (AffineBasis (TangentConstants V) (TangentLieSpan A V)) := by
  have hdimL : Module.finrank (TangentConstants V) (TangentLieSpan A V) = 2 := by
    rw [constantsLieSpan_finrank (rationalExtension_ne_zero hV)]
    exact hdim
  let : FiniteDimensional (TangentConstants V) (TangentLieSpan A V) :=
    FiniteDimensional.of_finrank_pos (by rw [hdimL]; decide)
  apply exists_affineBasis_of_finrank_two_of_centralizerLines hdimL
  intro x hx y hxy
  exact constantsLieSpan_centralizer (rationalExtension_ne_zero hV)
    (tangentRationalCoefficients A V) (tangentRationalCoefficients_bracketClosed A V)
    x y hx hxy

def idealEquivBase (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V) :
    tangentIdeal A V hnorm ≃ₗ[k]
      baseSubspace (rationalExtension V) (tangentRationalCoefficients A V)
        (tangentRationalCoefficients_bracketClosed A V) :=
  (coefficientsEquivIdeal A V hV hnorm).symm ≪≫ₗ
    (Submodule.equivMapOfInjective (parameterEmbedding k).toLinearMap
      parameterEmbedding_linear_injective (tangentCoefficients A V)) ≪≫ₗ
    coefficientsEquivBase (rationalExtension_ne_zero hV)
      (tangentRationalCoefficients A V) (tangentRationalCoefficients_bracketClosed A V)

def idealIntoSpan (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V) :
    tangentIdeal A V hnorm →ₗ[k] TangentLieSpan A V :=
  (baseSubspace (rationalExtension V) (tangentRationalCoefficients A V)
    (tangentRationalCoefficients_bracketClosed A V)).subtype.comp
      (idealEquivBase A V hV hnorm).toLinearMap

theorem idealIntoSpan_injective (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V) :
    Function.Injective (idealIntoSpan A V hV hnorm) :=
  Subtype.val_injective.comp (idealEquivBase A V hV hnorm).injective

def ambientEmbedding (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) :
    TangentLieSpan A V →ₗ[k] RationalDerivation k :=
  constantsLieSpanEmbedding (rationalExtension V) (tangentRationalCoefficients A V)
    (tangentRationalCoefficients_bracketClosed A V)

theorem ambientEmbedding_injective (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) :
    Function.Injective (ambientEmbedding A V) :=
  constantsLieSpanEmbedding_injective _ _ _

theorem ambientEmbedding_lie (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (Z U : TangentLieSpan A V) :
    ambientEmbedding A V ⁅Z,U⁆ = ⁅ambientEmbedding A V Z, ambientEmbedding A V U⁆ :=
  constantsLieSpanEmbedding_lie _ _ _ Z U

theorem ambientEmbedding_smul (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (c : TangentConstants V) (Z : TangentLieSpan A V) :
    ambientEmbedding A V (c • Z : TangentLieSpan A V) =
      (c : ParamField k) • ambientEmbedding A V Z :=
  constantsLieSpanEmbedding_smul _ _ _ c Z

theorem idealIntoSpan_embedding (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V) (Y : tangentIdeal A V hnorm) :
    ambientEmbedding A V (idealIntoSpan A V hV hnorm Y) =
      rationalExtension ((Y : A) : PolyDer k) := by
  obtain ⟨p,rfl⟩ := (coefficientsEquivIdeal A V hV hnorm).surjective Y
  have hp : (((coefficientsEquivIdeal A V hV hnorm) p : A) : PolyDer k) =
      (p : Poly k) • V := rfl
  rw [hp, rationalExtension_poly_smul]
  calc
    ambientEmbedding A V (idealIntoSpan A V hV hnorm
        ((coefficientsEquivIdeal A V hV hnorm) p)) =
        parameterEmbedding k (p : Poly k) • rationalExtension V := by
      change constantsLieSpanEmbedding (rationalExtension V)
        (tangentRationalCoefficients A V) (tangentRationalCoefficients_bracketClosed A V)
        (coefficientsIntoSpan (rationalExtension V) (tangentRationalCoefficients A V)
          (tangentRationalCoefficients_bracketClosed A V)
          ((Submodule.equivMapOfInjective (parameterEmbedding k).toLinearMap
            parameterEmbedding_linear_injective (tangentCoefficients A V))
            ((coefficientsEquivIdeal A V hV hnorm).symm
              ((coefficientsEquivIdeal A V hV hnorm) p)))) = _
      rw [LinearEquiv.symm_apply_apply]
      let q : tangentRationalCoefficients A V :=
        ⟨parameterEmbedding k (p : Poly k), ⟨(p : Poly k), p.property, rfl⟩⟩
      change constantsLieSpanEmbedding (rationalExtension V)
        (tangentRationalCoefficients A V) (tangentRationalCoefficients_bracketClosed A V)
        (coefficientsIntoSpan (rationalExtension V) (tangentRationalCoefficients A V)
          (tangentRationalCoefficients_bracketClosed A V) q) = _
      exact constantsLieSpanEmbedding_coefficientsIntoSpan (rationalExtension V)
        (tangentRationalCoefficients A V) (tangentRationalCoefficients_bracketClosed A V) q

theorem polynomialSpanAction_intertwines (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V) (X : A) (Z : TangentLieSpan A V) :
    ambientEmbedding A V (polynomialSpanAction A V hV hnorm X Z) =
      ⁅rationalExtension (X : PolyDer k), ambientEmbedding A V Z⁆ :=
  constantsLieSpanAction_intertwines (rationalExtension_ne_zero hV)
    (tangentRationalCoefficients A V) (tangentRationalCoefficients_bracketClosed A V)
    (rationalExtension (X : PolyDer k))
    (parameterEmbedding k (normalizingCoefficient A V hnorm X))
    (rationalExtension_normalizes (normalizingCoefficient_spec A V hnorm X))
    (polynomial_normalizer_preserves_coefficients A V hnorm X) Z

theorem idealIntoSpan_lie (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V) (Y Z : tangentIdeal A V hnorm) :
    idealIntoSpan A V hV hnorm ⁅Y,Z⁆ =
      ⁅idealIntoSpan A V hV hnorm Y, idealIntoSpan A V hV hnorm Z⁆ := by
  apply ambientEmbedding_injective A V
  rw [idealIntoSpan_embedding, ambientEmbedding_lie,
    idealIntoSpan_embedding, idealIntoSpan_embedding]
  exact rationalExtension_lie _ _

theorem idealIntoSpan_intertwines (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V) (X : A) (Y : tangentIdeal A V hnorm) :
    idealIntoSpan A V hV hnorm (idealAdjoint (tangentIdeal A V hnorm) X Y) =
      polynomialSpanAction A V hV hnorm X (idealIntoSpan A V hV hnorm Y) := by
  apply ambientEmbedding_injective A V
  rw [idealIntoSpan_embedding, polynomialSpanAction_intertwines,
    idealIntoSpan_embedding]
  exact rationalExtension_lie _ _

/-- The affine character on the actual polynomial tangent ideal. -/
def tangentCharacter (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V)) :
    tangentIdeal A V hnorm →ₗ[k] TangentConstants V :=
  (B.character.restrictScalars k).comp (idealIntoSpan A V hV hnorm)

theorem tangentCharacter_equivariant (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (X : A) (Y : tangentIdeal A V hnorm) :
    tangentCharacter A V hV hnorm B (idealAdjoint (tangentIdeal A V hnorm) X Y) =
      firstIntegralRestriction A V hnorm X (tangentCharacter A V hV hnorm B Y) := by
  change B.character (idealIntoSpan A V hV hnorm (idealAdjoint _ X Y)) = _
  rw [idealIntoSpan_intertwines]
  exact B.normalizer_character _ _ (polynomialSpanAction_semilinear A V hV hnorm X) _

theorem polynomial_normalizer_eigenline (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V)) (X : A) :
    ∃ b : TangentConstants V,
      ⁅rationalExtension (X : PolyDer k), ambientEmbedding A V B.e⁆ =
        (b : ParamField k) • ambientEmbedding A V B.e := by
  obtain ⟨b,hb⟩ := B.normalizer_eigenline _ _
    (polynomialSpanAction_semilinear A V hV hnorm X)
  refine ⟨b, ?_⟩
  rw [← ambientEmbedding_smul, ← hb]
  exact (polynomialSpanAction_intertwines A V hV hnorm X B.e).symm

theorem tangentCharacter_lie (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (Y Z : tangentIdeal A V hnorm) :
    tangentCharacter A V hV hnorm B ⁅Y,Z⁆ = 0 := by
  change B.character (idealIntoSpan A V hV hnorm ⁅Y,Z⁆) = 0
  rw [idealIntoSpan_lie, B.character_lie]

theorem lie_eq_zero_of_tangentCharacter_zero
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (Y Z : tangentIdeal A V hnorm)
    (hY : tangentCharacter A V hV hnorm B Y = 0)
    (hZ : tangentCharacter A V hV hnorm B Z = 0) : ⁅Y,Z⁆ = 0 := by
  apply idealIntoSpan_injective A V hV hnorm
  rw [idealIntoSpan_lie, map_zero]
  exact B.lie_eq_zero_of_character_eq_zero hY hZ

theorem tangentCharacter_ne_zero (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V)) :
    tangentCharacter A V hV hnorm B ≠ 0 := by
  intro hz
  obtain ⟨z,hzU,hzchar⟩ := B.exists_character_ne_zero_on_subspace _
    (baseSubspace_span_eq_top (rationalExtension V) (tangentRationalCoefficients A V)
      (tangentRationalCoefficients_bracketClosed A V))
  obtain ⟨Y,hY⟩ := (idealEquivBase A V hV hnorm).surjective ⟨z,hzU⟩
  have he : idealIntoSpan A V hV hnorm Y = z :=
    congrArg (fun u : baseSubspace (rationalExtension V) (tangentRationalCoefficients A V)
      (tangentRationalCoefficients_bracketClosed A V) => (u : TangentLieSpan A V)) hY
  apply hzchar
  have hc := congrArg (fun f : tangentIdeal A V hnorm →ₗ[k] TangentConstants V => f Y) hz
  change B.character (idealIntoSpan A V hV hnorm Y) = 0 at hc
  rwa [he] at hc

/-- The original polynomial ideal contains a nonzero commutator; the
derived eigenline is not populated only by rational scalar extensions. -/
theorem exists_nonzero_bracket_in_ideal
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V)) :
    ∃ Y Z : tangentIdeal A V hnorm, ⁅Y,Z⁆ ≠ 0 := by
  obtain ⟨y,hy,z,hz,hbr⟩ := B.exists_nonzero_bracket_of_span_top _
    (baseSubspace_span_eq_top (rationalExtension V) (tangentRationalCoefficients A V)
      (tangentRationalCoefficients_bracketClosed A V))
  obtain ⟨Y,hY⟩ := (idealEquivBase A V hV hnorm).surjective ⟨y,hy⟩
  obtain ⟨Z,hZ⟩ := (idealEquivBase A V hV hnorm).surjective ⟨z,hz⟩
  have heY : idealIntoSpan A V hV hnorm Y = y :=
    congrArg (fun u : baseSubspace (rationalExtension V) (tangentRationalCoefficients A V)
      (tangentRationalCoefficients_bracketClosed A V) => (u : TangentLieSpan A V)) hY
  have heZ : idealIntoSpan A V hV hnorm Z = z :=
    congrArg (fun u : baseSubspace (rationalExtension V) (tangentRationalCoefficients A V)
      (tangentRationalCoefficients_bracketClosed A V) => (u : TangentLieSpan A V)) hZ
  refine ⟨Y,Z,?_⟩
  intro heq
  apply hbr
  rw [← heY, ← heZ, ← idealIntoSpan_lie, heq, map_zero]

end
end Closure.TangentRankTwo
