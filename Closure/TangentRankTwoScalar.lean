module

public import Closure.PolynomialAbelianScalar
public import Closure.TangentRankTwoReduction
public import Closure.TangentRankTwoOrbit

@[expose] public section

/-!
# The scalar action of the rank-two tangent ideal

On the actual abelian character ideal, every polynomial tangent field
acts by multiplication by its affine character. This identifies the
character from the rank-two analysis with the normalizing coefficient
of any scalar coordinate system based at a nonzero ideal element.
-/

namespace Closure.TangentRankTwoScalar

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

open Closure.Generic Closure.Tangent Closure.TangentRankTwo
open Closure.PolynomialScalar Closure.AbelianScalar Closure.RankTwo

variable {k : Type*} [Field k]

/-- The affine eigenrelation holds on every actual element of the
polynomial character ideal. -/
theorem characterIdeal_rational_eigenrelation
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (X : tangentIdeal A V hnorm) (Z : tangentCharacterIdeal A V hV hnorm B) :
    ⁅ambientHom A (X : A), ambientHom A (Z : A)⁆ =
      (tangentCharacter A V hV hnorm B X : ParamField k) •
        ambientHom A (Z : A) := by
  let ZI : tangentIdeal A V hnorm :=
    ⟨(Z : A), tangentCharacterIdeal_le_tangent A V hV hnorm B Z.property⟩
  have hchar : B.character (idealIntoSpan A V hV hnorm ZI) = 0 :=
    (coe_mem_tangentCharacterIdeal_iff A V hV hnorm B ZI).mp Z.property
  have he := congrArg (ambientEmbedding A V)
    (affine_eigenrelation B (idealIntoSpan A V hV hnorm X)
      (idealIntoSpan A V hV hnorm ZI) hchar)
  rw [ambientEmbedding_lie, ambientEmbedding_smul,
    idealIntoSpan_embedding, idealIntoSpan_embedding] at he
  exact he

/-- The scalar normalizing coefficient is independent of the choice of
the nonzero base in the character ideal: it is the affine character. -/
theorem coordinates_normalizingCoefficient_eq_character
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (C : Coordinates (ambientHom A) (tangentCharacterIdeal A V hV hnorm B))
    (X : tangentIdeal A V hnorm) :
    C.normalizingCoefficient (X : A) =
      (tangentCharacter A V hV hnorm B X : ParamField k) := by
  apply tangent_multiplier_injective C.direction_ne_zero
  calc
    C.normalizingCoefficient (X : A) • C.direction =
        ⁅ambientHom A (X : A), C.direction⁆ :=
      (C.normalizingCoefficient_spec (X : A)).symm
    _ = (tangentCharacter A V hV hnorm B X : ParamField k) • C.direction :=
      characterIdeal_rational_eigenrelation A V hV hnorm B X C.base

/-- On every rational first integral of the original tangent direction,
the represented differential part vanishes. -/
theorem coordinates_scalarAction_eq_character_mul_on_firstIntegrals
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (C : Coordinates (ambientHom A) (tangentCharacterIdeal A V hV hnorm B))
    (X : tangentIdeal A V hnorm) {g : ParamField k} (hg : g ∈ firstIntegrals V) :
    C.scalarAction (X : A) g =
      (tangentCharacter A V hV hnorm B X : ParamField k) * g := by
  have hzero : (ambientHom A (X : A)) g = 0 := by
    obtain ⟨p,hp⟩ := X.property
    change ((X : A) : PolyDer k) = p • V at hp
    change rationalExtension ((X : A) : PolyDer k) g = 0
    rw [hp,rationalExtension_poly_smul,Derivation.smul_apply]
    change rationalExtension V g = 0 at hg
    rw [hg,smul_zero]
  rw [C.scalarAction_apply, hzero, zero_add,
    coordinates_normalizingCoefficient_eq_character A V hV hnorm B C X]

/-- The scalar space of the actual abelian ideal consists of such first
integrals, so every tangent field acts on it by its affine character. -/
theorem coordinates_scalarAction_eq_character_mul_on_space
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (C : Coordinates (ambientHom A) (tangentCharacterIdeal A V hV hnorm B))
    (X : tangentIdeal A V hnorm) {g : ParamField k} (hg : g ∈ C.space) :
    C.scalarAction (X : A) g =
      (tangentCharacter A V hV hnorm B X : ParamField k) * g :=
  coordinates_scalarAction_eq_character_mul_on_firstIntegrals A V hV hnorm B C X
    (coordinates_space_subset_firstIntegrals C
      (tangentCharacterIdeal_abelian A V hV hnorm B) V hnorm
      (tangentCharacterIdeal_le_tangent A V hV hnorm B) hg)

theorem coordinates_spaceAction_eq_character_mul
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (C : Coordinates (ambientHom A) (tangentCharacterIdeal A V hV hnorm B))
    (X : tangentIdeal A V hnorm) (g : C.space) :
    (C.spaceAction (X : A) g : ParamField k) =
      (tangentCharacter A V hV hnorm B X : ParamField k) * (g : ParamField k) :=
  coordinates_scalarAction_eq_character_mul_on_space A V hV hnorm B C X g.property

/-- A ground-field character value gives ordinary ground-field scalar
multiplication, with no differential part on the scalar space. -/
theorem coordinates_scalarAction_eq_smul_on_space
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (C : Coordinates (ambientHom A) (tangentCharacterIdeal A V hV hnorm B))
    (X : tangentIdeal A V hnorm) (c : k)
    (hchar : tangentCharacter A V hV hnorm B X = algebraMap k (TangentConstants V) c)
    {g : ParamField k} (hg : g ∈ C.space) :
    C.scalarAction (X : A) g = c • g := by
  have he : (tangentCharacter A V hV hnorm B X : ParamField k) =
      algebraMap k (ParamField k) c :=
    congrArg (fun a : TangentConstants V => (a : ParamField k)) hchar
  rw [coordinates_scalarAction_eq_character_mul_on_space A V hV hnorm B C X hg, he]
  exact (Algebra.smul_def c g).symm

theorem coordinates_spaceAction_eq_smul
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (C : Coordinates (ambientHom A) (tangentCharacterIdeal A V hV hnorm B))
    (X : tangentIdeal A V hnorm) (c : k)
    (hchar : tangentCharacter A V hV hnorm B X = algebraMap k (TangentConstants V) c)
    (g : C.space) : C.spaceAction (X : A) g = c • g := by
  apply Subtype.ext
  exact coordinates_scalarAction_eq_smul_on_space A V hV hnorm B C X c hchar g.property

/-- The complete restricted operator is the scalar multiple of identity. -/
theorem coordinates_spaceAction_eq_smul_id
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (C : Coordinates (ambientHom A) (tangentCharacterIdeal A V hV hnorm B))
    (X : tangentIdeal A V hnorm) (c : k)
    (hchar : tangentCharacter A V hV hnorm B X = algebraMap k (TangentConstants V) c) :
    C.spaceAction (X : A) = c • (LinearMap.id : Module.End k C.space) := by
  apply LinearMap.ext
  intro g
  exact coordinates_spaceAction_eq_smul A V hV hnorm B C X c hchar g

end
end Closure.TangentRankTwoScalar
