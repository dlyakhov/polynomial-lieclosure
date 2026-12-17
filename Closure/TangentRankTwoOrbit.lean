module

public import Closure.TangentRankTwo
public import Closure.RationalEigenOrbit

@[expose] public section

/-!
# The nonconstant-character branch of tangent rank two

A nonconstant affine character on an actual polynomial tangent field
produces a nonzero polynomial commutator in the derived eigenline. Its
adjoint iterates are exact powers of that character and are independent.
-/

namespace Closure.TangentRankTwo

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

open Closure.Generic Closure.Tangent Closure.RankTwo

variable {k : Type*} [Field k]

theorem affine_eigenrelation {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (B : AffineBasis K L) (X Y : L) (hY : B.character Y = 0) :
    ⁅X,Y⁆ = B.character X • Y := by
  obtain ⟨c,hc⟩ := (B.character_eq_zero_iff Y).mp hY
  rw [hc, lie_smul, B.lie_e, smul_smul, smul_smul, mul_comm]

theorem tangentCharacter_annihilated (A : LieSubalgebra k (PolyDer k))
    (V : PolyDer k) (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (R Z : tangentIdeal A V hnorm) :
    rationalExtension ((R : A) : PolyDer k)
      (tangentCharacter A V hV hnorm B Z : ParamField k) = 0 := by
  obtain ⟨p,hp⟩ := R.property
  change ((R : A) : PolyDer k) = p • V at hp
  rw [hp, rationalExtension_poly_smul, Derivation.smul_apply]
  have hc : rationalExtension V
      (tangentCharacter A V hV hnorm B Z : ParamField k) = 0 :=
    (tangentCharacter A V hV hnorm B Z).property
  rw [hc, smul_zero]

/-- The eigenvector can be chosen as a nonzero bracket of two original
polynomial tangent fields, not merely as a rational multiple of one. -/
theorem exists_polynomial_eigenvector_of_tangent_rank_two
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (R : tangentIdeal A V hnorm) :
    ∃ Y Z : tangentIdeal A V hnorm,
      ⁅Y,Z⁆ ≠ 0 ∧
      ⁅rationalExtension ((R : A) : PolyDer k),
        rationalExtension (((⁅Y,Z⁆ : tangentIdeal A V hnorm) : A) : PolyDer k)⁆ =
        (tangentCharacter A V hV hnorm B R : ParamField k) •
          rationalExtension (((⁅Y,Z⁆ : tangentIdeal A V hnorm) : A) : PolyDer k) := by
  obtain ⟨Y,Z,hYZ⟩ := exists_nonzero_bracket_in_ideal A V hV hnorm B
  refine ⟨Y,Z,hYZ,?_⟩
  have hchar : B.character (idealIntoSpan A V hV hnorm ⁅Y,Z⁆) = 0 :=
    tangentCharacter_lie A V hV hnorm B Y Z
  have he := congrArg (ambientEmbedding A V)
    (affine_eigenrelation B (idealIntoSpan A V hV hnorm R)
      (idealIntoSpan A V hV hnorm ⁅Y,Z⁆) hchar)
  rw [ambientEmbedding_lie, ambientEmbedding_smul,
    idealIntoSpan_embedding, idealIntoSpan_embedding] at he
  exact he

variable [CharZero k]

/-- A nonconstant character yields a fully explicit independent orbit
starting at a nonzero polynomial commutator of the tangent ideal. -/
theorem nonconstant_character_independent_orbit
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (R : tangentIdeal A V hnorm)
    (hnonconstant : ¬ ∃ c : k, algebraMap k (TangentConstants V) c =
      tangentCharacter A V hV hnorm B R) :
    ∃ Y Z : tangentIdeal A V hnorm,
      ⁅Y,Z⁆ ≠ 0 ∧ LinearIndependent k
        (fun n : ℕ =>
          (fun D : RationalDerivation k => ⁅rationalExtension ((R : A) : PolyDer k),D⁆)^[n]
            (rationalExtension (((⁅Y,Z⁆ : tangentIdeal A V hnorm) : A) : PolyDer k))) := by
  obtain ⟨Y,Z,hYZ,hbr⟩ := exists_polynomial_eigenvector_of_tangent_rank_two A V hV hnorm B R
  have he : (((⁅Y,Z⁆ : tangentIdeal A V hnorm) : A) : PolyDer k) ≠ 0 := by
    intro hz
    exact hYZ (Subtype.ext (Subtype.ext hz))
  have hbase : ¬ ∃ c : k, algebraMap k (ParamField k) c =
      (tangentCharacter A V hV hnorm B R : ParamField k) := by
    rintro ⟨c,hc⟩
    apply hnonconstant
    exact ⟨c,Subtype.ext hc⟩
  refine ⟨Y,Z,hYZ,?_⟩
  exact Closure.EigenOrbit.adjoint_iterates_linearIndependent _ _
    (rationalExtension_ne_zero he) _ hbr
    (tangentCharacter_annihilated A V hV hnorm B R R)
    (Closure.EigenOrbit.rational_transcendental_of_not_base _ hbase)

/-- The independent orbit in the nonconstant-character branch consists
of actual polynomial fields and starts at a nonzero polynomial commutator. -/
theorem nonconstant_character_polynomial_independent_orbit
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (R : tangentIdeal A V hnorm)
    (hnonconstant : ¬ ∃ c : k, algebraMap k (TangentConstants V) c =
      tangentCharacter A V hV hnorm B R) :
    ∃ U E : PolyDer k, U ∈ A ∧ E ∈ A ∧ E ≠ 0 ∧
      LinearIndependent k (fun n : ℕ => (fun D : PolyDer k => ⁅U,D⁆)^[n] E) := by
  obtain ⟨Y,Z,hYZ,hlin⟩ :=
    nonconstant_character_independent_orbit A V hV hnorm B R hnonconstant
  refine ⟨((R : A) : PolyDer k),
    (((⁅Y,Z⁆ : tangentIdeal A V hnorm) : A) : PolyDer k),
    R.val.property,(⁅Y,Z⁆ : tangentIdeal A V hnorm).val.property,?_,?_⟩
  · intro hz
    exact hYZ (Subtype.ext (Subtype.ext hz))
  · apply LinearIndependent.of_comp rationalExtensionHom.toLinearMap
    simpa only [Function.comp_def, LieHom.coe_toLinearMap,
      rationalExtensionHom, LieHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Closure.EigenOrbit.rationalExtension_adjoint_iterates] using hlin

/-- The nonconstant-character branch forces infinite dimension of the
original polynomial Lie algebra, without a finite-dimensionality premise
or a chosen rational parameter for the first-integral field. -/
theorem nonconstant_character_not_finiteDimensional
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (R : tangentIdeal A V hnorm)
    (hnonconstant : ¬ ∃ c : k, algebraMap k (TangentConstants V) c =
      tangentCharacter A V hV hnorm B R) : ¬ FiniteDimensional k A := by
  obtain ⟨Y,Z,hYZ,hbr⟩ := exists_polynomial_eigenvector_of_tangent_rank_two A V hV hnorm B R
  have he : (((⁅Y,Z⁆ : tangentIdeal A V hnorm) : A) : PolyDer k) ≠ 0 := by
    intro hz
    exact hYZ (Subtype.ext (Subtype.ext hz))
  have hbase : ¬ ∃ c : k, algebraMap k (ParamField k) c =
      (tangentCharacter A V hV hnorm B R : ParamField k) := by
    rintro ⟨c,hc⟩
    exact hnonconstant ⟨c,Subtype.ext hc⟩
  exact Closure.EigenOrbit.polynomial_not_finiteDimensional A
    ((R : A) : PolyDer k) (((⁅Y,Z⁆ : tangentIdeal A V hnorm) : A) : PolyDer k)
    R.val.property (⁅Y,Z⁆ : tangentIdeal A V hnorm).val.property he
    (tangentCharacter A V hV hnorm B R : ParamField k) hbr
    (tangentCharacter_annihilated A V hV hnorm B R R) hbase

end
end Closure.TangentRankTwo
