module

public import Closure.PlanarFourCertificateCompleteness
public import Closure.PlanarNormalizedQuotientCompleteness
public import Closure.PlanarFiniteCertificateCompleteness

@[expose] public section

/-!
# Structural completeness with finite transverse identities

The normalized infinite branch supplies an actual polynomial adjoint orbit
whose seed E obeys det(E,[U,E])=0 and [E,[U,E]]=0. These two identities are
retained from the tangent ideal or eigenline construction. In particular,
no claim is made that an arbitrary independent adjoint orbit has them.
-/
namespace Closure.PlanarStrongOrbitCompleteness

noncomputable section

open Closure.Generic Closure.Tangent Closure.DifferentialTangent
open Closure.TangentRankTwo Closure.AbelianScalar Closure.PolynomialScalar
open Closure.PlanarPolynomial (FieldData)
open Closure.PlanarUnifiedCertificate (Valid)
open Closure.PlanarNormalizedQuotientCompleteness
open Closure.IdealWords Closure.CharacterGeneration
open scoped BigOperators

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

variable {k : Type*} [Field k]

/-- An infinite adjoint orbit with the two finite identities required by
transverse restriction. All fields belong to the original polynomial algebra. -/
def StrongOrbit (A : LieSubalgebra k (PolyDer k)) : Prop :=
  ∃ U E : PolyDer k, U ∈ A ∧ E ∈ A ∧ E ≠ 0 ∧
    polynomialDeterminant E ⁅U,E⁆ = 0 ∧ ⁅E,⁅U,E⁆⁆ = 0 ∧
    LinearIndependent k (fun n : ℕ => (fun D : PolyDer k => ⁅U,D⁆)^[n] E)

/-- Two elements of the same polynomial tangent ideal are collinear. -/
theorem determinant_zero_of_tangent (A : LieSubalgebra k (PolyDer k))
    (V : PolyDer k) (hnorm : NormalizedBy A V) (E F : A)
    (hE : E ∈ tangentIdeal A V hnorm) (hF : F ∈ tangentIdeal A V hnorm) :
    polynomialDeterminant (E : PolyDer k) (F : PolyDer k) = 0 := by
  obtain ⟨p,hp⟩ := hE
  obtain ⟨q,hq⟩ := hF
  change (E : PolyDer k) = p • V at hp
  change (F : PolyDer k) = q • V at hq
  rw [hp,hq]
  simp only [polynomialDeterminant,Derivation.smul_apply,smul_eq_mul]
  ring

/-- In an abelian tangent ideal, every seed and its adjoint derivative
satisfy both finite transverse identities. -/
theorem strongOrbit_of_abelian_ideal_seed
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (J : LieIdeal k A)
    (habel : IsLieAbelian J) (hJI : J ≤ tangentIdeal A V hnorm)
    (U : A) (E : J) (hE : ((E : A) : PolyDer k) ≠ 0)
    (hli : LinearIndependent k
      (fun n : ℕ => (fun D : PolyDer k => ⁅(U : PolyDer k),D⁆)^[n]
        ((E : A) : PolyDer k))) : StrongOrbit A := by
  let F : J := ⟨⁅U,(E : A)⁆,J.lie_mem E.property⟩
  refine ⟨(U : PolyDer k),((E : A) : PolyDer k),U.property,E.val.property,hE,?_,?_,hli⟩
  · exact determinant_zero_of_tangent A V hnorm (E : A) (F : A)
      (hJI E.property) (hJI F.property)
  · let := habel
    have hzero : ⁅E,F⁆ = 0 := trivial_lie_zero _ _ _ _
    exact congrArg (fun Z : J => ((Z : A) : PolyDer k)) hzero

/-- Rank one retains the ideal membership of the scalar witness, rather
than discarding it when passing to the ambient polynomial derivation. -/
theorem strongOrbit_of_rank_one {ι : Type*} [Finite ι]
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (hdim : Module.finrank (TangentConstants V)
      (constantsSpan (rationalExtension V) (tangentRationalCoefficients A V)) = 1)
    (X : ι → A) (hgen : LieSubalgebra.lieSpan k A (Set.range X) = ⊤)
    (hQ : FiniteDimensional k (A ⧸ tangentIdeal A V hnorm))
    (hinf : ¬ FiniteDimensional k A) : StrongOrbit A := by
  obtain ⟨m,Q,c,b,hinput,hbracket,hdisjoint⟩ :=
    exists_quotient_relations (tangentIdeal A V hnorm) X hQ
  obtain ⟨C,_hbase,_hconst,hfd,_hzero,S,hSfin,hSgen⟩ :=
    Closure.PolynomialOrdered.tangent_rank_one_ordered_reduction_of_quotient_relations
      A V hV hnorm hdim X Q c b hgen hinput hbracket hdisjoint
  obtain ⟨j,E,hE,hli⟩ :=
    Closure.PolynomialSequential.scalar_model_infinite_polynomial_ideal_witness
      C Q S hSfin hSgen hfd hinf
  exact strongOrbit_of_abelian_ideal_seed A V hnorm (tangentIdeal A V hnorm)
    (Closure.TangentRankOne.tangentIdeal_abelian_of_rank_one A V hV hnorm hdim)
    le_rfl (Q j) E hE hli

/-- In the nonconstant-character branch, the polynomial eigenvector is
annihilating the character. Its double bracket therefore vanishes. -/
theorem strongOrbit_of_nonconstant_character [CharZero k]
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : Closure.RankTwo.AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (R : tangentIdeal A V hnorm)
    (hnonconstant : ¬ ∃ c : k, algebraMap k (TangentConstants V) c =
      tangentCharacter A V hV hnorm B R) : StrongOrbit A := by
  obtain ⟨Y,Z,hYZ,hbr⟩ :=
    exists_polynomial_eigenvector_of_tangent_rank_two A V hV hnorm B R
  let E : tangentIdeal A V hnorm := ⁅Y,Z⁆
  have he : ((E : A) : PolyDer k) ≠ 0 := by
    intro hz
    exact hYZ (Subtype.ext (Subtype.ext hz))
  have hbase : ¬ ∃ c : k, algebraMap k (ParamField k) c =
      (tangentCharacter A V hV hnorm B R : ParamField k) := by
    rintro ⟨c,hc⟩
    exact hnonconstant ⟨c,Subtype.ext hc⟩
  have hlin := Closure.EigenOrbit.adjoint_iterates_linearIndependent _ _
    (rationalExtension_ne_zero he) _ hbr
    (tangentCharacter_annihilated A V hV hnorm B R R)
    (Closure.EigenOrbit.rational_transcendental_of_not_base _ hbase)
  refine ⟨((R : A) : PolyDer k),((E : A) : PolyDer k),R.val.property,
    E.val.property,he,?_,?_,?_⟩
  · exact determinant_zero_of_tangent A V hnorm (E : A) ⁅(R : A),(E : A)⁆
      E.property ((tangentIdeal A V hnorm).lie_mem E.property)
  · apply rationalExtension_injective
    rw [rationalExtension_lie,rationalExtension_lie,hbr,
      derivation_bracket_smul_right,
      tangentCharacter_annihilated A V hV hnorm B E R]
    simp [E]
  · apply LinearIndependent.of_comp rationalExtensionHom.toLinearMap
    simpa only [Function.comp_def,LieHom.coe_toLinearMap,
      rationalExtensionHom,LieHom.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
      Closure.EigenOrbit.rationalExtension_adjoint_iterates] using hlin

/-- Rank two is split before the eigenline information is forgotten.
If every character value is constant, the same ordered scalar reduction
is performed on the abelian character ideal. -/
theorem strongOrbit_of_rank_two {ι : Type*} [Finite ι] [CharZero k]
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (hdim : Module.finrank (TangentConstants V)
      (constantsSpan (rationalExtension V) (tangentRationalCoefficients A V)) = 2)
    (X : ι → A) (hgen : LieSubalgebra.lieSpan k A (Set.range X) = ⊤)
    (hQ : FiniteDimensional k (A ⧸ tangentIdeal A V hnorm))
    (hinf : ¬ FiniteDimensional k A) : StrongOrbit A := by
  classical
  obtain ⟨B⟩ := exists_affineBasis_of_tangent_rank_two A V hV hdim
  by_cases hb : ∀ Z : tangentIdeal A V hnorm, ∃ c : k,
      algebraMap k (TangentConstants V) c = tangentCharacter A V hV hnorm B Z
  · obtain ⟨m,Q,c,b,hinput,hbracket,hdisjoint⟩ :=
      exists_quotient_relations (tangentIdeal A V hnorm) X hQ
    obtain ⟨hRfin,hRgen,hcompl⟩ := finite_residual_set_generates_ideal
      X Q c b (tangentIdeal A V hnorm) hgen hinput hbracket hdisjoint
    let R := quotientResiduals X Q c b
    have hR : R ⊆ tangentIdeal A V hnorm := by
      rintro z (⟨i,rfl⟩ | ⟨⟨i,j⟩,rfl⟩)
      · exact hinput i
      · exact hbracket i j
    let S := liftResiduals (tangentIdeal A V hnorm) R
    have hSfin : S.Finite := liftResiduals_finite _ R hRfin
    have hSgen : operatorSpan
        (fun i => idealAdjoint (tangentIdeal A V hnorm) (X i)) S = ⊤ :=
      operatorSpan_liftResiduals_eq_top _ X R hR hRgen
    have hbase : ∀ r ∈ S, ∃ c : k,
        algebraMap k (TangentConstants V) c = tangentCharacter A V hV hnorm B r :=
      fun r _ => hb r
    have hJ := tangentCharacterIdeal_ne_bot A V hV hnorm B
    have habel := tangentCharacterIdeal_abelian A V hV hnorm B
    have hJI := tangentCharacterIdeal_le_tangent A V hV hnorm B
    have hAJ := algebra_finiteDimensional_iff_characterIdeal A V hV hnorm B hb hQ
    obtain ⟨Γ,hΓfin,hΓJ,hΓgen⟩ :=
      tangent_rank_two_finite_abelian_generators A V hV hnorm B X S hSfin hbase hSgen
    obtain ⟨C,_hCbase,_hconst,hJG,G₀,hGfin,hGsub,_hGK,hGgen⟩ :=
      scalar_model_of_finite_adjoint_generators A V hnorm
        (tangentCharacterIdeal A V hV hnorm B) hJ habel hJI X Γ hΓfin hΓJ hΓgen
    have hscalar : ∀ Z : tangentIdeal A V hnorm, ∃ c : k,
        C.spaceAction (Z : A) = c • (LinearMap.id : Module.End k C.space) := by
      intro Z
      obtain ⟨a,ha⟩ := hb Z
      exact ⟨a,Closure.TangentRankTwoScalar.coordinates_spaceAction_eq_smul_id
        A V hV hnorm B C Z a ha.symm⟩
    have hspan : Submodule.span k (Set.range Q) ⊔
        (tangentIdeal A V hnorm).toSubmodule = ⊤ := codisjoint_iff.mp hcompl.codisjoint
    obtain ⟨T,hTfin,hTgen⟩ :=
      Closure.PolynomialOrdered.scalar_space_ordered_power_generation A V hnorm
        (tangentCharacterIdeal A V hV hnorm B) C hscalar X Q hgen hspan
        G₀ hGfin hGsub hGgen
    obtain ⟨j,E,hE,hli⟩ :=
      Closure.PolynomialSequential.scalar_model_infinite_polynomial_ideal_witness
        C Q T hTfin hTgen (hAJ.trans hJG) hinf
    exact strongOrbit_of_abelian_ideal_seed A V hnorm
      (tangentCharacterIdeal A V hV hnorm B) habel hJI (Q j) E hE hli
  · obtain ⟨R,hR⟩ := not_forall.mp hb
    exact strongOrbit_of_nonconstant_character A V hV hnorm B R hR

abbrev parameterFieldAlgebra (k : Type*) [Field k] : Algebra k (ParamField k) :=
  inferInstance

local instance parameterRationalAlgebra : Algebra ℚ (ParamField ℚ) :=
  parameterFieldAlgebra ℚ

/-- The full normalized branch yields C2, C4, or an orbit with both finite
transverse identities. All ranks and quotient data are derived internally. -/
theorem normalized_infinite_has_strong_alternative (ds : List FieldData) (V : PolyDer ℚ)
    (hdir : Closure.PlanarDirectionDiscovery.ValidDirection ds V)
    (hinf : ¬ FiniteDimensional ℚ (Closure.PlanarPolynomialClosure.generated ds)) :
    Valid ds .c2 ∨ StrongOrbit (Closure.PlanarPolynomialClosure.generated ds) ∨
      Valid ds .c4 := by
  classical
  obtain ⟨hV,hprimitive,hnorm⟩ := hdir
  by_cases hQ : FiniteDimensional ℚ
      ((Closure.PlanarPolynomialClosure.generated ds) ⧸
        tangentIdeal (Closure.PlanarPolynomialClosure.generated ds) V hnorm)
  · rcases Closure.PlanarTangentRankCompleteness.c2_or_rank_one_or_two
      ds V hV hnorm hQ hinf with hc2 | ⟨_hfinite,hdim⟩
    · exact Or.inl hc2
    · apply Or.inr ∘ Or.inl
      rcases hdim with hdim | hdim
      · exact strongOrbit_of_rank_one _ V hV hnorm hdim
          (Closure.PlanarTangentResidual.inputFamily ds)
          (Closure.PlanarTangentResidual.inputFamily_generates ds) hQ hinf
      · exact strongOrbit_of_rank_two _ V hV hnorm hdim
          (Closure.PlanarTangentResidual.inputFamily ds)
          (Closure.PlanarTangentResidual.inputFamily_generates ds) hQ hinf
  · exact Or.inr (Or.inr (c4_of_infinite_quotient ds V hprimitive hnorm hQ))

/-- Every infinite input has C1, C2, C4, or a strong C3 orbit. This is the
structural strengthening required for complete transverse certificate search. -/
theorem infinite_has_strong_alternative (ds : List FieldData)
    (hinf : ¬ FiniteDimensional ℚ (Closure.PlanarPolynomialClosure.generated ds)) :
    Valid ds .c1 ∨ Valid ds .c2 ∨
      StrongOrbit (Closure.PlanarPolynomialClosure.generated ds) ∨ Valid ds .c4 := by
  rcases Closure.PlanarCompleteness.c1_or_normalized_direction ds hinf with hc1 | ⟨V,hdir⟩
  · exact Or.inl hc1
  · exact Or.inr (normalized_infinite_has_strong_alternative ds V hdir hinf)

/-- Forgetting the finite identities recovers the accepted proof-level C3. -/
theorem strongOrbit_valid_c3 (ds : List FieldData)
    (h : StrongOrbit (Closure.PlanarPolynomialClosure.generated ds)) : Valid ds .c3 := by
  obtain ⟨U,E,hU,hE,_hne,_hpar,_hcomm,hli⟩ := h
  exact c3_of_polynomial_orbit ds U E hU hE hli

/-- Strong structural orbits have finite source words for both fields.
The zero-operator case is excluded by independence at the first iterate. -/
theorem strongOrbit_word_witness (ds : List FieldData)
    (h : StrongOrbit (Closure.PlanarPolynomialClosure.generated ds)) :
    ∃ u w : Closure.PlanarC1.Word (Fin ds.length),
      (Closure.PlanarC1.eval ds w).value ≠ 0 ∧
      polynomialDeterminant (Closure.PlanarC1.eval ds w).value
        ⁅(Closure.PlanarC1.eval ds u).value,(Closure.PlanarC1.eval ds w).value⁆ = 0 ∧
      ⁅(Closure.PlanarC1.eval ds w).value,
        ⁅(Closure.PlanarC1.eval ds u).value,(Closure.PlanarC1.eval ds w).value⁆⁆ = 0 ∧
      LinearIndependent ℚ (fun n : ℕ =>
        (fun D : PolyDer ℚ => ⁅(Closure.PlanarC1.eval ds u).value,D⁆)^[n]
          (Closure.PlanarC1.eval ds w).value) := by
  obtain ⟨U,E,hU,hE,hne,hpar,hcomm,hli⟩ := h
  have hUne : U ≠ 0 := by
    intro hzero
    apply (LinearIndependent.ne_zero 1 hli)
    change ⁅U,E⁆ = 0
    rw [hzero]
    exact zero_lie E
  obtain ⟨u,hu⟩ :=
    Closure.PlanarFiniteCertificateCompleteness.nonzero_generated_has_word ds U hU hUne
  obtain ⟨w,hw⟩ :=
    Closure.PlanarFiniteCertificateCompleteness.nonzero_generated_has_word ds E hE hne
  refine ⟨u,w,?_⟩
  simpa only [hu,hw] using And.intro hne (And.intro hpar (And.intro hcomm hli))

end
end Closure.PlanarStrongOrbitCompleteness
