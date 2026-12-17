module

public import Closure.PolynomialAbelianScalar
public import Closure.TangentRankOne
public import Closure.TangentRankTwoAlternative
public import Closure.TangentRankTwoScalar

@[expose] public section

/-!
# Scalar reductions of tangent ranks one and two

The structural alternatives are connected to the actual scalar model of
a nonzero polynomial abelian ideal. The resulting scalar generators lie
in the original field of first integrals and generate under the proved
first-order differential operators. These are reductions of the remaining
finite-dimensionality problem, not decision procedures for its orbits.
-/

namespace Closure.TangentScalar

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

open Closure.Generic Closure.Tangent Closure.DifferentialTangent
open Closure.TangentRankOne Closure.TangentRankTwo
open Closure.TangentRankTwoScalar Closure.SemilinearCharacter
open Closure.AbelianScalar Closure.PolynomialScalar
open Closure.IdealWords Closure.CharacterGeneration

variable {k : Type*} [Field k]

/-- In exact tangent rank one, the entire tangent ideal has a faithful
scalar model and the transverse quotient is the only extra finite piece. -/
theorem tangent_rank_one_scalar_reduction {ι : Type*}
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (hdim : Module.finrank (TangentConstants V)
      (constantsSpan (rationalExtension V) (tangentRationalCoefficients A V)) = 1)
    (X : ι → A) (R : Set A) (hRfin : R.Finite)
    (hR : R ⊆ tangentIdeal A V hnorm)
    (hgen : adjointSpan (Set.range X) R = (tangentIdeal A V hnorm).toSubmodule)
    (hQ : FiniteDimensional k (A ⧸ tangentIdeal A V hnorm)) :
    ∃ C : Coordinates (ambientHom A) (tangentIdeal A V hnorm),
      (C.base : A) ∈ R ∧
      (C.space : Set (ParamField k)) ⊆ firstIntegrals V ∧
      (FiniteDimensional k A ↔ FiniteDimensional k C.space) ∧
      (∀ Z : tangentIdeal A V hnorm, C.spaceAction (Z : A) = 0) ∧
      ∃ G₀ : Set (ParamField k), G₀.Finite ∧ G₀ ⊆ C.space ∧
        G₀ ⊆ firstIntegrals V ∧
        operatorSpan (fun i => C.scalarAction (X i)) G₀ = C.space := by
  have hI : tangentIdeal A V hnorm ≠ ⊥ :=
    tangentIdeal_ne_bot_of_rank_one A V hV hnorm hdim
  have habel : IsLieAbelian (tangentIdeal A V hnorm) :=
    tangentIdeal_abelian_of_rank_one A V hV hnorm hdim
  obtain ⟨C,hbase,hconst,hfd,hG⟩ := scalar_model_of_finite_adjoint_generators
    A V hnorm (tangentIdeal A V hnorm) hI habel le_rfl X R hRfin hR hgen
  have hAI : FiniteDimensional k A ↔
      FiniteDimensional k (tangentIdeal A V hnorm) :=
    (tangent_finiteDimensional_iff_coefficients A V hV hnorm hQ).trans
      (tangentCoefficients_finiteDimensional_iff A V hV hnorm)
  exact ⟨C,hbase,hconst,hAI.trans hfd,
    fun Z => C.spaceAction_ideal_eq_zero habel Z,hG⟩

/-- Rank-one interface starting with finite quotient relations. Residual
generation and finite-dimensionality of the quotient are both derived. -/
theorem tangent_rank_one_scalar_reduction_of_quotient_relations
    {ι κ : Type*} [Finite ι] [Fintype κ]
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (hdim : Module.finrank (TangentConstants V)
      (constantsSpan (rationalExtension V) (tangentRationalCoefficients A V)) = 1)
    (X : ι → A) (Q : κ → A) (c : ι → κ → k) (b : κ → κ → κ → k)
    (hgen : LieSubalgebra.lieSpan k A (Set.range X) = ⊤)
    (hinput : ∀ i, generatorResidual X Q c i ∈ tangentIdeal A V hnorm)
    (hbracket : ∀ i j, bracketResidual Q b i j ∈ tangentIdeal A V hnorm)
    (hdisjoint : Disjoint (Submodule.span k (Set.range Q))
      (tangentIdeal A V hnorm).toSubmodule) :
    ∃ C : Coordinates (ambientHom A) (tangentIdeal A V hnorm),
      (C.base : A) ∈ quotientResiduals X Q c b ∧
      (C.space : Set (ParamField k)) ⊆ firstIntegrals V ∧
      (FiniteDimensional k A ↔ FiniteDimensional k C.space) ∧
      (∀ Z : tangentIdeal A V hnorm, C.spaceAction (Z : A) = 0) ∧
      ∃ G₀ : Set (ParamField k), G₀.Finite ∧ G₀ ⊆ C.space ∧
        G₀ ⊆ firstIntegrals V ∧
        operatorSpan (fun i => C.scalarAction (X i)) G₀ = C.space := by
  obtain ⟨hRfin,hRgen,hcompl⟩ := finite_residual_set_generates_ideal
    X Q c b (tangentIdeal A V hnorm) hgen hinput hbracket hdisjoint
  let : FiniteDimensional k (Submodule.span k (Set.range Q)) :=
    (Submodule.fg_iff_finiteDimensional _).mp (Submodule.fg_span (Set.finite_range Q))
  have hQ : FiniteDimensional k (A ⧸ tangentIdeal A V hnorm) :=
    (Submodule.quotientEquivOfIsCompl (tangentIdeal A V hnorm).toSubmodule
      (Submodule.span k (Set.range Q)) hcompl.symm).symm.finiteDimensional
  apply tangent_rank_one_scalar_reduction A V hV hnorm hdim X
    (quotientResiduals X Q c b) hRfin ?_ hRgen hQ
  rintro z (⟨i,rfl⟩ | ⟨⟨i,j⟩,rfl⟩)
  · exact hinput i
  · exact hbracket i j

/-- Tangent rank two gives either the existing independent polynomial
orbit or a scalar first-integral model of the nonzero abelian character
ideal. In the latter case every tangent field acts on this same scalar
model by a ground-field multiple of the identity. -/
theorem tangent_rank_two_scalar_alternative [CharZero k]
    {ι : Type*} [Finite ι]
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (hdim : Module.finrank (TangentConstants V)
      (constantsSpan (rationalExtension V) (tangentRationalCoefficients A V)) = 2)
    (X : ι → A) (R : Set A) (hRfin : R.Finite)
    (hR : R ⊆ tangentIdeal A V hnorm)
    (hgen : adjointSpan (Set.range X) R = (tangentIdeal A V hnorm).toSubmodule)
    (hQ : FiniteDimensional k (A ⧸ tangentIdeal A V hnorm)) :
    (¬ FiniteDimensional k A ∧
      ∃ U E : PolyDer k, U ∈ A ∧ E ∈ A ∧ E ≠ 0 ∧
        LinearIndependent k (fun n : ℕ => (fun D : PolyDer k => ⁅U,D⁆)^[n] E)) ∨
    ∃ J : LieIdeal k A, J ≠ ⊥ ∧ IsLieAbelian J ∧ J ≤ tangentIdeal A V hnorm ∧
      ∃ Γ : Set A, Γ.Finite ∧ Γ ⊆ J ∧ adjointSpan (Set.range X) Γ = J.toSubmodule ∧
      ∃ C : Coordinates (ambientHom A) J, (C.base : A) ∈ Γ ∧
        (C.space : Set (ParamField k)) ⊆ firstIntegrals V ∧
        (FiniteDimensional k A ↔ FiniteDimensional k C.space) ∧
        (∀ Z : tangentIdeal A V hnorm, ∃ c : k,
          C.spaceAction (Z : A) = c • (LinearMap.id : Module.End k C.space)) ∧
        ∃ G₀ : Set (ParamField k), G₀.Finite ∧ G₀ ⊆ C.space ∧
          G₀ ⊆ firstIntegrals V ∧
          operatorSpan (fun i => C.scalarAction (X i)) G₀ = C.space := by
  classical
  obtain ⟨B⟩ := exists_affineBasis_of_tangent_rank_two A V hV hdim
  let S := liftResiduals (tangentIdeal A V hnorm) R
  have hSfin : S.Finite := liftResiduals_finite _ R hRfin
  have hSgen : operatorSpan
      (fun i => idealAdjoint (tangentIdeal A V hnorm) (X i)) S = ⊤ :=
    operatorSpan_liftResiduals_eq_top _ X R hR hgen
  by_cases hbase : ∀ r ∈ S, ∃ c : k,
      algebraMap k (TangentConstants V) c = tangentCharacter A V hV hnorm B r
  · have hb : ∀ Z : tangentIdeal A V hnorm, ∃ c : k,
        algebraMap k (TangentConstants V) c = tangentCharacter A V hV hnorm B Z := by
      apply base_values_of_operatorSpan_top (tangentCharacter A V hV hnorm B)
        (fun i => idealAdjoint (tangentIdeal A V hnorm) (X i))
        (fun i => firstIntegralRestriction A V hnorm (X i))
        (fun i Z => tangentCharacter_equivariant A V hV hnorm B (X i) Z)
        S hbase hSgen
    have hJ := tangentCharacterIdeal_ne_bot A V hV hnorm B
    have habel := tangentCharacterIdeal_abelian A V hV hnorm B
    have hJI := tangentCharacterIdeal_le_tangent A V hV hnorm B
    have hAJ := algebra_finiteDimensional_iff_characterIdeal A V hV hnorm B hb hQ
    obtain ⟨Γ,hΓfin,hΓJ,hΓgen⟩ :=
      tangent_rank_two_finite_abelian_generators A V hV hnorm B X S hSfin hbase hSgen
    obtain ⟨C,hCbase,hconst,hJG,hG⟩ := scalar_model_of_finite_adjoint_generators
      A V hnorm (tangentCharacterIdeal A V hV hnorm B)
        hJ habel hJI X Γ hΓfin hΓJ hΓgen
    refine Or.inr ⟨tangentCharacterIdeal A V hV hnorm B,hJ,habel,hJI,
      Γ,hΓfin,hΓJ,hΓgen,C,hCbase,hconst,hAJ.trans hJG,?_,hG⟩
    intro Z
    obtain ⟨c,hc⟩ := hb Z
    exact ⟨c,coordinates_spaceAction_eq_smul_id A V hV hnorm B C Z c hc.symm⟩
  · obtain ⟨r,hr⟩ := not_forall.mp hbase
    obtain ⟨_,hrbase⟩ := not_imp.mp hr
    exact Or.inl ⟨nonconstant_character_not_finiteDimensional A V hV hnorm B r hrbase,
      nonconstant_character_polynomial_independent_orbit A V hV hnorm B r hrbase⟩

/-- The rank-two scalar alternative with the original finite input and
finite quotient relations as its generation interface. -/
theorem tangent_rank_two_scalar_alternative_of_quotient_relations [CharZero k]
    {ι κ : Type*} [Finite ι] [Fintype κ]
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (hdim : Module.finrank (TangentConstants V)
      (constantsSpan (rationalExtension V) (tangentRationalCoefficients A V)) = 2)
    (X : ι → A) (Q : κ → A) (c : ι → κ → k) (b : κ → κ → κ → k)
    (hgen : LieSubalgebra.lieSpan k A (Set.range X) = ⊤)
    (hinput : ∀ i, generatorResidual X Q c i ∈ tangentIdeal A V hnorm)
    (hbracket : ∀ i j, bracketResidual Q b i j ∈ tangentIdeal A V hnorm)
    (hdisjoint : Disjoint (Submodule.span k (Set.range Q))
      (tangentIdeal A V hnorm).toSubmodule) :
    (¬ FiniteDimensional k A ∧
      ∃ U E : PolyDer k, U ∈ A ∧ E ∈ A ∧ E ≠ 0 ∧
        LinearIndependent k (fun n : ℕ => (fun D : PolyDer k => ⁅U,D⁆)^[n] E)) ∨
    ∃ J : LieIdeal k A, J ≠ ⊥ ∧ IsLieAbelian J ∧ J ≤ tangentIdeal A V hnorm ∧
      ∃ Γ : Set A, Γ.Finite ∧ Γ ⊆ J ∧ adjointSpan (Set.range X) Γ = J.toSubmodule ∧
      ∃ C : Coordinates (ambientHom A) J, (C.base : A) ∈ Γ ∧
        (C.space : Set (ParamField k)) ⊆ firstIntegrals V ∧
        (FiniteDimensional k A ↔ FiniteDimensional k C.space) ∧
        (∀ Z : tangentIdeal A V hnorm, ∃ c : k,
          C.spaceAction (Z : A) = c • (LinearMap.id : Module.End k C.space)) ∧
        ∃ G₀ : Set (ParamField k), G₀.Finite ∧ G₀ ⊆ C.space ∧
          G₀ ⊆ firstIntegrals V ∧
          operatorSpan (fun i => C.scalarAction (X i)) G₀ = C.space := by
  obtain ⟨hRfin,hRgen,hcompl⟩ := finite_residual_set_generates_ideal
    X Q c b (tangentIdeal A V hnorm) hgen hinput hbracket hdisjoint
  let : FiniteDimensional k (Submodule.span k (Set.range Q)) :=
    (Submodule.fg_iff_finiteDimensional _).mp (Submodule.fg_span (Set.finite_range Q))
  have hQ : FiniteDimensional k (A ⧸ tangentIdeal A V hnorm) :=
    (Submodule.quotientEquivOfIsCompl (tangentIdeal A V hnorm).toSubmodule
      (Submodule.span k (Set.range Q)) hcompl.symm).symm.finiteDimensional
  apply tangent_rank_two_scalar_alternative A V hV hnorm hdim X
    (quotientResiduals X Q c b) hRfin ?_ hRgen hQ
  rintro z (⟨i,rfl⟩ | ⟨⟨i,j⟩,rfl⟩)
  · exact hinput i
  · exact hbracket i j

end
end Closure.TangentScalar
