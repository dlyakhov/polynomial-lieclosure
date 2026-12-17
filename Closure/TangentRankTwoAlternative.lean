module

public import Closure.TangentRankTwoOrbit
public import Closure.TangentRankTwoReduction
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

/-!
# The rank-two alternative for the actual polynomial algebra

With a finite transverse quotient and a finite residual generating set,
tangent rank two either supplies an independent polynomial adjoint orbit
or reduces finite-dimensionality to a nonzero abelian ideal with a finite
set of adjoint-word generators. No finite-dimensionality of the original
algebra or its tangent ideal is assumed.
-/

namespace Closure.TangentRankTwo

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

open Closure.Generic Closure.Tangent Closure.DifferentialTangent
open Closure.RankTwo Closure.IdealWords Closure.CharacterGeneration

variable {k : Type*} [Field k] [CharZero k]

/-- The completed structural alternative for tangent rank two. Its negative
branch is an actual independent orbit of polynomial fields. Its positive
branch retains the exact finite-dimensionality question on an abelian ideal. -/
theorem tangent_rank_two_alternative {ι : Type*} [Finite ι]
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
      (FiniteDimensional k A ↔ FiniteDimensional k J) ∧
      ∃ Γ : Set A, Γ.Finite ∧ Γ ⊆ J ∧ adjointSpan (Set.range X) Γ = J.toSubmodule := by
  classical
  obtain ⟨B⟩ := exists_affineBasis_of_tangent_rank_two A V hV hdim
  let S := liftResiduals (tangentIdeal A V hnorm) R
  have hSfin : S.Finite := liftResiduals_finite _ R hRfin
  have hSgen : operatorSpan
      (fun i => idealAdjoint (tangentIdeal A V hnorm) (X i)) S = ⊤ :=
    operatorSpan_liftResiduals_eq_top _ X R hR hgen
  by_cases hbase : ∀ r ∈ S, ∃ c : k,
      algebraMap k (TangentConstants V) c = tangentCharacter A V hV hnorm B r
  · exact Or.inr (tangent_rank_two_reduction_to_abelian
      A V hV hnorm B X S hSfin hbase hSgen hQ)
  · obtain ⟨r,hr⟩ := not_forall.mp hbase
    obtain ⟨_,hrbase⟩ := not_imp.mp hr
    exact Or.inl ⟨nonconstant_character_not_finiteDimensional A V hV hnorm B r hrbase,
      nonconstant_character_polynomial_independent_orbit A V hV hnorm B r hrbase⟩

/-- Interface using the original finite input and quotient relations.
The required residual generation is supplied by the earlier theorem,
rather than assumed as an additional fact about an unknown ideal. -/
theorem tangent_rank_two_alternative_of_quotient_relations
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
      (FiniteDimensional k A ↔ FiniteDimensional k J) ∧
      ∃ Γ : Set A, Γ.Finite ∧ Γ ⊆ J ∧ adjointSpan (Set.range X) Γ = J.toSubmodule := by
  obtain ⟨hRfin,hRgen,hcompl⟩ := finite_residual_set_generates_ideal
    X Q c b (tangentIdeal A V hnorm) hgen hinput hbracket hdisjoint
  let : FiniteDimensional k (Submodule.span k (Set.range Q)) :=
    (Submodule.fg_iff_finiteDimensional _).mp (Submodule.fg_span (Set.finite_range Q))
  have hQ : FiniteDimensional k (A ⧸ tangentIdeal A V hnorm) :=
    (Submodule.quotientEquivOfIsCompl (tangentIdeal A V hnorm).toSubmodule
      (Submodule.span k (Set.range Q)) hcompl.symm).symm.finiteDimensional
  apply tangent_rank_two_alternative A V hV hnorm hdim X
    (quotientResiduals X Q c b) hRfin ?_ hRgen hQ
  rintro z (⟨i,rfl⟩ | ⟨⟨i,j⟩,rfl⟩)
  · exact hinput i
  · exact hbracket i j

end
end Closure.TangentRankTwo
