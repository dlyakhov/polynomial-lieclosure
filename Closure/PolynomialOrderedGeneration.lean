module

public import Closure.QuotientOrderedGeneration
public import Closure.SubspaceOperatorWords
public import Closure.TangentScalarAlternative

@[expose] public section

/-!
# Ordered powers for the actual polynomial scalar ideal

The scalar models of tangent ranks one and two admit finite seed sets
whose ordered powers under quotient representatives span the whole
scalar space. All scalar-ideal hypotheses are on that same space.
-/

namespace Closure.PolynomialOrdered

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

open Closure.Generic Closure.Tangent Closure.DifferentialTangent
open Closure.TangentRankTwo Closure.TangentScalar
open Closure.AbelianScalar Closure.PolynomialScalar
open Closure.CharacterGeneration Closure.SubspaceWords
open Closure.QuotientOrdered Closure.OrderedPowers

variable {k : Type*} [Field k]

/-- Ordered power generation for a given actual scalar model. The
restriction to C.space occurs before the scalar quotient argument. -/
theorem scalar_space_ordered_power_generation {ι : Type*} {m : ℕ}
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (J : LieIdeal k A)
    (C : Coordinates (ambientHom A) J)
    (hscalar : ∀ Z : tangentIdeal A V hnorm, ∃ c : k,
      C.spaceAction (Z : A) = c • (LinearMap.id : Module.End k C.space))
    (X : ι → A) (Q : Fin m → A)
    (hgen : LieSubalgebra.lieSpan k A (Set.range X) = ⊤)
    (hspan : Submodule.span k (Set.range Q) ⊔ (tangentIdeal A V hnorm).toSubmodule = ⊤)
    (G₀ : Set (ParamField k)) (hGfin : G₀.Finite) (hGsub : G₀ ⊆ C.space)
    (hGgen : operatorSpan (fun i => C.scalarAction (X i)) G₀ = C.space) :
    ∃ S : Set C.space, S.Finite ∧
      orderedPowerSpan (fun j => C.spaceAction (Q j)) S = ⊤ := by
  obtain ⟨S,hSfin,hSgen⟩ := finite_restricted_generators C.space
    (fun i => C.scalarAction (X i)) (fun i => C.spaceAction (X i))
    (fun _ _ => rfl) G₀ hGfin hGsub hGgen
  exact ⟨S,hSfin,orderedQuotientPowers_eq_top C.spaceAction
    (tangentIdeal A V hnorm) Q hspan hscalar X hgen S hSgen⟩

/-- Rank one: all mixed original words reduce to ordered powers of the
quotient representatives, while preserving the original dimension test. -/
theorem tangent_rank_one_ordered_reduction_of_quotient_relations
    {ι : Type*} [Finite ι] {m : ℕ}
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (hdim : Module.finrank (TangentConstants V)
      (constantsSpan (rationalExtension V) (tangentRationalCoefficients A V)) = 1)
    (X : ι → A) (Q : Fin m → A) (c : ι → Fin m → k)
    (b : Fin m → Fin m → Fin m → k)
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
      ∃ S : Set C.space, S.Finite ∧
        orderedPowerSpan (fun j => C.spaceAction (Q j)) S = ⊤ := by
  obtain ⟨C,hbase,hconst,hfd,hzero,G₀,hGfin,hGsub,hGK,hGgen⟩ :=
    tangent_rank_one_scalar_reduction_of_quotient_relations
      A V hV hnorm hdim X Q c b hgen hinput hbracket hdisjoint
  obtain ⟨_,_,hcompl⟩ := finite_residual_set_generates_ideal
    X Q c b (tangentIdeal A V hnorm) hgen hinput hbracket hdisjoint
  have hspan : Submodule.span k (Set.range Q) ⊔
      (tangentIdeal A V hnorm).toSubmodule = ⊤ := codisjoint_iff.mp hcompl.codisjoint
  have hscalar : ∀ Z : tangentIdeal A V hnorm, ∃ c : k,
      C.spaceAction (Z : A) = c • (LinearMap.id : Module.End k C.space) := by
    intro Z
    exact ⟨0,by simpa only [zero_smul] using hzero Z⟩
  exact ⟨C,hbase,hconst,hfd,hzero,
    scalar_space_ordered_power_generation A V hnorm _ C hscalar
      X Q hgen hspan G₀ hGfin hGsub hGgen⟩

/-- Rank two: the negative polynomial-orbit witness is retained; the
positive branch has ordered power generators in the very same scalar
model in which all tangent elements act by ground-field scalars. -/
theorem tangent_rank_two_ordered_alternative_of_quotient_relations [CharZero k]
    {ι : Type*} [Finite ι] {m : ℕ}
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (hdim : Module.finrank (TangentConstants V)
      (constantsSpan (rationalExtension V) (tangentRationalCoefficients A V)) = 2)
    (X : ι → A) (Q : Fin m → A) (c : ι → Fin m → k)
    (b : Fin m → Fin m → Fin m → k)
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
        ∃ S : Set C.space, S.Finite ∧
          orderedPowerSpan (fun j => C.spaceAction (Q j)) S = ⊤ := by
  rcases tangent_rank_two_scalar_alternative_of_quotient_relations
      A V hV hnorm hdim X Q c b hgen hinput hbracket hdisjoint with hneg | hpos
  · exact Or.inl hneg
  · obtain ⟨J,hJ,habel,hJI,Γ,hΓfin,hΓJ,hΓgen,C,hbase,hconst,hfd,hscalar,
      G₀,hGfin,hGsub,hGK,hGgen⟩ := hpos
    obtain ⟨_,_,hcompl⟩ := finite_residual_set_generates_ideal
      X Q c b (tangentIdeal A V hnorm) hgen hinput hbracket hdisjoint
    have hspan : Submodule.span k (Set.range Q) ⊔
        (tangentIdeal A V hnorm).toSubmodule = ⊤ := codisjoint_iff.mp hcompl.codisjoint
    exact Or.inr ⟨J,hJ,habel,hJI,Γ,hΓfin,hΓJ,hΓgen,C,hbase,hconst,hfd,hscalar,
      scalar_space_ordered_power_generation A V hnorm J C hscalar
        X Q hgen hspan G₀ hGfin hGsub hGgen⟩

end
end Closure.PolynomialOrdered
