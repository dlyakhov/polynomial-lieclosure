module

public import Closure.PolynomialOrderedGeneration
public import Closure.SequentialOrbitCertificates

@[expose] public section

/-!
# Sequential orbit certificates for actual polynomial tangent models

The scalar models and quotient representatives are precisely those proved
in Stage 12. Ordered generation is converted to successive orbit closures,
and finite-dimensionality is equivalent to a finite stabilization certificate.
No total procedure for excluding polynomial orbit relations is assumed.
-/

namespace Closure.PolynomialSequential

noncomputable section

open Closure.Generic Closure.Tangent Closure.DifferentialTangent
open Closure.TangentRankTwo Closure.TangentScalar
open Closure.AbelianScalar Closure.PolynomialScalar
open Closure.CharacterGeneration Closure.OrderedPowers Closure.SequentialOperators

variable {k : Type*} [Field k]

/-- The exact certificate criterion for the same actual scalar model.
The equivalence of its dimension with A is supplied by the earlier structural
reduction, and the generated-space hypothesis is supplied by Stage 12. -/
theorem scalar_model_finiteDimensional_iff_certificate
    {A : LieSubalgebra k (PolyDer k)} {J : LieIdeal k A}
    (C : Coordinates (ambientHom A) J) {m : ℕ} (Q : Fin m → A)
    (S : Set C.space) (hS : S.Finite)
    (hgen : orderedPowerSpan (fun j => C.spaceAction (Q j)) S = ⊤)
    (hfd : FiniteDimensional k A ↔ FiniteDimensional k C.space) :
    FiniteDimensional k A ↔ ∃ U : Submodule k C.space,
      OrbitCertificate (fun j => C.spaceAction (Q j))
        (Submodule.span k S) (List.finRange m) U := by
  have htop : FiniteDimensional k
      (orderedPowerSpan (fun j => C.spaceAction (Q j)) S) ↔
        FiniteDimensional k C.space := by
    rw [hgen]
    constructor
    · intro h
      let : FiniteDimensional k (⊤ : Submodule k C.space) := h
      exact Module.Finite.of_surjective (⊤ : Submodule k C.space).subtype
        (fun x => ⟨⟨x,by trivial⟩,rfl⟩)
    · intro h
      let := h
      infer_instance
  exact (hfd.trans htop.symm).trans
    (orderedPowerSpan_finiteDimensional_iff_certificate _ S hS)

/-- Tangent rank one: exact sequential generation and the positive finite
certificate criterion, with the original polynomial dimension test retained. -/
theorem tangent_rank_one_sequential_reduction_of_quotient_relations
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
        nestedClosure (fun j => C.spaceAction (Q j)) (Submodule.span k S) = ⊤ ∧
        (FiniteDimensional k A ↔ ∃ U : Submodule k C.space,
          OrbitCertificate (fun j => C.spaceAction (Q j))
            (Submodule.span k S) (List.finRange m) U) := by
  obtain ⟨C,hbase,hconst,hfd,hzero,S,hSfin,hSgen⟩ :=
    Closure.PolynomialOrdered.tangent_rank_one_ordered_reduction_of_quotient_relations
      A V hV hnorm hdim X Q c b hgen hinput hbracket hdisjoint
  refine ⟨C,hbase,hconst,hfd,hzero,S,hSfin,?_,?_⟩
  · exact (orderedPowerSpan_eq_nestedClosure _ S).symm.trans hSgen
  · exact scalar_model_finiteDimensional_iff_certificate C Q S hSfin hSgen hfd

/-- Tangent rank two: retain the existing negative polynomial-orbit witness;
in the scalar branch, prove exact sequential generation and finite certificates. -/
theorem tangent_rank_two_sequential_alternative_of_quotient_relations [CharZero k]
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
          nestedClosure (fun j => C.spaceAction (Q j)) (Submodule.span k S) = ⊤ ∧
        (FiniteDimensional k A ↔ ∃ U : Submodule k C.space,
          OrbitCertificate (fun j => C.spaceAction (Q j))
            (Submodule.span k S) (List.finRange m) U) := by
  rcases Closure.PolynomialOrdered.tangent_rank_two_ordered_alternative_of_quotient_relations
      A V hV hnorm hdim X Q c b hgen hinput hbracket hdisjoint with hneg | hpos
  · exact Or.inl hneg
  · obtain ⟨J,hJ,habel,hJI,Γ,hΓfin,hΓJ,hΓgen,C,hbase,hconst,hfd,hscalar,
      S,hSfin,hSgen⟩ := hpos
    refine Or.inr ⟨J,hJ,habel,hJI,Γ,hΓfin,hΓJ,hΓgen,C,hbase,hconst,hfd,hscalar,
      S,hSfin,?_,?_⟩
    · exact (orderedPowerSpan_eq_nestedClosure _ S).symm.trans hSgen
    · exact scalar_model_finiteDimensional_iff_certificate C Q S hSfin hSgen hfd

end
end Closure.PolynomialSequential
