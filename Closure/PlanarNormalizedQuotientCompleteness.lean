module

public import Closure.PlanarUnifiedCertificate
public import Closure.PolynomialSequentialAlternative
public import Closure.PlanarTangentResidualReduction
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

/-!
# Quotient and low tangent-rank completeness

A finite transverse quotient supplies its own basis lifts and all quotient
relations. At constants-field tangent rank one or two, an infinite original
algebra therefore supplies an actual independent polynomial adjoint orbit.
An infinite transverse quotient supplies a C4 certificate. No orbit or
quotient presentation is assumed as an extra certificate hypothesis.
-/

namespace Closure.PlanarNormalizedQuotientCompleteness

noncomputable section

open Closure.Generic (PolyDer PrimitiveField polynomialDeterminant)
open Closure.Tangent
open Closure.PlanarPolynomial (FieldData)
open Closure.PlanarUnifiedCertificate (Valid)
open scoped BigOperators

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

abbrev parameterFieldAlgebra (k : Type*) [Field k] :
    Algebra k (Closure.Generic.ParamField k) := inferInstance

local instance parameterRationalAlgebra : Algebra ℚ (Closure.Generic.ParamField ℚ) :=
  parameterFieldAlgebra ℚ

/-- Finite-dimensionality of a quotient gives actual basis lifts and every
generator and bracket relation required by the tangent reduction. -/
theorem exists_quotient_relations
    {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (I : LieIdeal k L) (X : ι → L) (hfin : FiniteDimensional k (L ⧸ I)) :
    ∃ (m : ℕ) (Q : Fin m → L) (c : ι → Fin m → k)
      (b : Fin m → Fin m → Fin m → k),
      (∀ i, generatorResidual X Q c i ∈ I) ∧
      (∀ i j, bracketResidual Q b i j ∈ I) ∧
      Disjoint (Submodule.span k (Set.range Q)) I.toSubmodule := by
  classical
  let := hfin
  let B := Module.finBasis k (L ⧸ I)
  choose Q hQ using fun j => quotientProjection_surjective I (B j)
  let c := fun i j => B.repr (quotientProjection I (X i)) j
  let b := fun i j a => B.repr (quotientProjection I ⁅Q i,Q j⁆) a
  refine ⟨Module.finrank k (L ⧸ I), Q, c, b, ?_, ?_, ?_⟩
  · intro i
    apply (quotientProjection_eq_zero I _).mp
    simp only [generatorResidual, map_sub, map_sum, map_smul, hQ, c,
      B.sum_repr, sub_self]
  · intro i j
    apply (quotientProjection_eq_zero I _).mp
    simp only [bracketResidual, map_sub, map_sum, map_smul, hQ, b,
      B.sum_repr, sub_self]
  · apply quotient_lifts_disjoint
    simpa only [hQ] using B.linearIndependent

/-- Infinite-dimensional quotients contain four independent lifted classes. -/
theorem exists_four_independent_quotient_lifts
    {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (I : LieIdeal k L) (hinf : ¬ FiniteDimensional k (L ⧸ I)) :
    ∃ Q : Fin 4 → L, LinearIndependent k (fun j => quotientProjection I (Q j)) := by
  classical
  have hrank : Cardinal.aleph0 ≤ Module.rank k (L ⧸ I) := by
    apply not_lt.mp
    intro h
    exact hinf (Module.rank_lt_aleph0_iff.mp h)
  obtain ⟨q, hq⟩ := exists_linearIndependent_of_le_rank
    ((show (4 : Cardinal) < Cardinal.aleph0 from Cardinal.natCast_lt_aleph0).le.trans hrank)
  choose Q hQ using fun j => quotientProjection_surjective I (q j)
  exact ⟨Q, by simpa only [hQ] using hq⟩

/-- The infinite quotient branch gives an actual C4 certificate for the
literal original rational input. -/
theorem c4_of_infinite_quotient (ds : List FieldData) (V : PolyDer ℚ)
    (hprimitive : PrimitiveField V)
    (hnorm : NormalizedBy (Closure.PlanarPolynomialClosure.generated ds) V)
    (hinf : ¬ FiniteDimensional ℚ
      ((Closure.PlanarPolynomialClosure.generated ds) ⧸
        tangentIdeal (Closure.PlanarPolynomialClosure.generated ds) V hnorm)) :
    Valid ds .c4 := by
  obtain ⟨Q, hQ⟩ := exists_four_independent_quotient_lifts
    (tangentIdeal (Closure.PlanarPolynomialClosure.generated ds) V hnorm) hinf
  exact .transverseWitness V hprimitive hnorm (fun j => (Q j : PolyDer ℚ))
    (fun j => (Q j).property)
    ((quotient_independent_iff_determinants
      (Closure.PlanarPolynomialClosure.generated ds) V hnorm hprimitive Q).mp hQ)

/-- At constants-field tangent rank one, the finite quotient relations and
scalar generators are derived, and infinity has a polynomial adjoint witness. -/
theorem independent_orbit_of_rank_one
    {k ι : Type*} [Field k] [Finite ι]
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (hdim : Module.finrank (Closure.TangentRankTwo.TangentConstants V)
      (Closure.DifferentialTangent.constantsSpan (rationalExtension V)
        (tangentRationalCoefficients A V)) = 1)
    (X : ι → A) (hgen : LieSubalgebra.lieSpan k A (Set.range X) = ⊤)
    (hQ : FiniteDimensional k (A ⧸ tangentIdeal A V hnorm))
    (hinf : ¬ FiniteDimensional k A) :
    ∃ U E : PolyDer k, U ∈ A ∧ E ∈ A ∧ E ≠ 0 ∧
      LinearIndependent k (fun n : ℕ => (fun D : PolyDer k => ⁅U,D⁆)^[n] E) := by
  obtain ⟨m,Q,c,b,hinput,hbracket,hdisjoint⟩ :=
    exists_quotient_relations (tangentIdeal A V hnorm) X hQ
  obtain ⟨C,_hbase,_hconst,hfd,_hzero,S,hSfin,hSgen⟩ :=
    Closure.PolynomialOrdered.tangent_rank_one_ordered_reduction_of_quotient_relations
      A V hV hnorm hdim X Q c b hgen hinput hbracket hdisjoint
  obtain ⟨j,E,hEA,hE,hli⟩ :=
    Closure.PolynomialSequential.scalar_model_infinite_polynomial_witness
      C Q S hSfin hSgen hfd hinf
  exact ⟨(Q j : PolyDer k),E,(Q j).property,hEA,hE,hli⟩

/-- At constants-field tangent rank two, both the nonconstant-character
branch and the remaining scalar branch yield actual polynomial adjoint orbits. -/
theorem independent_orbit_of_rank_two
    {k ι : Type*} [Field k] [CharZero k] [Finite ι]
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (hdim : Module.finrank (Closure.TangentRankTwo.TangentConstants V)
      (Closure.DifferentialTangent.constantsSpan (rationalExtension V)
        (tangentRationalCoefficients A V)) = 2)
    (X : ι → A) (hgen : LieSubalgebra.lieSpan k A (Set.range X) = ⊤)
    (hQ : FiniteDimensional k (A ⧸ tangentIdeal A V hnorm))
    (hinf : ¬ FiniteDimensional k A) :
    ∃ U E : PolyDer k, U ∈ A ∧ E ∈ A ∧ E ≠ 0 ∧
      LinearIndependent k (fun n : ℕ => (fun D : PolyDer k => ⁅U,D⁆)^[n] E) := by
  obtain ⟨m,Q,c,b,hinput,hbracket,hdisjoint⟩ :=
    exists_quotient_relations (tangentIdeal A V hnorm) X hQ
  rcases Closure.PolynomialOrdered.tangent_rank_two_ordered_alternative_of_quotient_relations
      A V hV hnorm hdim X Q c b hgen hinput hbracket hdisjoint with hneg | hpos
  · exact hneg.2
  · obtain ⟨J,_hJ,_habel,_hJI,Γ,_hΓfin,_hΓJ,_hΓgen,
        C,_hbase,_hconst,hfd,_hscalar,S,hSfin,hSgen⟩ := hpos
    obtain ⟨j,E,hEA,hE,hli⟩ :=
      Closure.PolynomialSequential.scalar_model_infinite_polynomial_witness
        C Q S hSfin hSgen hfd hinf
    exact ⟨(Q j : PolyDer k),E,(Q j).property,hEA,hE,hli⟩

/-- Every actual rational polynomial independent orbit can be represented
by the raw coefficient type used by the unified C3 constructor. -/
theorem c3_of_polynomial_orbit (ds : List FieldData) (U E : PolyDer ℚ)
    (hU : U ∈ Closure.PlanarPolynomialClosure.generated ds)
    (hE : E ∈ Closure.PlanarPolynomialClosure.generated ds)
    (hli : LinearIndependent ℚ
      (fun n : ℕ => (fun D : PolyDer ℚ => ⁅U,D⁆)^[n] E)) : Valid ds .c3 := by
  obtain ⟨u,hu⟩ := FieldData.value_surjective U
  obtain ⟨e,he⟩ := FieldData.value_surjective E
  exact .orbitWitness u e (by simpa only [hu] using hU)
    (by simpa only [he] using hE) (by simpa only [hu,he] using hli)

/-- The low-rank tangent branch is complete at the proof-level C3 interface;
no assumed scalar parametrization or supplied quotient presentation remains. -/
theorem c3_of_finite_quotient_and_low_rank (ds : List FieldData) (V : PolyDer ℚ)
    (hV : V ≠ 0)
    (hnorm : NormalizedBy (Closure.PlanarPolynomialClosure.generated ds) V)
    (hdim : Module.finrank (Closure.TangentRankTwo.TangentConstants V)
      (Closure.DifferentialTangent.constantsSpan (rationalExtension V)
        (tangentRationalCoefficients (Closure.PlanarPolynomialClosure.generated ds) V)) = 1 ∨
      Module.finrank (Closure.TangentRankTwo.TangentConstants V)
        (Closure.DifferentialTangent.constantsSpan (rationalExtension V)
          (tangentRationalCoefficients (Closure.PlanarPolynomialClosure.generated ds) V)) = 2)
    (hQ : FiniteDimensional ℚ
      ((Closure.PlanarPolynomialClosure.generated ds) ⧸
        tangentIdeal (Closure.PlanarPolynomialClosure.generated ds) V hnorm))
    (hinf : ¬ FiniteDimensional ℚ (Closure.PlanarPolynomialClosure.generated ds)) :
    Valid ds .c3 := by
  have hex : ∃ U E : PolyDer ℚ, U ∈ Closure.PlanarPolynomialClosure.generated ds ∧
      E ∈ Closure.PlanarPolynomialClosure.generated ds ∧ E ≠ 0 ∧
      LinearIndependent ℚ (fun n : ℕ => (fun D : PolyDer ℚ => ⁅U,D⁆)^[n] E) := by
    rcases hdim with hdim | hdim
    · exact independent_orbit_of_rank_one _ V hV hnorm hdim
        (Closure.PlanarTangentResidual.inputFamily ds)
        (Closure.PlanarTangentResidual.inputFamily_generates ds) hQ hinf
    · exact independent_orbit_of_rank_two _ V hV hnorm hdim
        (Closure.PlanarTangentResidual.inputFamily ds)
        (Closure.PlanarTangentResidual.inputFamily_generates ds) hQ hinf
  obtain ⟨U,E,hU,hE,_hne,hli⟩ := hex
  exact c3_of_polynomial_orbit ds U E hU hE hli

end
end Closure.PlanarNormalizedQuotientCompleteness
