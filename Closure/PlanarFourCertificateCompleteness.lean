module

public import Closure.PlanarGenericCertificateAlternative
public import Closure.PlanarTangentRankCompleteness
public import Closure.PlanarNormalizedQuotientCompleteness
public import Closure.PlanarFiniteStageExhaustion

@[expose] public section

/-!
# Completeness of the four proof-level certificates

For every finite list of rational polynomial plane fields, infinite dimension
is equivalent to one of the four Stage38 proof-level certificates. The primitive
direction, finite quotient relations, scalar models and orbit witnesses are
derived rather than assumed. In C3, `Valid` still contains an actual infinite
independent orbit: the theorem does not identify it with a finite executable
orbit certificate, and does not claim termination of a negative search.
-/

namespace Closure.PlanarCompleteness

noncomputable section

open Closure.Generic (PolyDer)
open Closure.PlanarPolynomial (FieldData)
open Closure.PlanarUnifiedCertificate (Kind Valid)

attribute [local instance] Closure.PlanarTangentRankCompleteness.parameterRationalAlgebra

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

/-- Completeness in the normalized direction branch, with no prescribed
quotient basis, tangent rank, scalar parametrization or independent orbit. -/
theorem normalized_infinite_has_certificate (ds : List FieldData) (V : PolyDer ℚ)
    (hdir : Closure.PlanarDirectionDiscovery.ValidDirection ds V)
    (hinf : ¬ FiniteDimensional ℚ (Closure.PlanarPolynomialClosure.generated ds)) :
    Valid ds .c2 ∨ Valid ds .c3 ∨ Valid ds .c4 := by
  classical
  obtain ⟨hV, hprimitive, hnorm⟩ := hdir
  by_cases hQ : FiniteDimensional ℚ
      ((Closure.PlanarPolynomialClosure.generated ds) ⧸
        Closure.Tangent.tangentIdeal (Closure.PlanarPolynomialClosure.generated ds) V hnorm)
  · rcases Closure.PlanarTangentRankCompleteness.c2_or_rank_one_or_two
      ds V hV hnorm hQ hinf with hc2 | ⟨_hfinite, hdim⟩
    · exact Or.inl hc2
    · exact Or.inr (Or.inl
        (Closure.PlanarNormalizedQuotientCompleteness.c3_of_finite_quotient_and_low_rank
          ds V hV hnorm hdim hQ hinf))
  · exact Or.inr (Or.inr
      (Closure.PlanarNormalizedQuotientCompleteness.c4_of_infinite_quotient
        ds V hprimitive hnorm hQ))

/-- Every infinite input admits one of the common proof-level certificates. -/
theorem infinite_has_certificate (ds : List FieldData)
    (hinf : ¬ FiniteDimensional ℚ (Closure.PlanarPolynomialClosure.generated ds)) :
    ∃ kind : Kind, Valid ds kind := by
  rcases c1_or_normalized_direction ds hinf with hc1 | ⟨V, hdir⟩
  · exact ⟨.c1, hc1⟩
  · rcases normalized_infinite_has_certificate ds V hdir hinf with hc2 | hc3 | hc4
    · exact ⟨.c2, hc2⟩
    · exact ⟨.c3, hc3⟩
    · exact ⟨.c4, hc4⟩

/-- Exact completeness of the Stage38 proof-level interface for rational input. -/
theorem infinite_iff_certificate (ds : List FieldData) :
    (¬ FiniteDimensional ℚ (Closure.PlanarPolynomialClosure.generated ds)) ↔
      ∃ kind : Kind, Valid ds kind := by
  constructor
  · exact infinite_has_certificate ds
  · rintro ⟨kind, h⟩
    exact Closure.PlanarUnifiedCertificate.sound ds kind h

/-- The explicit four-way form of the same mathematical criterion. -/
theorem infinite_iff_four (ds : List FieldData) :
    (¬ FiniteDimensional ℚ (Closure.PlanarPolynomialClosure.generated ds)) ↔
      Valid ds .c1 ∨ Valid ds .c2 ∨ Valid ds .c3 ∨ Valid ds .c4 := by
  rw [infinite_iff_certificate]
  constructor
  · rintro ⟨kind, h⟩
    cases kind with
    | c1 => exact Or.inl h
    | c2 => exact Or.inr (Or.inl h)
    | c3 => exact Or.inr (Or.inr (Or.inl h))
    | c4 => exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact ⟨.c1, h⟩
    · exact ⟨.c2, h⟩
    · exact ⟨.c3, h⟩
    · exact ⟨.c4, h⟩

theorem finite_iff_no_certificate (ds : List FieldData) :
    FiniteDimensional ℚ (Closure.PlanarPolynomialClosure.generated ds) ↔
      ∀ kind : Kind, ¬ Valid ds kind := by
  classical
  constructor
  · intro hfd kind hc
    exact Closure.PlanarUnifiedCertificate.sound ds kind hc hfd
  · intro hno
    by_contra hinf
    obtain ⟨kind, hc⟩ := infinite_has_certificate ds hinf
    exact hno kind hc

/-- The rational and complex generated algebras have the same finiteness answer. -/
theorem finite_complex_iff_finite_rational (ds : List FieldData) :
    FiniteDimensional ℂ
      (LieSubalgebra.lieSpan ℂ Closure.Plane.PlaneDerivation
        (Set.range (Closure.Plane.C1.FiniteStage.complexFamily ds))) ↔
      FiniteDimensional ℚ (Closure.PlanarPolynomialClosure.generated ds) := by
  rw [← Closure.Plane.C1.FiniteStage.baseAlgebra_generated_eq_complexLieSpan ds]
  constructor
  · exact Closure.Generic.finiteDimensional_of_baseAlgebra _
  · intro hfd
    letI := hfd
    exact Closure.Generic.baseSubspace_finiteDimensional
      (K := ℂ) (Closure.PlanarPolynomialClosure.generated ds).toSubmodule

theorem complex_infinite_iff_certificate (ds : List FieldData) :
    (¬ FiniteDimensional ℂ
      (LieSubalgebra.lieSpan ℂ Closure.Plane.PlaneDerivation
        (Set.range (Closure.Plane.C1.FiniteStage.complexFamily ds)))) ↔
      ∃ kind : Kind, Valid ds kind := by
  rw [finite_complex_iff_finite_rational, infinite_iff_certificate]

/-- Positive-side termination is unconditional and already executable.
The new completeness theorem identifies its exact semantic complement. -/
theorem eventually_closed_iff_no_certificate (ds : List FieldData) :
    (∃ fuel bs, Closure.PlanarPolynomialClosure.check ds fuel = .closed bs) ↔
      ∀ kind : Kind, ¬ Valid ds kind := by
  rw [Closure.PlanarPolynomialClosure.exists_closed_iff_finiteDimensional,
    finite_iff_no_certificate]

/-- An exhaustive semantic dichotomy. The right disjunct is proof-level;
this statement alone is not a terminating implementation of a two-sided search. -/
theorem closed_or_certificate (ds : List FieldData) :
    (∃ fuel bs, Closure.PlanarPolynomialClosure.check ds fuel = .closed bs) ∨
      ∃ kind : Kind, Valid ds kind := by
  classical
  by_cases hfd : FiniteDimensional ℚ (Closure.PlanarPolynomialClosure.generated ds)
  · exact Or.inl ((Closure.PlanarPolynomialClosure.exists_closed_iff_finiteDimensional ds).mpr hfd)
  · exact Or.inr (infinite_has_certificate ds hfd)

end
end Closure.PlanarCompleteness
