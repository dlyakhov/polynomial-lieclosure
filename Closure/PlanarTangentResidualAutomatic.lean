module

public import Closure.PlanarTangentResidualReduction
public import Closure.PlanarPolynomialCoordinates
public import Closure.PlanarTransverseQuotient

@[expose] public section

/-!
# Automatic quotient coordinates and complete tangent residual generation

The transverse quotient algorithm supplies the actual independent lifts.
The complete rational coordinate solver computes every input and bracket row.
No coordinate relation or membership of a quotient lift is supplied externally.
A finite quotient answer therefore produces finite raw residuals whose
adjoint words generate the complete actual tangent ideal.
-/

namespace Closure.PlanarTangentResidual

open Closure.Generic
open Closure.PlanarPolynomial (FieldData BivariateData polynomialValue)
open Closure.PlanarDirectionTests
open scoped BigOperators

/-- Compute determinant coordinates and transport only the known list length. -/
def coordinateRow (v : FieldData) (qs : List FieldData) (d : FieldData) : Vector ℚ qs.length :=
  Vector.cast (List.length_map (f := determinant v))
    (PlanarPolynomialCoordinates.coefficients (qs.map (determinant v)) (determinant v d))

/-- Automatically computed rows for the original input fields. -/
def inputRows (v : FieldData) (ds qs : List FieldData) : InputRows ds qs :=
  fun i => coordinateRow v qs (ds.get i)

/-- Automatically computed rows for all quotient-lift brackets. -/
def bracketRows (v : FieldData) (qs : List FieldData) : BracketRows qs :=
  fun i j => coordinateRow v qs ((qs.get i).bracket (qs.get j))

/-- Raw finite residual generators, with all rational coordinates computed internally. -/
def automaticResiduals (v : FieldData) (ds qs : List FieldData) : List FieldData :=
  residuals ds qs (inputRows v ds qs) (bracketRows v qs)

noncomputable section

/-- The computed field row gives exactly the target determinant coordinates. -/
theorem coordinateRow_sound (v : FieldData) (qs : List FieldData) (d : FieldData)
    (hli : LinearIndependent ℚ
      (fun j : Fin qs.length => polynomialDeterminant v.value (qs.get j).value))
    (hm : polynomialValue (determinant v d) ∈
      GreedyBasis.listSpan (k := ℚ) polynomialValue (qs.map (determinant v))) :
    (∑ j : Fin qs.length, (coordinateRow v qs d)[j.val] •
      polynomialDeterminant v.value (qs.get j).value) = polynomialDeterminant v.value d.value := by
  have hi : PlanarPolynomialCoordinates.independent (qs.map (determinant v)) = true :=
    (PlanarTransverseQuotient.independent_spec v qs).mpr hli
  have hrec := PlanarPolynomialCoordinates.coefficients_reconstruct
    (qs.map (determinant v)) (determinant v d)
    ((PlanarPolynomialCoordinates.independent_spec _).mp hi) hm
  rw [PlanarPolynomialCoordinates.linearCombination_value] at hrec
  calc
    (∑ j : Fin qs.length, (coordinateRow v qs d)[j.val] •
      polynomialDeterminant v.value (qs.get j).value) =
        ∑ i : Fin (qs.map (determinant v)).length,
          (PlanarPolynomialCoordinates.coefficients
            (qs.map (determinant v)) (determinant v d))[i.val] •
            polynomialValue ((qs.map (determinant v)).get i) := by
      apply Fintype.sum_equiv (finCongr (List.length_map (f := determinant v)).symm)
      intro j
      simp [coordinateRow]
    _ = polynomialValue (determinant v d) := hrec
    _ = polynomialDeterminant v.value d.value := determinant_value v d

/-- A finite quotient result makes every automatically computed relation pass the exact checker. -/
theorem automaticRelationsCheck_true (v : FieldData) (ds qs : List FieldData) (dimension : ℕ)
    (hn : Tangent.NormalizedBy (PlanarPolynomialClosure.generated ds) v.value)
    (hv : PrimitiveField v.value)
    (h : PlanarTransverseQuotient.check v ds = .finiteBasis qs dimension) :
    relationsCheck v ds qs (inputRows v ds qs) (bracketRows v qs) = true := by
  obtain ⟨hli, hqs, _⟩ := PlanarTransverseQuotient.check_finite_sound v ds qs dimension hn hv h
  apply (relationsCheck_eq_true_iff v ds qs _ _).mpr
  constructor
  · intro i
    exact (coordinateRow_sound v qs (ds.get i) hli
      (PlanarTransverseQuotient.finite_determinant_mem_span v ds qs dimension hn hv h
        (ds.get i) (input_mem_generated ds i))).symm
  · intro i j
    have hbr : ((qs.get i).bracket (qs.get j)).value ∈ PlanarPolynomialClosure.generated ds := by
      rw [FieldData.bracket_value]
      exact (PlanarPolynomialClosure.generated ds).lie_mem
        (hqs _ (List.get_mem qs i)) (hqs _ (List.get_mem qs j))
    simpa only [bracketRows, FieldData.bracket_value] using
      (coordinateRow_sound v qs ((qs.get i).bracket (qs.get j)) hli
        (PlanarTransverseQuotient.finite_determinant_mem_span v ds qs dimension hn hv h _ hbr)).symm

/-- Every automatic residual is an actual algebra element and a polynomial tangent field. -/
theorem automaticResiduals_sound (v : FieldData) (ds qs : List FieldData) (dimension : ℕ)
    (hn : Tangent.NormalizedBy (PlanarPolynomialClosure.generated ds) v.value)
    (hv : PrimitiveField v.value)
    (h : PlanarTransverseQuotient.check v ds = .finiteBasis qs dimension)
    (r : FieldData) (hr : r ∈ automaticResiduals v ds qs) :
    r.value ∈ PlanarPolynomialClosure.generated ds ∧ Tangent.IsTangent v.value r.value := by
  have hqs := (PlanarTransverseQuotient.check_finite_sound v ds qs dimension hn hv h).2.1
  exact ⟨residuals_mem_generated ds qs hqs _ _ r hr,
    relationsCheck_tangent v ds qs _ _ hv (automaticRelationsCheck_true v ds qs dimension hn hv h) r hr⟩

/-- Complete ideal generation from the automatic quotient answer; no answer
assumption concerning residuals, coordinates, or lift membership remains. -/
theorem automaticResiduals_generate_ideal (v : FieldData) (ds qs : List FieldData) (dimension : ℕ)
    (hn : Tangent.NormalizedBy (PlanarPolynomialClosure.generated ds) v.value)
    (hv : PrimitiveField v.value)
    (h : PlanarTransverseQuotient.check v ds = .finiteBasis qs dimension) :
    Tangent.adjointSpan (k := ℚ) (Set.range (inputFamily ds))
      (liftedResidualSet ds (automaticResiduals v ds qs)) =
        (Tangent.tangentIdeal (PlanarPolynomialClosure.generated ds) v.value hn).toSubmodule := by
  obtain ⟨hli, hqs, _⟩ := PlanarTransverseQuotient.check_finite_sound v ds qs dimension hn hv h
  exact residuals_generate_ideal ds qs v hqs hv hn _ _
    (automaticRelationsCheck_true v ds qs dimension hn hv h) hli

/-- Direct bridge from the Stage27 checked direction to the fully generated ideal. -/
theorem automaticResiduals_generate_preparedIdeal (v : FieldData) (ds qs : List FieldData)
    (dimension : ℕ) (hv : PrimitiveField v.value) (hn : candidateCheck ds v = true)
    (h : PlanarTransverseQuotient.check v ds = .finiteBasis qs dimension) :
    Tangent.adjointSpan (k := ℚ) (Set.range (inputFamily ds))
      (liftedResidualSet ds (automaticResiduals v ds qs)) =
        (PlanarDirectionTests.preparedIdeal ds v hv hn).toSubmodule :=
  automaticResiduals_generate_ideal v ds qs dimension (candidateCheck_normalizedBy ds v hv hn) hv h

theorem automaticResiduals_length (v : FieldData) (ds qs : List FieldData) :
    (automaticResiduals v ds qs).length = ds.length + qs.length * qs.length :=
  residuals_length ds qs _ _

end
end Closure.PlanarTangentResidual
