module

public import Closure.PlanarTangentResidualData
public import Closure.TangentResidualReduction
public import Closure.TangentGenerated

@[expose] public section

/-!
# The finite computed residuals generate the entire actual tangent ideal

The input family generates its actual Lie closure by construction. Quotient
lifts carry membership supplied by the computed closure stages; no generation
answer is assumed. Exact coordinate checks and determinant independence then
instantiate the residual-ideal theorem for this actual algebra and for the
literal residual fields returned by the executable computation.
-/

namespace Closure.PlanarTangentResidual

open Closure.Generic
open Closure.PlanarPolynomial (FieldData)
open Closure.PlanarDirectionTests
open scoped BigOperators

noncomputable section

/-- Original raw inputs as elements of the actual algebra they generate. -/
def inputFamily (ds : List FieldData) : Fin ds.length → PlanarPolynomialClosure.generated ds :=
  fun i => ⟨(ds.get i).value, input_mem_generated ds i⟩

@[simp] theorem inputFamily_coe (ds : List FieldData) (i : Fin ds.length) :
    (inputFamily ds i : PolyDer ℚ) = (ds.get i).value := rfl

/-- Generation inside the subtype is proved from the original raw input list. -/
theorem inputFamily_generates (ds : List FieldData) :
    LieSubalgebra.lieSpan ℚ (PlanarPolynomialClosure.generated ds)
      (Set.range (inputFamily ds)) = ⊤ := by
  apply Tangent.lieSpan_subtype_eq_top_of_ambient_span_eq
  change LieSubalgebra.lieSpan ℚ (PolyDer ℚ)
    (Set.range (GreedyBasis.family FieldData.value ds)) = PlanarPolynomialClosure.generated ds
  rw [GreedyBasis.range_family]
  rfl

/-- Actual quotient lifts, with their algebra membership already verified by the producing stage. -/
def liftFamily (ds qs : List FieldData)
    (hqs : ∀ q ∈ qs, q.value ∈ PlanarPolynomialClosure.generated ds) :
    Fin qs.length → PlanarPolynomialClosure.generated ds :=
  fun j => ⟨(qs.get j).value, hqs _ (List.get_mem qs j)⟩

@[simp] theorem liftFamily_coe (ds qs : List FieldData)
    (hqs : ∀ q ∈ qs, q.value ∈ PlanarPolynomialClosure.generated ds) (j : Fin qs.length) :
    (liftFamily ds qs hqs j : PolyDer ℚ) = (qs.get j).value := rfl

/-- Interpret a finite raw output list as a subset of the actual generated algebra. -/
def liftedResidualSet (ds rs : List FieldData) : Set (PlanarPolynomialClosure.generated ds) :=
  {D | ∃ r ∈ rs, (D : PolyDer ℚ) = r.value}

@[simp] theorem semantic_generatorResidual_coe (ds qs : List FieldData)
    (hqs : ∀ q ∈ qs, q.value ∈ PlanarPolynomialClosure.generated ds)
    (c : InputRows ds qs) (i : Fin ds.length) :
    ((Tangent.generatorResidual (inputFamily ds) (liftFamily ds qs hqs)
      (fun i j => (c i)[j.val]) i : PlanarPolynomialClosure.generated ds) : PolyDer ℚ) =
        (generatorResidual ds qs c i).value := by
  simp [Tangent.generatorResidual, generatorResidual_value]

@[simp] theorem semantic_bracketResidual_coe (ds qs : List FieldData)
    (hqs : ∀ q ∈ qs, q.value ∈ PlanarPolynomialClosure.generated ds)
    (b : BracketRows qs) (i j : Fin qs.length) :
    ((Tangent.bracketResidual (liftFamily ds qs hqs)
      (fun i j a => (b i j)[a.val]) i j : PlanarPolynomialClosure.generated ds) : PolyDer ℚ) =
        (bracketResidual qs b i j).value := by
  simp [Tangent.bracketResidual, bracketResidual_value]

/-- The returned list contains precisely the residual set in the ideal-generation theorem. -/
theorem liftedResidualSet_eq_quotientResiduals (ds qs : List FieldData)
    (hqs : ∀ q ∈ qs, q.value ∈ PlanarPolynomialClosure.generated ds)
    (c : InputRows ds qs) (b : BracketRows qs) :
    liftedResidualSet ds (residuals ds qs c b) =
      Tangent.quotientResiduals (inputFamily ds) (liftFamily ds qs hqs)
        (fun i j => (c i)[j.val]) (fun i j a => (b i j)[a.val]) := by
  ext D
  constructor
  · rintro ⟨r, hr, he⟩
    rcases (mem_residuals ds qs c b r).mp hr with ⟨i, rfl⟩ | ⟨i, j, rfl⟩
    · apply Or.inl
      refine ⟨i, ?_⟩
      apply Subtype.ext
      simpa only [semantic_generatorResidual_coe] using he.symm
    · apply Or.inr
      refine ⟨(i,j), ?_⟩
      apply Subtype.ext
      simpa only [semantic_bracketResidual_coe] using he.symm
  · rintro (⟨i, rfl⟩ | ⟨⟨i,j⟩, rfl⟩)
    · exact ⟨generatorResidual ds qs c i, generatorResidual_mem_residuals ds qs c b i,
        semantic_generatorResidual_coe ds qs hqs c i⟩
    · exact ⟨bracketResidual qs b i j, bracketResidual_mem_residuals ds qs c b i j,
        semantic_bracketResidual_coe ds qs hqs b i j⟩

/-- The raw check supplies all actual quotient relations used in the theorem. -/
theorem checked_semantic_relations (ds qs : List FieldData) (v : FieldData)
    (hqs : ∀ q ∈ qs, q.value ∈ PlanarPolynomialClosure.generated ds)
    (c : InputRows ds qs) (b : BracketRows qs) (h : relationsCheck v ds qs c b = true) :
    Tangent.DeterminantRelations (PlanarPolynomialClosure.generated ds) v.value
      (inputFamily ds) (liftFamily ds qs hqs)
      (fun i j => (c i)[j.val]) (fun i j a => (b i j)[a.val]) := by
  simpa [Tangent.DeterminantRelations, DeterminantRelations] using
    (relationsCheck_eq_true_iff v ds qs c b).mp h

/-- Every computed seed is an actual member of the prepared tangent ideal. -/
theorem residuals_mem_ideal (ds qs : List FieldData) (v : FieldData)
    (hqs : ∀ q ∈ qs, q.value ∈ PlanarPolynomialClosure.generated ds)
    (hv : PrimitiveField v.value)
    (hn : Tangent.NormalizedBy (PlanarPolynomialClosure.generated ds) v.value)
    (c : InputRows ds qs) (b : BracketRows qs) (hc : relationsCheck v ds qs c b = true)
    (r : FieldData) (hr : r ∈ residuals ds qs c b) :
    (⟨r.value, residuals_mem_generated ds qs hqs c b r hr⟩ : PlanarPolynomialClosure.generated ds) ∈
      Tangent.tangentIdeal (PlanarPolynomialClosure.generated ds) v.value hn :=
  relationsCheck_tangent v ds qs c b hv hc r hr

/-- Checked coordinates and independent quotient lifts generate the *whole*
tangent ideal by finite adjoint words in the original input fields. -/
theorem residuals_generate_ideal (ds qs : List FieldData) (v : FieldData)
    (hqs : ∀ q ∈ qs, q.value ∈ PlanarPolynomialClosure.generated ds)
    (hv : PrimitiveField v.value)
    (hn : Tangent.NormalizedBy (PlanarPolynomialClosure.generated ds) v.value)
    (c : InputRows ds qs) (b : BracketRows qs) (hc : relationsCheck v ds qs c b = true)
    (hli : LinearIndependent ℚ
      (fun j : Fin qs.length => polynomialDeterminant v.value (qs.get j).value)) :
    Tangent.adjointSpan (k := ℚ) (Set.range (inputFamily ds))
      (liftedResidualSet ds (residuals ds qs c b)) =
        (Tangent.tangentIdeal (PlanarPolynomialClosure.generated ds) v.value hn).toSubmodule := by
  rw [liftedResidualSet_eq_quotientResiduals ds qs hqs c b]
  exact (Tangent.tangent_residual_ideal_generation (PlanarPolynomialClosure.generated ds)
    v.value hn hv (inputFamily ds) (liftFamily ds qs hqs)
    (fun i j => (c i)[j.val]) (fun i j a => (b i j)[a.val])
    (inputFamily_generates ds) (checked_semantic_relations ds qs v hqs c b hc) hli).2.1

/-- The complete reduction includes the exact quotient dimension, finite seed
set, full ideal generation, and the transverse vector-space complement. -/
theorem residual_reduction (ds qs : List FieldData) (v : FieldData)
    (hqs : ∀ q ∈ qs, q.value ∈ PlanarPolynomialClosure.generated ds)
    (hv : PrimitiveField v.value)
    (hn : Tangent.NormalizedBy (PlanarPolynomialClosure.generated ds) v.value)
    (c : InputRows ds qs) (b : BracketRows qs) (hc : relationsCheck v ds qs c b = true)
    (hli : LinearIndependent ℚ
      (fun j : Fin qs.length => polynomialDeterminant v.value (qs.get j).value)) :
    FiniteDimensional ℚ
      (PlanarPolynomialClosure.generated ds ⧸
        Tangent.tangentIdeal (PlanarPolynomialClosure.generated ds) v.value hn) ∧
      Module.finrank ℚ
        (PlanarPolynomialClosure.generated ds ⧸
          Tangent.tangentIdeal (PlanarPolynomialClosure.generated ds) v.value hn) = qs.length ∧
      (liftedResidualSet ds (residuals ds qs c b)).Finite ∧
      Tangent.adjointSpan (k := ℚ) (Set.range (inputFamily ds))
        (liftedResidualSet ds (residuals ds qs c b)) =
          (Tangent.tangentIdeal (PlanarPolynomialClosure.generated ds) v.value hn).toSubmodule ∧
      IsCompl (Submodule.span ℚ (Set.range (liftFamily ds qs hqs)))
        (Tangent.tangentIdeal (PlanarPolynomialClosure.generated ds) v.value hn).toSubmodule := by
  rw [liftedResidualSet_eq_quotientResiduals ds qs hqs c b]
  simpa only [Fintype.card_fin] using
    Tangent.tangent_residual_reduction (PlanarPolynomialClosure.generated ds)
      v.value hn hv (inputFamily ds) (liftFamily ds qs hqs)
      (fun i j => (c i)[j.val]) (fun i j a => (b i j)[a.val])
      (inputFamily_generates ds) (checked_semantic_relations ds qs v hqs c b hc) hli

/-- The Stage27 checked-direction ideal has exactly the same complete residual description. -/
theorem residuals_generate_preparedIdeal (ds qs : List FieldData) (v : FieldData)
    (hqs : ∀ q ∈ qs, q.value ∈ PlanarPolynomialClosure.generated ds)
    (hv : PrimitiveField v.value) (hn : candidateCheck ds v = true)
    (c : InputRows ds qs) (b : BracketRows qs) (hc : relationsCheck v ds qs c b = true)
    (hli : LinearIndependent ℚ
      (fun j : Fin qs.length => polynomialDeterminant v.value (qs.get j).value)) :
    Tangent.adjointSpan (k := ℚ) (Set.range (inputFamily ds))
      (liftedResidualSet ds (residuals ds qs c b)) =
        (PlanarDirectionTests.preparedIdeal ds v hv hn).toSubmodule :=
  residuals_generate_ideal ds qs v hqs hv (candidateCheck_normalizedBy ds v hv hn) c b hc hli

/-- Every actual tangent element is a finite rational combination of adjoint
words from the original inputs applied to the returned residual list. -/
theorem mem_ideal_iff_adjoint_words (ds qs : List FieldData) (v : FieldData)
    (hqs : ∀ q ∈ qs, q.value ∈ PlanarPolynomialClosure.generated ds)
    (hv : PrimitiveField v.value)
    (hn : Tangent.NormalizedBy (PlanarPolynomialClosure.generated ds) v.value)
    (c : InputRows ds qs) (b : BracketRows qs) (hc : relationsCheck v ds qs c b = true)
    (hli : LinearIndependent ℚ
      (fun j : Fin qs.length => polynomialDeterminant v.value (qs.get j).value))
    (D : PlanarPolynomialClosure.generated ds) :
    D ∈ Tangent.tangentIdeal (PlanarPolynomialClosure.generated ds) v.value hn ↔
      ∃ (n : ℕ) (a : Fin n → ℚ)
        (xs : Fin n → List (PlanarPolynomialClosure.generated ds))
        (r : Fin n → PlanarPolynomialClosure.generated ds),
        (∀ i, ∀ x ∈ xs i, x ∈ Set.range (inputFamily ds)) ∧
        (∀ i, r i ∈ liftedResidualSet ds (residuals ds qs c b)) ∧
          ∑ i, a i • Tangent.adWord (xs i) (r i) = D := by
  change D ∈ (Tangent.tangentIdeal (PlanarPolynomialClosure.generated ds) v.value hn).toSubmodule ↔ _
  rw [← residuals_generate_ideal ds qs v hqs hv hn c b hc hli]
  exact Tangent.mem_adjointSpan_iff _ _ D

end
end Closure.PlanarTangentResidual
