module

public import Closure.PlaneC1NegativeGeometry
public import Closure.PlanarPolynomialClosure
public import Closure.GenericFiniteBaseChange

@[expose] public section

/-!
# Stage37H: exact finite Lie stages and their geometric certificates

The checked input is the coefficient serialization of the existing executable
`PlanarPolynomialClosure.stage`. Equality is checked in the Lean kernel. The
existing stage correctness theorem supplies both provenance and coverage;
membership of a few selected Lie words alone is not a stage certificate.

Negative C1 conclusions concern the full complexification of the stated finite
stage. A finite-dimensional answer requires the existing closed-result checker.
No theorem asserts that a bounded negative search decides the whole Lie algebra.
-/

deriving instance DecidableEq for Closure.PlanarPolynomialClosure.CoefficientField
deriving instance DecidableEq for Closure.PlanarPolynomialClosure.CoefficientResult

namespace Closure.Plane.C1.FiniteStage

open Closure.PlanarPolynomial (FieldData)
open Closure.PlanarPolynomialClosure (CoefficientField CoefficientResult)
open Closure.GreedyBasis (family listSpan)
open Closure.Plane.C1.NegativeCover (Term Params)

noncomputable section

/-- The previously verified ordinary adjoint-closure stage over the rationals. -/
def rationalStage (input : List FieldData) (n : ℕ) : Submodule ℚ (Generic.PolyDer ℚ) :=
  Closure.stages (k := ℚ) (ExecutableLieClosure.inputSet FieldData.value input) n

/-- All complex linear combinations of all rational fields in that exact stage. -/
def complexStage (input : List FieldData) (n : ℕ) : Submodule ℂ PlaneDerivation :=
  Generic.baseSubspace (K := ℂ) (rationalStage input n)

/-- The literal complex fields represented by a finite rational list. -/
def complexFamily (bs : List FieldData) : Fin bs.length → PlaneDerivation :=
  fun i => complexField (bs.get i).value

def complexSpan (bs : List FieldData) : Submodule ℂ PlaneDerivation :=
  Submodule.span ℂ (Set.range (complexFamily bs))

/-- Decoding a checked serialization recovers the exact executable stage. -/
theorem stage_eq_decoded_of_encoded_eq (input : List FieldData) (n : ℕ)
    (cs : List CoefficientField)
    (h : (PlanarPolynomialClosure.stage input n).map
      PlanarPolynomialClosure.encodeField = cs) :
    PlanarPolynomialClosure.stage input n = cs.map CoefficientField.decode := by
  have hh := congrArg (List.map CoefficientField.decode) h
  simpa [List.map_map, Function.comp_def] using hh

/-- This equality includes both the origin and the complete coverage of every word. -/
theorem rationalStage_eq_span_of_encoded_eq (input : List FieldData) (n : ℕ)
    (cs : List CoefficientField)
    (h : (PlanarPolynomialClosure.stage input n).map
      PlanarPolynomialClosure.encodeField = cs) :
    rationalStage input n =
      listSpan (k := ℚ) FieldData.value (cs.map CoefficientField.decode) := by
  rw [rationalStage, ← PlanarPolynomialClosure.stage_span input n,
    stage_eq_decoded_of_encoded_eq input n cs h]

theorem encoded_stage_provenance (input : List FieldData) (n : ℕ)
    (cs : List CoefficientField)
    (h : (PlanarPolynomialClosure.stage input n).map
      PlanarPolynomialClosure.encodeField = cs) :
    listSpan (k := ℚ) FieldData.value (cs.map CoefficientField.decode) ≤
      rationalStage input n :=
  (rationalStage_eq_span_of_encoded_eq input n cs h).ge

theorem encoded_stage_coverage (input : List FieldData) (n : ℕ)
    (cs : List CoefficientField)
    (h : (PlanarPolynomialClosure.stage input n).map
      PlanarPolynomialClosure.encodeField = cs) :
    rationalStage input n ≤
      listSpan (k := ℚ) FieldData.value (cs.map CoefficientField.decode) :=
  (rationalStage_eq_span_of_encoded_eq input n cs h).le

/-- Scalar extension of a list span is exactly the span of its extended entries. -/
theorem complexSpan_eq_baseSubspace (bs : List FieldData) :
    complexSpan bs = Generic.baseSubspace (K := ℂ)
      (listSpan (k := ℚ) FieldData.value bs) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change Generic.changeCoefficients (K := ℂ) (bs.get i).value ∈ _
    exact Generic.changeCoefficients_mem_baseSubspace _
      (Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨D, hD, rfl⟩
    change D ∈ Submodule.span ℚ (Set.range (family FieldData.value bs)) at hD
    apply Submodule.span_induction
      (p := fun (D : Generic.PolyDer ℚ) _ =>
        Generic.changeCoefficients (K := ℂ) D ∈ complexSpan bs)
      ?_ ?_ ?_ ?_ hD
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
    · rw [Generic.changeCoefficients_zero]
      exact (complexSpan bs).zero_mem
    · intro D E hD hE ihD ihE
      rw [Generic.changeCoefficients_add]
      exact (complexSpan bs).add_mem ihD ihE
    · intro a D hD ihD
      rw [Generic.changeCoefficients_smul]
      exact (complexSpan bs).smul_mem (algebraMap ℚ ℂ a) ihD

/-- Extending the rational generated algebra gives the actual complex Lie span. -/
theorem baseAlgebra_generated_eq_complexLieSpan (input : List FieldData) :
    Generic.baseAlgebra (K := ℂ) (PlanarPolynomialClosure.generated input) =
      LieSubalgebra.lieSpan ℂ PlaneDerivation (Set.range (complexFamily input)) := by
  let AC := LieSubalgebra.lieSpan ℂ PlaneDerivation (Set.range (complexFamily input))
  apply le_antisymm
  · change Submodule.span ℂ
      (Generic.changeCoefficients (K := ℂ) ''
        (PlanarPolynomialClosure.generated input : Set (Generic.PolyDer ℚ))) ≤ AC.toSubmodule
    apply Submodule.span_le.mpr
    rintro _ ⟨D, hD, rfl⟩
    induction hD using LieSubalgebra.lieSpan_induction ℚ with
    | mem D hD =>
        change D ∈ input.map FieldData.value at hD
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hD
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hd
        exact LieSubalgebra.subset_lieSpan ⟨i, rfl⟩
    | zero =>
        rw [Generic.changeCoefficients_zero]
        exact AC.zero_mem
    | add D E hD hE ihD ihE =>
        rw [Generic.changeCoefficients_add]
        exact AC.add_mem ihD ihE
    | smul a D hD ihD =>
        rw [Generic.changeCoefficients_smul]
        exact AC.smul_mem (algebraMap ℚ ℂ a) ihD
    | lie D E hD hE ihD ihE =>
        rw [Generic.changeCoefficients_lie]
        exact AC.lie_mem ihD ihE
  · apply LieSubalgebra.lieSpan_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Generic.changeCoefficients_mem_baseAlgebra
    apply LieSubalgebra.subset_lieSpan
    exact List.mem_map.mpr ⟨input.get i, List.get_mem input i, rfl⟩

theorem complexStage_eq_span_of_encoded_eq (input : List FieldData) (n : ℕ)
    (cs : List CoefficientField)
    (h : (PlanarPolynomialClosure.stage input n).map
      PlanarPolynomialClosure.encodeField = cs) :
    complexStage input n = complexSpan (cs.map CoefficientField.decode) := by
  rw [complexStage, rationalStage_eq_span_of_encoded_eq input n cs h,
    ← complexSpan_eq_baseSubspace]

/-- The serialized independent stage has the exact stated rational dimension. -/
theorem rationalStage_finrank_of_encoded_eq (input : List FieldData) (n : ℕ)
    (cs : List CoefficientField)
    (h : (PlanarPolynomialClosure.stage input n).map
      PlanarPolynomialClosure.encodeField = cs) :
    Module.finrank ℚ (rationalStage input n) = cs.length := by
  have hs := stage_eq_decoded_of_encoded_eq input n cs h
  have hi : LinearIndependent ℚ
      (family FieldData.value (cs.map CoefficientField.decode)) := by
    rw [← hs]
    exact PlanarPolynomialClosure.stage_linearIndependent input n
  rw [rationalStage_eq_span_of_encoded_eq input n cs h,
    ExecutableLieClosure.listSpan_finrank FieldData.value _ hi, List.length_map]

/-- Extending the stage to the complexes preserves its exact dimension. -/
theorem complexStage_finrank_of_encoded_eq (input : List FieldData) (n : ℕ)
    (cs : List CoefficientField)
    (h : (PlanarPolynomialClosure.stage input n).map
      PlanarPolynomialClosure.encodeField = cs) :
    Module.finrank ℂ (complexStage input n) = cs.length := by
  haveI : FiniteDimensional ℚ (rationalStage input n) := by
    rw [rationalStage_eq_span_of_encoded_eq input n cs h]
    exact ExecutableLieClosure.listSpan_finiteDimensional FieldData.value _
  rw [complexStage, Generic.baseSubspace_finrank,
    rationalStage_finrank_of_encoded_eq input n cs h]

/-- Bind every field of the exact list to its independently decoded table slot. -/
theorem complexSpan_le_tableSpan (bs : List FieldData) (table : List Term)
    (hslots : ∀ i : Fin bs.length,
      complexFamily bs i = NegativeCover.Geometry.slotField table i.val) :
    complexSpan bs ≤ NegativeCover.Geometry.tableSpan table := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  rw [hslots i]
  exact Submodule.subset_span ⟨i.val, rfl⟩

/-- A checked negative cover now excludes C1 on the entire stated Lie stage. -/
theorem no_localWitness_of_encoded_stage_eq (input : List FieldData) (n : ℕ)
    (cs : List CoefficientField) (table : List Term)
    (h : (PlanarPolynomialClosure.stage input n).map
      PlanarPolynomialClosure.encodeField = cs)
    (hslots : ∀ i : Fin (cs.map CoefficientField.decode).length,
      complexFamily (cs.map CoefficientField.decode) i =
        NegativeCover.Geometry.slotField table i.val)
    (hnegative : ∀ (z : Params) (inf : Bool) (d k e l : ℕ), 2 ≤ d → 2 ≤ e →
      ¬ NegativeCover.WitnessAt table z inf d k e l)
    (p : Fin 2 → ℂ) (D E : PlaneDerivation)
    (hD : D ∈ complexStage input n) (hE : E ∈ complexStage input n) :
    ¬ LocalWitness p D E := by
  have hle : complexStage input n ≤ NegativeCover.Geometry.tableSpan table := by
    rw [complexStage_eq_span_of_encoded_eq input n cs h]
    exact complexSpan_le_tableSpan _ _ hslots
  exact NegativeCover.Geometry.no_localWitness_span table hnegative p D E
    (hle hD) (hle hE)

theorem complexStage_le_baseAlgebra (input : List FieldData) (n : ℕ) :
    complexStage input n ≤
      (Generic.baseAlgebra (K := ℂ)
        (PlanarPolynomialClosure.generated input)).toSubmodule := by
  apply Generic.baseSubspace_le_baseAlgebra
  exact Closure.stages_le_lieSpan _ _

/-- Every decoded stage generator belongs to the algebra of the original input. -/
theorem generated_decoded_le_generated_of_encoded_eq (input : List FieldData) (n : ℕ)
    (cs : List CoefficientField)
    (h : (PlanarPolynomialClosure.stage input n).map
      PlanarPolynomialClosure.encodeField = cs) :
    PlanarPolynomialClosure.generated (cs.map CoefficientField.decode) ≤
      PlanarPolynomialClosure.generated input := by
  apply LieSubalgebra.lieSpan_le.mpr
  intro D hD
  have hspan : D ∈ listSpan (k := ℚ) FieldData.value
      (cs.map CoefficientField.decode) := by
    rw [GreedyBasis.listSpan_eq_span_map]
    exact Submodule.subset_span hD
  exact Closure.stages_le_lieSpan _ n (encoded_stage_provenance input n cs h hspan)

/-- A complete finite stage generates exactly the original Lie algebra. -/
theorem generated_decoded_eq_generated_of_encoded_eq (input : List FieldData) (n : ℕ)
    (cs : List CoefficientField)
    (h : (PlanarPolynomialClosure.stage input n).map
      PlanarPolynomialClosure.encodeField = cs) :
    PlanarPolynomialClosure.generated (cs.map CoefficientField.decode) =
      PlanarPolynomialClosure.generated input := by
  apply le_antisymm (generated_decoded_le_generated_of_encoded_eq input n cs h)
  apply LieSubalgebra.lieSpan_le.mpr
  intro D hD
  have hstage : D ∈ rationalStage input n := Closure.generators_mem_stages _ n hD
  have hspan := encoded_stage_coverage input n cs h hstage
  have hle : listSpan (k := ℚ) FieldData.value (cs.map CoefficientField.decode) ≤
      (PlanarPolynomialClosure.generated (cs.map CoefficientField.decode)).toSubmodule := by
    rw [GreedyBasis.listSpan_eq_span_map]
    exact LieSubalgebra.submodule_span_le_lieSpan
  exact hle hspan

/-- Reuse a positive certificate about the expanded table for its original input. -/
theorem infinite_original_of_encoded_stage_infinite (input : List FieldData) (n : ℕ)
    (cs : List CoefficientField)
    (h : (PlanarPolynomialClosure.stage input n).map
      PlanarPolynomialClosure.encodeField = cs)
    (hinfinite : ¬ FiniteDimensional ℚ
      (PlanarPolynomialClosure.generated (cs.map CoefficientField.decode))) :
    ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated input) := by
  rwa [generated_decoded_eq_generated_of_encoded_eq input n cs h] at hinfinite

/-- A geometric witness at a finite stage proves infinity for the original input. -/
theorem infinite_of_stage_localWitness (input : List FieldData) (n : ℕ)
    (p : Fin 2 → ℂ) (D E : PlaneDerivation)
    (hD : D ∈ complexStage input n) (hE : E ∈ complexStage input n)
    (hw : LocalWitness p D E) :
    ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated input) :=
  Closure.PlanarC1.AlgebraicPoint.fields_infinite_of_localWitness input p D E
    (complexStage_le_baseAlgebra input n hD)
    (complexStage_le_baseAlgebra input n hE) hw

/-- The old closed-result checker supplies full closure and exact dimension. -/
theorem finite_exact_of_checkCoefficients (input : List CoefficientField) (fuel : ℕ)
    (bs : List CoefficientField) (dimension : ℕ)
    (h : PlanarPolynomialClosure.checkCoefficients input fuel =
      CoefficientResult.finiteBasis bs dimension) :
    FiniteDimensional ℚ
      (PlanarPolynomialClosure.generated (input.map CoefficientField.decode)) ∧
    Module.finrank ℚ
      (PlanarPolynomialClosure.generated (input.map CoefficientField.decode)) = dimension ∧
    listSpan (k := ℚ) FieldData.value (bs.map CoefficientField.decode) =
      (PlanarPolynomialClosure.generated (input.map CoefficientField.decode)).toSubmodule ∧
    dimension = bs.length := by
  obtain ⟨_, hspan, hfinite, hrank, hlength⟩ :=
    PlanarPolynomialClosure.checkCoefficients_finite_sound input fuel bs dimension h
  exact ⟨hfinite, hrank, hspan, hlength⟩

/-- The certified finite closure has the same exact dimension over the complexes. -/
theorem finite_complex_exact_of_checkCoefficients (input : List CoefficientField) (fuel : ℕ)
    (bs : List CoefficientField) (dimension : ℕ)
    (h : PlanarPolynomialClosure.checkCoefficients input fuel =
      CoefficientResult.finiteBasis bs dimension) :
    FiniteDimensional ℂ
      (Generic.baseAlgebra (K := ℂ)
        (PlanarPolynomialClosure.generated (input.map CoefficientField.decode))) ∧
    Module.finrank ℂ
      (Generic.baseAlgebra (K := ℂ)
        (PlanarPolynomialClosure.generated (input.map CoefficientField.decode))) = dimension := by
  obtain ⟨hfinite, hrank, _, _⟩ :=
    finite_exact_of_checkCoefficients input fuel bs dimension h
  letI := hfinite
  constructor
  · exact Generic.baseSubspace_finiteDimensional (K := ℂ)
      (PlanarPolynomialClosure.generated (input.map CoefficientField.decode)).toSubmodule
  · exact (Generic.baseSubspace_finrank (K := ℂ)
      (PlanarPolynomialClosure.generated (input.map CoefficientField.decode)).toSubmodule).trans hrank

end
end Closure.Plane.C1.FiniteStage
