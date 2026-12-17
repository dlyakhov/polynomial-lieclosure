module

public import Closure.PlanarMultiplierCertificates
public import Closure.TangentDeterminantQuotient

@[expose] public section

/-!
# Exact residual fields from finite transverse coordinates

Coordinate rows are length-indexed rational vectors. Both types of residual
are computed as actual bivariate polynomial fields: original-input residuals
and pairwise-bracket residuals of the quotient lifts. The finite list may
contain zero fields or repetitions; its role is ideal generation, not a claim
that these fields form a linearly independent basis.
-/

namespace Closure.PlanarTangentResidual

open Closure.Generic
open Closure.PlanarPolynomial (FieldData BivariateData)
open Closure.PlanarDirectionTests
open scoped BigOperators

/-- One exact rational coordinate row for every original generator. -/
abbrev InputRows (ds qs : List FieldData) := Fin ds.length → Vector ℚ qs.length

/-- One exact rational coordinate row for every ordered pair of quotient lifts. -/
abbrev BracketRows (qs : List FieldData) :=
  Fin qs.length → Fin qs.length → Vector ℚ qs.length

/-- Sum raw fields without using noncomputable algebra instances on the data. -/
def sumFields : List FieldData → FieldData
  | [] => ⟨[], []⟩
  | d :: ds => d.add (sumFields ds)

/-- A finite rational linear combination with exactly one coefficient per lift. -/
def linearCombination (qs : List FieldData) (c : Vector ℚ qs.length) : FieldData :=
  sumFields (List.ofFn (fun j : Fin qs.length => (qs.get j).scale c[j.val]))

def generatorResidual (ds qs : List FieldData) (c : InputRows ds qs)
    (i : Fin ds.length) : FieldData :=
  (ds.get i).sub (linearCombination qs (c i))

def bracketResidual (qs : List FieldData) (b : BracketRows qs)
    (i j : Fin qs.length) : FieldData :=
  ((qs.get i).bracket (qs.get j)).sub (linearCombination qs (b i j))

/-- The finite residual list contains both generator and quotient-bracket relations. -/
def residuals (ds qs : List FieldData) (c : InputRows ds qs) (b : BracketRows qs) :
    List FieldData :=
  List.ofFn (generatorResidual ds qs c) ++
    (List.ofFn (fun i : Fin qs.length => List.ofFn (bracketResidual qs b i))).flatten

/-- Every proposed coordinate relation is checked by its exact tangent determinant. -/
def relationsCheck (v : FieldData) (ds qs : List FieldData)
    (c : InputRows ds qs) (b : BracketRows qs) : Bool :=
  (residuals ds qs c b).all (tangentTest v)

noncomputable section

@[simp] theorem zeroField_value : (⟨[], []⟩ : FieldData).value = 0 := by
  apply (fieldZero_eq_true_iff _).mp
  rfl

@[simp] theorem sumFields_ofFn_value {n : ℕ} (f : Fin n → FieldData) :
    (sumFields (List.ofFn f)).value = ∑ i, (f i).value := by
  induction n with
  | zero => simp [sumFields]
  | succ n ih =>
      rw [List.ofFn_succ, sumFields, FieldData.add_value, ih, Fin.sum_univ_succ]

@[simp] theorem linearCombination_value (qs : List FieldData) (c : Vector ℚ qs.length) :
    (linearCombination qs c).value = ∑ j : Fin qs.length, c[j.val] • (qs.get j).value := by
  simp [linearCombination]

@[simp] theorem generatorResidual_value (ds qs : List FieldData) (c : InputRows ds qs)
    (i : Fin ds.length) :
    (generatorResidual ds qs c i).value =
      (ds.get i).value - ∑ j : Fin qs.length, (c i)[j.val] • (qs.get j).value := by
  simp [generatorResidual]

@[simp] theorem bracketResidual_value (qs : List FieldData) (b : BracketRows qs)
    (i j : Fin qs.length) :
    (bracketResidual qs b i j).value =
      ⁅(qs.get i).value, (qs.get j).value⁆ -
        ∑ a : Fin qs.length, (b i j)[a.val] • (qs.get a).value := by
  simp [bracketResidual]

theorem mem_residuals (ds qs : List FieldData) (c : InputRows ds qs)
    (b : BracketRows qs) (r : FieldData) :
    r ∈ residuals ds qs c b ↔
      (∃ i, generatorResidual ds qs c i = r) ∨
      ∃ i j, bracketResidual qs b i j = r := by
  simp [residuals, List.mem_flatten]

theorem generatorResidual_mem_residuals (ds qs : List FieldData)
    (c : InputRows ds qs) (b : BracketRows qs) (i : Fin ds.length) :
    generatorResidual ds qs c i ∈ residuals ds qs c b :=
  (mem_residuals ds qs c b _).mpr (Or.inl ⟨i, rfl⟩)

theorem bracketResidual_mem_residuals (ds qs : List FieldData)
    (c : InputRows ds qs) (b : BracketRows qs) (i j : Fin qs.length) :
    bracketResidual qs b i j ∈ residuals ds qs c b :=
  (mem_residuals ds qs c b _).mpr (Or.inr ⟨i, j, rfl⟩)

theorem residuals_length (ds qs : List FieldData) (c : InputRows ds qs)
    (b : BracketRows qs) : (residuals ds qs c b).length = ds.length + qs.length * qs.length := by
  simp [residuals, List.length_flatten, List.map_ofFn, List.sum_ofFn]

theorem relationsCheck_eq_true_iff_residuals (v : FieldData) (ds qs : List FieldData)
    (c : InputRows ds qs) (b : BracketRows qs) :
    relationsCheck v ds qs c b = true ↔
      (∀ i, tangentTest v (generatorResidual ds qs c i) = true) ∧
      ∀ i j, tangentTest v (bracketResidual qs b i j) = true := by
  rw [relationsCheck, List.all_eq_true]
  constructor
  · intro h
    exact ⟨fun i => h _ (generatorResidual_mem_residuals ds qs c b i),
      fun i j => h _ (bracketResidual_mem_residuals ds qs c b i j)⟩
  · rintro ⟨hi, hb⟩ r hr
    rcases (mem_residuals ds qs c b r).mp hr with ⟨i, rfl⟩ | ⟨i, j, rfl⟩
    · exact hi i
    · exact hb i j

/-- The semantic determinant equations checked by the finite raw computation. -/
def DeterminantRelations (v : FieldData) (ds qs : List FieldData)
    (c : InputRows ds qs) (b : BracketRows qs) : Prop :=
  (∀ i : Fin ds.length,
    polynomialDeterminant v.value (ds.get i).value =
      ∑ j : Fin qs.length, (c i)[j.val] • polynomialDeterminant v.value (qs.get j).value) ∧
  ∀ i j : Fin qs.length,
    polynomialDeterminant v.value ⁅(qs.get i).value, (qs.get j).value⁆ =
      ∑ a : Fin qs.length, (b i j)[a.val] • polynomialDeterminant v.value (qs.get a).value

theorem generatorResidual_test_iff (v : FieldData) (ds qs : List FieldData)
    (c : InputRows ds qs) (i : Fin ds.length) :
    tangentTest v (generatorResidual ds qs c i) = true ↔
      polynomialDeterminant v.value (ds.get i).value =
        ∑ j : Fin qs.length, (c i)[j.val] • polynomialDeterminant v.value (qs.get j).value := by
  rw [tangentTest_eq_true_iff_determinant, ← Tangent.determinantMap_apply,
    generatorResidual_value, map_sub, map_sum]
  simp only [map_smul, Tangent.determinantMap_apply, sub_eq_zero]

theorem bracketResidual_test_iff (v : FieldData) (qs : List FieldData)
    (b : BracketRows qs) (i j : Fin qs.length) :
    tangentTest v (bracketResidual qs b i j) = true ↔
      polynomialDeterminant v.value ⁅(qs.get i).value, (qs.get j).value⁆ =
        ∑ a : Fin qs.length, (b i j)[a.val] • polynomialDeterminant v.value (qs.get a).value := by
  rw [tangentTest_eq_true_iff_determinant, ← Tangent.determinantMap_apply,
    bracketResidual_value, map_sub, map_sum]
  simp only [map_smul, Tangent.determinantMap_apply, sub_eq_zero]

/-- All coordinate relations are validated; no semantic relation is an unchecked premise. -/
theorem relationsCheck_eq_true_iff (v : FieldData) (ds qs : List FieldData)
    (c : InputRows ds qs) (b : BracketRows qs) :
    relationsCheck v ds qs c b = true ↔ DeterminantRelations v ds qs c b := by
  simp only [relationsCheck_eq_true_iff_residuals, generatorResidual_test_iff,
    bracketResidual_test_iff, DeterminantRelations]

/-- Under intrinsic primitivity, every accepted residual is an actual polynomial multiple. -/
theorem relationsCheck_tangent (v : FieldData) (ds qs : List FieldData)
    (c : InputRows ds qs) (b : BracketRows qs) (hv : PrimitiveField v.value)
    (h : relationsCheck v ds qs c b = true) (r : FieldData) (hr : r ∈ residuals ds qs c b) :
    Tangent.IsTangent v.value r.value :=
  (tangentTest_eq_true_iff v r hv).mp ((List.all_eq_true.mp h) r hr)

theorem linearCombination_mem_generated (ds qs : List FieldData)
    (hqs : ∀ q ∈ qs, q.value ∈ PlanarPolynomialClosure.generated ds)
    (c : Vector ℚ qs.length) : (linearCombination qs c).value ∈ PlanarPolynomialClosure.generated ds := by
  rw [linearCombination_value]
  apply Submodule.sum_mem
  intro j _
  exact (PlanarPolynomialClosure.generated ds).smul_mem _ (hqs _ (List.get_mem qs j))

theorem input_mem_generated (ds : List FieldData) (i : Fin ds.length) :
    (ds.get i).value ∈ PlanarPolynomialClosure.generated ds :=
  LieSubalgebra.subset_lieSpan (List.mem_map.mpr ⟨_, List.get_mem ds i, rfl⟩)

theorem generatorResidual_mem_generated (ds qs : List FieldData)
    (hqs : ∀ q ∈ qs, q.value ∈ PlanarPolynomialClosure.generated ds)
    (c : InputRows ds qs) (i : Fin ds.length) :
    (generatorResidual ds qs c i).value ∈ PlanarPolynomialClosure.generated ds := by
  rw [generatorResidual, FieldData.sub_value]
  exact (PlanarPolynomialClosure.generated ds).sub_mem (input_mem_generated ds i)
    (linearCombination_mem_generated ds qs hqs (c i))

theorem bracketResidual_mem_generated (ds qs : List FieldData)
    (hqs : ∀ q ∈ qs, q.value ∈ PlanarPolynomialClosure.generated ds)
    (b : BracketRows qs) (i j : Fin qs.length) :
    (bracketResidual qs b i j).value ∈ PlanarPolynomialClosure.generated ds := by
  rw [bracketResidual, FieldData.sub_value, FieldData.bracket_value]
  exact (PlanarPolynomialClosure.generated ds).sub_mem
    ((PlanarPolynomialClosure.generated ds).lie_mem
      (hqs _ (List.get_mem qs i)) (hqs _ (List.get_mem qs j)))
    (linearCombination_mem_generated ds qs hqs (b i j))

/-- Every returned residual lies in the original generated algebra. -/
theorem residuals_mem_generated (ds qs : List FieldData)
    (hqs : ∀ q ∈ qs, q.value ∈ PlanarPolynomialClosure.generated ds)
    (c : InputRows ds qs) (b : BracketRows qs) (r : FieldData) (hr : r ∈ residuals ds qs c b) :
    r.value ∈ PlanarPolynomialClosure.generated ds := by
  rcases (mem_residuals ds qs c b r).mp hr with ⟨i, rfl⟩ | ⟨i, j, rfl⟩
  · exact generatorResidual_mem_generated ds qs hqs c i
  · exact bracketResidual_mem_generated ds qs hqs b i j

end
end Closure.PlanarTangentResidual
