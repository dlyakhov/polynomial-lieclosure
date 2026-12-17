module

public import Closure.PlanarPolynomialClosure
public import Closure.PlanarTriangularRecognition
public import Closure.TangentIdeal

@[expose] public section

/-!
# Exact tests for a candidate invariant polynomial direction

All computations use arbitrary raw bivariate rational coefficients. Zero and
determinant tests are unconditional. For a primitive candidate, the checked
determinant identities are exactly polynomial tangency and normalization.
Normalization of the original finite list extends to its entire generated
Lie algebra. The direction itself is not required to belong to that algebra.
-/

namespace Closure.PlanarDirectionTests

open Closure.Generic
open Closure.PlanarPolynomial (FieldData BivariateData)

/-- Exact zero test, including empty data and redundant zero coefficient rows. -/
def polynomialZero (p : BivariateData) : Bool := PlanarPolynomial.zeroAbove 0 p

/-- Both components of the actual polynomial field vanish. -/
def fieldZero (d : FieldData) : Bool := polynomialZero d.p && polynomialZero d.q

/-- The polynomial determinant of two raw planar coefficient pairs. -/
def determinant (d e : FieldData) : BivariateData :=
  PlanarPolynomial.sub (PlanarPolynomial.mul d.p e.q) (PlanarPolynomial.mul d.q e.p)

/-- Test whether a field is parallel to the proposed direction. -/
def tangentTest (v d : FieldData) : Bool := polynomialZero (determinant v d)

/-- Test whether the commutator with the candidate remains in its direction. -/
def normalizesTest (d v : FieldData) : Bool := tangentTest v (d.bracket v)

/-- Check normalization on every original generator, in the original coordinates. -/
def allNormalizes (ds : List FieldData) (v : FieldData) : Bool :=
  ds.all (fun d => normalizesTest d v)

/-- A nonzero candidate passes every normalization determinant test.
Primitiveness is established by the separate primitive construction. -/
def candidateCheck (ds : List FieldData) (v : FieldData) : Bool :=
  !fieldZero v && allNormalizes ds v

/-- The first original generator violating the normalization identity. -/
def firstFailure (ds : List FieldData) (v : FieldData) : Option FieldData :=
  ds.find? (fun d => !normalizesTest d v)

noncomputable section

theorem polynomialZero_eq_true_iff_decode (p : BivariateData) :
    polynomialZero p = true ↔ PlanarPolynomial.decode p = 0 := by
  rw [polynomialZero, PlanarPolynomial.zeroAbove_eq_true_iff]
  constructor
  · intro h
    apply Polynomial.ext
    intro j
    simpa only [PlanarPolynomial.decode_coeff, Polynomial.coeff_zero] using h j (Nat.zero_le _)
  · intro h j _
    rw [← PlanarPolynomial.decode_coeff, h, Polynomial.coeff_zero]

/-- Every stored bivariate coefficient participates in the exact zero test. -/
theorem polynomialZero_eq_true_iff (p : BivariateData) :
    polynomialZero p = true ↔ PlanarPolynomial.polynomialValue p = 0 := by
  rw [polynomialZero_eq_true_iff_decode]
  exact ((Polynomial.Bivariate.equivMvPolynomial ℚ).map_eq_zero_iff).symm

theorem polynomialZero_eq_false_iff (p : BivariateData) :
    polynomialZero p = false ↔ PlanarPolynomial.polynomialValue p ≠ 0 :=
  Bool.eq_false_iff.trans (not_congr (polynomialZero_eq_true_iff p))

theorem fieldZero_eq_true_iff (d : FieldData) : fieldZero d = true ↔ d.value = 0 := by
  rw [fieldZero, Bool.and_eq_true, polynomialZero_eq_true_iff, polynomialZero_eq_true_iff]
  constructor
  · rintro ⟨hp, hq⟩
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i <;> simp [hp, hq]
  · intro h
    constructor
    · have hx := congrArg (fun D : PolyDer ℚ => D (MvPolynomial.X 0)) h
      simpa using hx
    · have hy := congrArg (fun D : PolyDer ℚ => D (MvPolynomial.X 1)) h
      simpa using hy

theorem fieldZero_eq_false_iff (d : FieldData) : fieldZero d = false ↔ d.value ≠ 0 :=
  Bool.eq_false_iff.trans (not_congr (fieldZero_eq_true_iff d))

/-- The executable determinant equals the determinant of the actual derivations. -/
@[simp] theorem determinant_value (d e : FieldData) :
    PlanarPolynomial.polynomialValue (determinant d e) = polynomialDeterminant d.value e.value := by
  simp [determinant, polynomialDeterminant]

theorem tangentTest_eq_true_iff_determinant (v d : FieldData) :
    tangentTest v d = true ↔ polynomialDeterminant v.value d.value = 0 := by
  rw [tangentTest, polynomialZero_eq_true_iff, determinant_value]

theorem normalizesTest_eq_true_iff_determinant (d v : FieldData) :
    normalizesTest d v = true ↔ polynomialDeterminant v.value ⁅d.value, v.value⁆ = 0 := by
  rw [normalizesTest, tangentTest_eq_true_iff_determinant, FieldData.bracket_value]

/-- Polynomial tangency always implies a successful determinant test. -/
theorem tangentTest_of_isTangent (v d : FieldData) (h : Tangent.IsTangent v.value d.value) :
    tangentTest v d = true := by
  rw [tangentTest_eq_true_iff_determinant]
  obtain ⟨f, hf⟩ := h
  rw [hf]
  simp only [polynomialDeterminant, Derivation.smul_apply, smul_eq_mul]
  ring

/-- With a primitive candidate, parallel polynomial fields have polynomial multipliers. -/
theorem tangentTest_eq_true_iff (v d : FieldData) (hv : PrimitiveField v.value) :
    tangentTest v d = true ↔ Tangent.IsTangent v.value d.value :=
  (tangentTest_eq_true_iff_determinant v d).trans
    (Tangent.tangent_iff_determinant_eq_zero hv).symm

theorem normalizesTest_eq_true_iff (d v : FieldData) (hv : PrimitiveField v.value) :
    normalizesTest d v = true ↔ Tangent.Normalizes d.value v.value := by
  rw [normalizesTest, tangentTest_eq_true_iff v (d.bracket v) hv,
    FieldData.bracket_value]
  rfl

theorem normalizesTest_of_normalizes (d v : FieldData)
    (h : Tangent.Normalizes d.value v.value) : normalizesTest d v = true := by
  apply tangentTest_of_isTangent
  simpa only [FieldData.bracket_value, Tangent.Normalizes] using h

/-- A failed determinant test is an actual normalization obstruction even before primitivity. -/
theorem normalizesTest_false_obstruction (d v : FieldData)
    (h : normalizesTest d v = false) : ¬ Tangent.Normalizes d.value v.value := by
  intro hn
  have ht := normalizesTest_of_normalizes d v hn
  simp [h] at ht

theorem allNormalizes_eq_true_iff (ds : List FieldData) (v : FieldData)
    (hv : PrimitiveField v.value) :
    allNormalizes ds v = true ↔ ∀ d ∈ ds, Tangent.Normalizes d.value v.value := by
  simp only [allNormalizes, List.all_eq_true, normalizesTest_eq_true_iff _ v hv]

/-- Testing the original finite input is equivalent to normalization by its full Lie closure. -/
theorem allNormalizes_iff_normalizedBy (ds : List FieldData) (v : FieldData)
    (hv : PrimitiveField v.value) :
    allNormalizes ds v = true ↔
      Tangent.NormalizedBy (PlanarPolynomialClosure.generated ds) v.value := by
  rw [allNormalizes_eq_true_iff ds v hv]
  constructor
  · intro h
    apply Tangent.normalizedBy_generated
    intro D hD
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hD
    exact h d hd
  · intro h d hd
    exact h d.value (LieSubalgebra.subset_lieSpan (List.mem_map.mpr ⟨d, hd, rfl⟩))

/-- A checked primitive candidate is nonzero and normalized by the actual generated algebra. -/
theorem candidateCheck_eq_true_iff (ds : List FieldData) (v : FieldData)
    (hv : PrimitiveField v.value) :
    candidateCheck ds v = true ↔ v.value ≠ 0 ∧
      Tangent.NormalizedBy (PlanarPolynomialClosure.generated ds) v.value := by
  simp only [candidateCheck, Bool.and_eq_true, Bool.not_eq_true_eq_eq_false,
    fieldZero_eq_false_iff, allNormalizes_iff_normalizedBy ds v hv]

theorem candidateCheck_nonzero (ds : List FieldData) (v : FieldData)
    (h : candidateCheck ds v = true) : v.value ≠ 0 := by
  have hz := (Bool.and_eq_true_iff.mp h).1
  exact (fieldZero_eq_false_iff v).mp (by simpa using hz)

theorem candidateCheck_normalizedBy (ds : List FieldData) (v : FieldData)
    (hv : PrimitiveField v.value) (h : candidateCheck ds v = true) :
    Tangent.NormalizedBy (PlanarPolynomialClosure.generated ds) v.value :=
  ((candidateCheck_eq_true_iff ds v hv).mp h).2

/-- Every returned failed generator is an original input and really violates normalization. -/
theorem firstFailure_sound (ds : List FieldData) (v d : FieldData)
    (h : firstFailure ds v = some d) :
    d ∈ ds ∧ ¬ Tangent.Normalizes d.value v.value := by
  have hm := List.mem_of_find?_eq_some h
  have ht := List.find?_some h
  exact ⟨hm, normalizesTest_false_obstruction d v (by simpa using ht)⟩

theorem firstFailure_eq_none_iff (ds : List FieldData) (v : FieldData) :
    firstFailure ds v = none ↔ allNormalizes ds v = true := by
  simp [firstFailure, allNormalizes, List.find?_eq_none]

end
end Closure.PlanarDirectionTests
