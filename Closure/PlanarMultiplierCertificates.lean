module

public import Closure.PlanarPrimitiveFactor
public import Closure.PlanarPreparedTangentIdeal

@[expose] public section

/-!
# Exact tangent multipliers and induced scalar operators

Proposed polynomial multipliers are checked by exact coefficient arithmetic.
No polynomial-division answer or normalization assertion is trusted. Every
accepted multiplier is interpreted as the actual polynomial identity; for a
nonzero direction it is unique up to redundant coefficient rows. A simultaneous
certificate contains exactly one multiplier for every original generator.
-/

namespace Closure.PlanarMultiplierCertificates

open Closure.Generic
open Closure.PlanarPolynomial
open Closure.PlanarDirectionTests
open Closure.PlanarPrimitiveFactor (multiply)

/-- Exact verification that `d = f v`. -/
def tangentCoefficientTest (v d : FieldData) (f : BivariateData) : Bool :=
  fieldZero (d.sub (multiply f v))

/-- Exact verification that `[d,v] = a v`. -/
def normalizerCoefficientTest (d v : FieldData) (a : BivariateData) : Bool :=
  tangentCoefficientTest v (d.bracket v) a

/-- The induced scalar operator is `d(f) + a f`. -/
def normalizerOperator (d : FieldData) (a f : BivariateData) : BivariateData :=
  add (d.act f) (mul a f)

/-- A simultaneous certificate rejects both missing and surplus multipliers. -/
def inputCoefficientsTest : List FieldData → FieldData → List BivariateData → Bool
  | [], _, [] => true
  | d :: ds, v, a :: alphas =>
      normalizerCoefficientTest d v a && inputCoefficientsTest ds v alphas
  | _, _, _ => false

noncomputable section

theorem tangentCoefficientTest_eq_true_iff (v d : FieldData) (f : BivariateData) :
    tangentCoefficientTest v d f = true ↔ d.value = polynomialValue f • v.value := by
  simp only [tangentCoefficientTest, fieldZero_eq_true_iff, FieldData.sub_value,
    PlanarPrimitiveFactor.multiply_value, sub_eq_zero]

theorem normalizerCoefficientTest_eq_true_iff (d v : FieldData) (a : BivariateData) :
    normalizerCoefficientTest d v a = true ↔
      ⁅d.value,v.value⁆ = polynomialValue a • v.value := by
  simp only [normalizerCoefficientTest, tangentCoefficientTest_eq_true_iff,
    FieldData.bracket_value]

theorem tangentCoefficientTest_isTangent (v d : FieldData) (f : BivariateData)
    (h : tangentCoefficientTest v d f = true) : Tangent.IsTangent v.value d.value :=
  ⟨polynomialValue f, (tangentCoefficientTest_eq_true_iff v d f).mp h⟩

theorem normalizerCoefficientTest_normalizes (d v : FieldData) (a : BivariateData)
    (h : normalizerCoefficientTest d v a = true) : Tangent.Normalizes d.value v.value :=
  ⟨polynomialValue a, (normalizerCoefficientTest_eq_true_iff d v a).mp h⟩

/-- Every semantic polynomial has finite raw rational coefficient data. -/
private theorem polynomialValue_surjective : Function.Surjective polynomialValue :=
  (Polynomial.Bivariate.equivMvPolynomial ℚ).surjective.comp decode_surjective

/-- Exact tangent certificates are complete for actual polynomial tangency. -/
theorem tangentCoefficientTest_exists_iff (v d : FieldData) :
    (∃ f, tangentCoefficientTest v d f = true) ↔ Tangent.IsTangent v.value d.value := by
  constructor
  · rintro ⟨f,hf⟩
    exact tangentCoefficientTest_isTangent v d f hf
  · rintro ⟨f,hf⟩
    obtain ⟨raw,hraw⟩ := polynomialValue_surjective f
    exact ⟨raw,(tangentCoefficientTest_eq_true_iff v d raw).mpr (hraw.symm ▸ hf)⟩

/-- Normalization is exactly the existence of a finite accepted multiplier. -/
theorem normalizerCoefficientTest_exists_iff (d v : FieldData) :
    (∃ a, normalizerCoefficientTest d v a = true) ↔ Tangent.Normalizes d.value v.value := by
  simpa only [normalizerCoefficientTest, FieldData.bracket_value, Tangent.Normalizes] using
    tangentCoefficientTest_exists_iff v (d.bracket v)

/-- Accepted tangent coefficients are unique as polynomials, even with zero padding. -/
theorem tangentCoefficient_unique (v d : FieldData) (f g : BivariateData)
    (hv : v.value ≠ 0) (hf : tangentCoefficientTest v d f = true)
    (hg : tangentCoefficientTest v d g = true) : polynomialValue f = polynomialValue g :=
  Tangent.polynomial_smul_injective hv
    (((tangentCoefficientTest_eq_true_iff v d f).mp hf).symm.trans
      ((tangentCoefficientTest_eq_true_iff v d g).mp hg))

/-- Accepted normalizer coefficients are unique as actual polynomials. -/
theorem normalizerCoefficient_unique (d v : FieldData) (a b : BivariateData)
    (hv : v.value ≠ 0) (ha : normalizerCoefficientTest d v a = true)
    (hb : normalizerCoefficientTest d v b = true) : polynomialValue a = polynomialValue b :=
  tangentCoefficient_unique v (d.bracket v) a b hv ha hb

/-- Uniqueness can itself be checked by the executable polynomial equality test. -/
theorem normalizerCoefficient_equalTest (d v : FieldData) (a b : BivariateData)
    (hv : v.value ≠ 0) (ha : normalizerCoefficientTest d v a = true)
    (hb : normalizerCoefficientTest d v b = true) : polynomialZero (sub a b) = true := by
  rw [polynomialZero_eq_true_iff, polynomialValue_sub, sub_eq_zero]
  exact normalizerCoefficient_unique d v a b hv ha hb

@[simp] theorem normalizerOperator_value (d : FieldData) (a f : BivariateData) :
    polynomialValue (normalizerOperator d a f) =
      d.value (polynomialValue f) + polynomialValue a * polynomialValue f := by
  simp [normalizerOperator]

/-- The computed scalar operator is the actual adjoint action on tangent fields. -/
theorem normalizerOperator_bracket (d v : FieldData) (a f : BivariateData)
    (h : normalizerCoefficientTest d v a = true) :
    ⁅d.value, polynomialValue f • v.value⁆ =
      polynomialValue (normalizerOperator d a f) • v.value := by
  rw [normalizerOperator_value]
  exact Tangent.normalizer_action ((normalizerCoefficientTest_eq_true_iff d v a).mp h) _

/-- Every computed image comes with an exact tangent multiplier certificate. -/
theorem normalizerOperator_test (d v : FieldData) (a f : BivariateData)
    (h : normalizerCoefficientTest d v a = true) :
    tangentCoefficientTest v (d.bracket (multiply f v)) (normalizerOperator d a f) = true := by
  rw [tangentCoefficientTest_eq_true_iff, FieldData.bracket_value,
    PlanarPrimitiveFactor.multiply_value]
  exact normalizerOperator_bracket d v a f h

/-- The complete actual tangent coefficient space is stable under checked input actions. -/
theorem normalizerOperator_stable (ds : List FieldData) (d v : FieldData)
    (a f : BivariateData) (hd : d.value ∈ PlanarPolynomialClosure.generated ds)
    (ha : normalizerCoefficientTest d v a = true)
    (hf : polynomialValue f ∈ coefficientSpace ds v) :
    polynomialValue (normalizerOperator d a f) ∈ coefficientSpace ds v := by
  rw [normalizerOperator_value]
  exact Tangent.tangentCoefficients_stable _ _ hd
    ((normalizerCoefficientTest_eq_true_iff d v a).mp ha) hf

/-- The list check validates every identity, preserving length and input order. -/
theorem inputCoefficientsTest_eq_true_iff (ds : List FieldData) (v : FieldData)
    (alphas : List BivariateData) : inputCoefficientsTest ds v alphas = true ↔
      List.Forall₂ (fun d a => ⁅d.value,v.value⁆ = polynomialValue a • v.value) ds alphas := by
  induction ds generalizing alphas with
  | nil => cases alphas <;> simp [inputCoefficientsTest]
  | cons d ds ih =>
      cases alphas <;>
        simp [inputCoefficientsTest, normalizerCoefficientTest_eq_true_iff, ih]

theorem inputCoefficientsTest_length (ds : List FieldData) (v : FieldData)
    (alphas : List BivariateData) (h : inputCoefficientsTest ds v alphas = true) :
    ds.length = alphas.length :=
  ((inputCoefficientsTest_eq_true_iff ds v alphas).mp h).length_eq

/-- Retrieve the certified multiplier in the same position as an original field. -/
theorem inputCoefficientsTest_get (ds : List FieldData) (v : FieldData)
    (alphas : List BivariateData) (h : inputCoefficientsTest ds v alphas = true)
    (i : Fin ds.length) :
    ⁅(ds.get i).value,v.value⁆ = polynomialValue
      (alphas.get ⟨i.val, by rw [← inputCoefficientsTest_length ds v alphas h]; exact i.isLt⟩) •
        v.value :=
  ((inputCoefficientsTest_eq_true_iff ds v alphas).mp h).get i.isLt _

theorem inputCoefficientsTest_normalizes (ds : List FieldData) (v : FieldData)
    (alphas : List BivariateData) (h : inputCoefficientsTest ds v alphas = true) :
    ∀ d ∈ ds, Tangent.Normalizes d.value v.value := by
  induction ds generalizing alphas with
  | nil => simp
  | cons e ds ih =>
      cases alphas with
      | nil => simp [inputCoefficientsTest] at h
      | cons a alphas =>
          change normalizerCoefficientTest e v a && inputCoefficientsTest ds v alphas = true at h
          have hh := Bool.and_eq_true_iff.mp h
          intro d hd
          rcases List.mem_cons.mp hd with hd | hd
          · subst d
            exact normalizerCoefficientTest_normalizes e v a hh.1
          · exact ih alphas hh.2 d hd

/-- Checked polynomial multipliers establish normalization of the full Lie closure. -/
theorem inputCoefficientsTest_normalizedBy (ds : List FieldData) (v : FieldData)
    (alphas : List BivariateData) (h : inputCoefficientsTest ds v alphas = true) :
    Tangent.NormalizedBy (PlanarPolynomialClosure.generated ds) v.value := by
  apply Tangent.normalizedBy_generated
  intro D hD
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hD
  exact inputCoefficientsTest_normalizes ds v alphas h d hd

theorem inputCoefficientsTest_candidateCheck (ds : List FieldData) (v : FieldData)
    (alphas : List BivariateData) (h : inputCoefficientsTest ds v alphas = true)
    (hv : v.value ≠ 0) : candidateCheck ds v = true := by
  have hz := (fieldZero_eq_false_iff v).mpr hv
  simp only [candidateCheck, hz, Bool.not_false, Bool.true_and]
  apply List.all_eq_true.mpr
  intro d hd
  exact normalizesTest_of_normalizes d v (inputCoefficientsTest_normalizes ds v alphas h d hd)

/-- Public combined contract: no unchecked normalization premise remains. -/
theorem inputCoefficientsTest_sound (ds : List FieldData) (v : FieldData)
    (alphas : List BivariateData) (h : inputCoefficientsTest ds v alphas = true) :
    ds.length = alphas.length ∧
      List.Forall₂ (fun d a => ⁅d.value,v.value⁆ = polynomialValue a • v.value) ds alphas ∧
      Tangent.NormalizedBy (PlanarPolynomialClosure.generated ds) v.value :=
  ⟨inputCoefficientsTest_length ds v alphas h,
    (inputCoefficientsTest_eq_true_iff ds v alphas).mp h,
    inputCoefficientsTest_normalizedBy ds v alphas h⟩

/-- Every list of actual polynomial normalizers admits a finite simultaneous certificate. -/
theorem inputCoefficientsTest_complete_of_generators (ds : List FieldData) (v : FieldData) :
    (∀ d ∈ ds, Tangent.Normalizes d.value v.value) →
      ∃ alphas, inputCoefficientsTest ds v alphas = true := by
  induction ds with
  | nil => exact fun _ => ⟨[],rfl⟩
  | cons d ds ih =>
      intro h
      obtain ⟨a,ha⟩ := (normalizerCoefficientTest_exists_iff d v).mpr (h d (by simp))
      obtain ⟨alphas,halphas⟩ := ih (fun e he => h e (List.mem_cons_of_mem d he))
      exact ⟨a :: alphas,by simp [inputCoefficientsTest,ha,halphas]⟩

/-- Simultaneous finite coefficient certificates exactly characterize full normalization. -/
theorem inputCoefficientsTest_exists_iff (ds : List FieldData) (v : FieldData) :
    (∃ alphas, inputCoefficientsTest ds v alphas = true) ↔
      Tangent.NormalizedBy (PlanarPolynomialClosure.generated ds) v.value := by
  constructor
  · rintro ⟨alphas,h⟩
    exact inputCoefficientsTest_normalizedBy ds v alphas h
  · intro h
    apply inputCoefficientsTest_complete_of_generators ds v
    intro d hd
    exact h d.value (LieSubalgebra.subset_lieSpan (List.mem_map.mpr ⟨d,hd,rfl⟩))

end
end Closure.PlanarMultiplierCertificates
