module

public import Closure.PlanarDirectionTests

@[expose] public section

/-!
# The actual tangent ideal prepared from checked polynomial data

A primitive direction and a successful executable normalization check
construct the Lie ideal `A ∩ Q[x,y]V` in the actual generated input algebra.
The direction need not itself belong to `A`. No generation, normalization,
or scalar-model answer is supplied separately by the caller.
-/

namespace Closure.PlanarDirectionTests

open Closure.Generic
open Closure.PlanarPolynomial (FieldData)

noncomputable section

/-- The actual tangent Lie ideal, with normalization derived from the executable check. -/
def preparedIdeal (ds : List FieldData) (v : FieldData) (hv : PrimitiveField v.value)
    (h : candidateCheck ds v = true) : LieIdeal ℚ (PlanarPolynomialClosure.generated ds) :=
  Tangent.tangentIdeal (PlanarPolynomialClosure.generated ds) v.value
    (candidateCheck_normalizedBy ds v hv h)

/-- Exact ambient intersection describing the prepared ideal. -/
theorem preparedIdeal_ambient_eq (ds : List FieldData) (v : FieldData)
    (hv : PrimitiveField v.value) (h : candidateCheck ds v = true) :
    (preparedIdeal ds v hv h).toSubmodule.map
      (PlanarPolynomialClosure.generated ds).toSubmodule.subtype =
      (PlanarPolynomialClosure.generated ds).toSubmodule ⊓ Tangent.tangentSubspace v.value :=
  Tangent.tangentIdeal_ambient_eq_inf _ _ _

/-- For actual algebra elements, ideal membership is exactly polynomial tangency. -/
theorem preparedIdeal_mem_iff (ds : List FieldData) (v : FieldData)
    (hv : PrimitiveField v.value) (h : candidateCheck ds v = true)
    (D : PlanarPolynomialClosure.generated ds) :
    D ∈ preparedIdeal ds v hv h ↔ polynomialDeterminant v.value (D : PolyDer ℚ) = 0 :=
  (Tangent.mem_tangentIdeal _ _ _ D).trans (Tangent.tangent_iff_determinant_eq_zero hv)

/-- On any stored field known to belong to the algebra, the executable determinant
test decides membership in the prepared Lie ideal. -/
theorem preparedIdeal_raw_mem_iff (ds : List FieldData) (v d : FieldData)
    (hv : PrimitiveField v.value) (h : candidateCheck ds v = true)
    (hd : d.value ∈ PlanarPolynomialClosure.generated ds) :
    (⟨d.value, hd⟩ : PlanarPolynomialClosure.generated ds) ∈ preparedIdeal ds v hv h ↔
      tangentTest v d = true :=
  (preparedIdeal_mem_iff ds v hv h _).trans (tangentTest_eq_true_iff_determinant v d).symm

theorem preparedIdeal_bracket_mem (ds : List FieldData) (v : FieldData)
    (hv : PrimitiveField v.value) (h : candidateCheck ds v = true)
    (D E : PlanarPolynomialClosure.generated ds) (hE : E ∈ preparedIdeal ds v hv h) :
    ⁅D, E⁆ ∈ preparedIdeal ds v hv h :=
  (preparedIdeal ds v hv h).lie_mem hE

/-- Polynomial scalar coefficients whose multiples of the direction lie in the input algebra. -/
def coefficientSpace (ds : List FieldData) (v : FieldData) : Submodule ℚ (Generic.Poly ℚ) :=
  Tangent.tangentCoefficients (PlanarPolynomialClosure.generated ds) v.value

@[simp] theorem mem_coefficientSpace (ds : List FieldData) (v : FieldData) (f : Generic.Poly ℚ) :
    f ∈ coefficientSpace ds v ↔ f • v.value ∈ PlanarPolynomialClosure.generated ds := Iff.rfl

/-- Coefficients give a faithful linear model of the entire prepared tangent ideal. -/
def coefficientsEquivIdeal (ds : List FieldData) (v : FieldData)
    (hv : PrimitiveField v.value) (h : candidateCheck ds v = true) :
    coefficientSpace ds v ≃ₗ[ℚ] preparedIdeal ds v hv h :=
  Tangent.coefficientsEquivIdeal _ _ (candidateCheck_nonzero ds v h)
    (candidateCheck_normalizedBy ds v hv h)

@[simp] theorem coefficientsEquivIdeal_apply (ds : List FieldData) (v : FieldData)
    (hv : PrimitiveField v.value) (h : candidateCheck ds v = true) (f : coefficientSpace ds v) :
    (((coefficientsEquivIdeal ds v hv h f : preparedIdeal ds v hv h) :
      PlanarPolynomialClosure.generated ds) : PolyDer ℚ) = (f : Generic.Poly ℚ) • v.value := rfl

theorem coefficientSpace_finiteDimensional_iff (ds : List FieldData) (v : FieldData)
    (hv : PrimitiveField v.value) (h : candidateCheck ds v = true) :
    FiniteDimensional ℚ (coefficientSpace ds v) ↔ FiniteDimensional ℚ (preparedIdeal ds v hv h) :=
  Tangent.tangentCoefficients_finiteDimensional_iff _ _ (candidateCheck_nonzero ds v h)
    (candidateCheck_normalizedBy ds v hv h)

theorem coefficientSpace_finrank (ds : List FieldData) (v : FieldData)
    (hv : PrimitiveField v.value) (h : candidateCheck ds v = true) :
    Module.finrank ℚ (coefficientSpace ds v) = Module.finrank ℚ (preparedIdeal ds v hv h) :=
  (coefficientsEquivIdeal ds v hv h).finrank_eq

end
end Closure.PlanarDirectionTests
