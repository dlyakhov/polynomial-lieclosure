module

public import Closure.PlanarTangentResidualAutomatic
public import Closure.PlanarTangentResidualScalar
public import Closure.PlanarPolynomialMultiplier
public import Closure.TangentFiniteReduction

@[expose] public section

/-!
# Automatically materialized transverse and tangent data

An accepted primitive direction and the finite quotient result suffice to
construct every residual and every polynomial multiplier. No scalar seed,
normalizer coefficient, coordinate row, or degree bound is an external input.
The output is a reduction of the full original algebra; it does not assert
that the generated scalar space is finite dimensional.
-/

namespace Closure.PlanarTangentModel

open Closure.PlanarPolynomial (FieldData BivariateData polynomialValue)
open Closure.PlanarDirectionEncoding (Candidate)
open Closure.PlanarDirectionDiscovery
open Closure.PlanarMultiplierCertificates

/-- Finite, executable data for the entire tangent reduction. -/
structure Model (ds : List FieldData) where
  candidate : Candidate
  quotientBasis : List FieldData
  quotientDimension : ℕ
  residuals : List FieldData
  seeds : Vector BivariateData residuals.length
  normalizers : Vector BivariateData ds.length

/-- Compute all scalar data, using checked geometric facts only to justify
termination of the degree search. Those proof arguments are erased at runtime. -/
def build (ds : List FieldData) (c : Candidate) (ha : accept ds c = true)
    (qs : List FieldData) (dimension : ℕ)
    (hq : PlanarTransverseQuotient.check c.direction ds = .finiteBasis qs dimension) :
    Model ds :=
  let hv := accept_sound ds c ha
  let rs := PlanarTangentResidual.automaticResiduals c.direction ds qs
  { candidate := c
    quotientBasis := qs
    quotientDimension := dimension
    residuals := rs
    seeds := Vector.ofFn fun i =>
      PlanarPolynomialMultiplier.extract c.direction (rs.get i) hv.1
        (PlanarTangentResidual.automaticResiduals_sound c.direction ds qs dimension
          hv.2.2 hv.2.1 hq (rs.get i) (List.get_mem rs i)).2
    normalizers := Vector.ofFn fun i =>
      PlanarPolynomialMultiplier.extractNormalizer (ds.get i) c.direction hv.1
        (hv.2.2 _ (PlanarTangentResidual.input_mem_generated ds i)) }

noncomputable section

/-- Verifiable identities tying every returned datum to the actual input. -/
def Model.Sound (ds : List FieldData) (m : Model ds) : Prop :=
  accept ds m.candidate = true ∧
  PlanarTransverseQuotient.check m.candidate.direction ds =
    .finiteBasis m.quotientBasis m.quotientDimension ∧
  m.residuals = PlanarTangentResidual.automaticResiduals
    m.candidate.direction ds m.quotientBasis ∧
  (∀ i : Fin m.residuals.length, tangentCoefficientTest
    m.candidate.direction (m.residuals.get i) m.seeds[i.val] = true) ∧
  (∀ i : Fin ds.length, normalizerCoefficientTest
    (ds.get i) m.candidate.direction m.normalizers[i.val] = true)

/-- All materialized data satisfy their exact kernel-verifiable identities. -/
theorem build_sound (ds : List FieldData) (c : Candidate) (ha : accept ds c = true)
    (qs : List FieldData) (dimension : ℕ)
    (hq : PlanarTransverseQuotient.check c.direction ds = .finiteBasis qs dimension) :
    (build ds c ha qs dimension hq).Sound ds := by
  refine ⟨ha, hq, rfl, ?_, ?_⟩
  · intro i
    simp only [build, Vector.getElem_ofFn]
    exact PlanarPolynomialMultiplier.extract_checked _ _ _ _
  · intro i
    simp only [build, Vector.getElem_ofFn]
    exact PlanarPolynomialMultiplier.extractNormalizer_checked _ _ _ _

/-- A sound model retains the nonzero primitive normalized direction. -/
theorem Model.direction_valid (ds : List FieldData) (m : Model ds) (h : m.Sound ds) :
    ValidDirection ds m.candidate.direction.value := accept_sound ds m.candidate h.1

/-- Exact dimension and independence concern the whole transverse quotient. -/
theorem Model.quotient_sound (ds : List FieldData) (m : Model ds) (h : m.Sound ds) :
    LinearIndependent ℚ (GreedyBasis.family
      (PlanarTransverseQuotient.determinantValue m.candidate.direction) m.quotientBasis) ∧
    (∀ q ∈ m.quotientBasis, q.value ∈ PlanarPolynomialClosure.generated ds) ∧
    FiniteDimensional ℚ (PlanarTransverseQuotient.Quotient m.candidate.direction ds
      (m.direction_valid ds h).2.2) ∧
    Module.finrank ℚ (PlanarTransverseQuotient.Quotient m.candidate.direction ds
      (m.direction_valid ds h).2.2) = m.quotientDimension ∧
    m.quotientDimension = m.quotientBasis.length ∧ m.quotientDimension ≤ 3 :=
  PlanarTransverseQuotient.check_finite_sound _ _ _ _
    (m.direction_valid ds h).2.2 (m.direction_valid ds h).2.1 h.2.1

/-- The stored residuals generate the entire actual tangent ideal under the
original adjoint actions. They need not be a vector-space basis. -/
theorem Model.ideal_generation (ds : List FieldData) (m : Model ds) (h : m.Sound ds) :
    Tangent.adjointSpan (k := ℚ) (Set.range (PlanarTangentResidual.inputFamily ds))
      (PlanarTangentResidual.liftedResidualSet ds m.residuals) =
        (Tangent.tangentIdeal (PlanarPolynomialClosure.generated ds)
          m.candidate.direction.value (m.direction_valid ds h).2.2).toSubmodule := by
  rw [h.2.2.1]
  exact PlanarTangentResidual.automaticResiduals_generate_ideal _ _ _ _
    (m.direction_valid ds h).2.2 (m.direction_valid ds h).2.1 h.2.1

/-- Scalar seeds reproduce the returned residual fields exactly. -/
theorem Model.seed_values (ds : List FieldData) (m : Model ds) (h : m.Sound ds)
    (i : Fin m.residuals.length) :
    (m.residuals.get i).value = polynomialValue m.seeds[i.val] • m.candidate.direction.value :=
  (tangentCoefficientTest_eq_true_iff _ _ _).mp (h.2.2.2.1 i)

/-- Input normalizers reproduce every bracket with the chosen direction. -/
theorem Model.normalizer_values (ds : List FieldData) (m : Model ds) (h : m.Sound ds)
    (i : Fin ds.length) :
    ⁅(ds.get i).value, m.candidate.direction.value⁆ =
      polynomialValue m.normalizers[i.val] • m.candidate.direction.value :=
  (normalizerCoefficientTest_eq_true_iff _ _ _).mp (h.2.2.2.2 i)

/-- The complete residual list is finite with an explicit input-dependent size. -/
theorem Model.residual_count (ds : List FieldData) (m : Model ds) (h : m.Sound ds) :
    m.residuals.length = ds.length + m.quotientDimension * m.quotientDimension := by
  rw [h.2.2.1, PlanarTangentResidual.automaticResiduals_length,
    (m.quotient_sound ds h).2.2.2.2.1]

/-- The computed seeds and operators generate exactly all scalar coefficients
of the actual tangent ideal. No finite-dimensionality premise is assumed. -/
theorem Model.scalar_generation (ds : List FieldData) (m : Model ds) (h : m.Sound ds) :
    PlanarTangentResidual.scalarSpan ds m.residuals
      (fun i => m.normalizers[i.val]) (fun j => m.seeds[j.val]) =
        PlanarDirectionTests.coefficientSpace ds m.candidate.direction := by
  have hmem : ∀ r ∈ m.residuals, r.value ∈ PlanarPolynomialClosure.generated ds := by
    intro r hr
    rw [h.2.2.1] at hr
    exact (PlanarTangentResidual.automaticResiduals_sound _ _ _ _
      (m.direction_valid ds h).2.2 (m.direction_valid ds h).2.1 h.2.1 r hr).1
  exact PlanarTangentResidual.scalarSpan_eq_coefficientSpace ds m.residuals m.candidate.direction
    (m.direction_valid ds h).1 (m.direction_valid ds h).2.2 hmem (m.ideal_generation ds h)
    (fun i => m.normalizers[i.val]) (fun j => m.seeds[j.val]) h.2.2.2.2 h.2.2.2.1

/-- Deciding this computed scalar space is exactly the remaining finiteness
question for the original algebra, once its transverse quotient is finite. -/
theorem Model.finite_iff_scalarFinite (ds : List FieldData) (m : Model ds) (h : m.Sound ds) :
    FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) ↔
      FiniteDimensional ℚ (PlanarTangentResidual.scalarSpan ds m.residuals
        (fun i => m.normalizers[i.val]) (fun j => m.seeds[j.val])) := by
  rw [m.scalar_generation ds h]
  exact Tangent.tangent_finiteDimensional_iff_coefficients _ _
    (m.direction_valid ds h).1 (m.direction_valid ds h).2.2 (m.quotient_sound ds h).2.2.1

/-- In the finite case the whole algebra dimension is the computed quotient
dimension plus the exact dimension of the scalar space. -/
theorem Model.finrank_eq (ds : List FieldData) (m : Model ds) (h : m.Sound ds)
    (hf : FiniteDimensional ℚ (PlanarTangentResidual.scalarSpan ds m.residuals
      (fun i => m.normalizers[i.val]) (fun j => m.seeds[j.val]))) :
    Module.finrank ℚ (PlanarPolynomialClosure.generated ds) = m.quotientDimension +
      Module.finrank ℚ (PlanarTangentResidual.scalarSpan ds m.residuals
        (fun i => m.normalizers[i.val]) (fun j => m.seeds[j.val])) := by
  let : FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) :=
    (m.finite_iff_scalarFinite ds h).mpr hf
  have hh := Tangent.tangent_finrank_eq_coefficients_add_quotient
    (PlanarPolynomialClosure.generated ds) m.candidate.direction.value
    (m.direction_valid ds h).1 (m.direction_valid ds h).2.2
  change Module.finrank ℚ (PlanarPolynomialClosure.generated ds) =
    Module.finrank ℚ (PlanarDirectionTests.coefficientSpace ds m.candidate.direction) +
    Module.finrank ℚ (PlanarTransverseQuotient.Quotient m.candidate.direction ds
      (m.direction_valid ds h).2.2) at hh
  rw [(m.quotient_sound ds h).2.2.2.1, ← m.scalar_generation ds h] at hh
  simpa only [Nat.add_comm] using hh

end
end Closure.PlanarTangentModel
