module

public import Closure.PlanarTangentModel
public import Closure.PlanarAutomaticSolverData
public import Closure.PlanarPrimitiveFactor
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

/-!
# A basis of the full polynomial Lie algebra from its exact scalar model

The finite quotient representatives and a basis of the complete tangent
coefficient space give a literal list of fields in the original coordinates.
The sound model supplies all membership and generation facts.  Independence
of the resulting list follows from its exact span and the dimension formula.
-/

namespace Closure.PlanarScalarBasisTransport

open Closure.PlanarPolynomial (FieldData BivariateData polynomialValue)
open Closure.PlanarTangentModel (Model)
open Closure.GreedyBasis (family listSpan)

/-- Return the transverse representatives followed by the independent tangent fields. -/
def liftBasis (ds : List FieldData) (m : Model ds) (bs : List BivariateData) :
    List FieldData :=
  m.quotientBasis ++ bs.map (fun f => PlanarPrimitiveFactor.multiply f m.candidate.direction)

@[simp] theorem liftBasis_length (ds : List FieldData) (m : Model ds)
    (bs : List BivariateData) :
    (liftBasis ds m bs).length = m.quotientBasis.length + bs.length := by
  simp only [liftBasis, List.length_append, List.length_map]

noncomputable section

/-- Appending raw lists takes the supremum of their interpreted spans. -/
theorem listSpan_append {k M α : Type*} [Field k] [AddCommGroup M] [Module k M]
    (value : α → M) (xs ys : List α) :
    listSpan (k := k) value (xs ++ ys) = listSpan value xs ⊔ listSpan value ys := by
  simp only [GreedyBasis.listSpan_eq_span_map, List.map_append]
  have hs : {y | y ∈ xs.map value ++ ys.map value} =
      {y | y ∈ xs.map value} ∪ {y | y ∈ ys.map value} := by
    ext y
    simp only [Set.mem_ofPred_eq, List.mem_append, Set.mem_union]
  rw [hs, Submodule.span_union]

/-- Multiplication of every stored scalar by the direction transports its entire span. -/
theorem multiply_listSpan (v : FieldData) (bs : List BivariateData) :
    listSpan (k := ℚ) FieldData.value
      (bs.map (fun f => PlanarPrimitiveFactor.multiply f v)) =
        (listSpan (k := ℚ) polynomialValue bs).map (Tangent.polynomialMultiplier v.value) := by
  rw [GreedyBasis.listSpan_eq_span_map, GreedyBasis.listSpan_eq_span_map, Submodule.map_span]
  congr 1
  ext D
  simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image]
  constructor
  · rintro ⟨d, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨polynomialValue f, ⟨f, hf, rfl⟩, PlanarPrimitiveFactor.multiply_value f v |>.symm⟩
  · rintro ⟨g, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨PlanarPrimitiveFactor.multiply f v, ⟨f, hf, rfl⟩,
      PlanarPrimitiveFactor.multiply_value f v⟩

/-- The stored quotient representatives and the complete tangent intersection span the algebra. -/
theorem quotient_sup_tangent (ds : List FieldData) (m : Model ds) (hm : m.Sound ds) :
    listSpan (k := ℚ) FieldData.value m.quotientBasis ⊔
      ((PlanarPolynomialClosure.generated ds).toSubmodule ⊓
        Tangent.tangentSubspace m.candidate.direction.value) =
      (PlanarPolynomialClosure.generated ds).toSubmodule := by
  have hv := m.direction_valid ds hm
  have hq := m.quotient_sound ds hm
  have hc := PlanarTangentResidual.automaticRelationsCheck_true
    m.candidate.direction ds m.quotientBasis m.quotientDimension hv.2.2 hv.2.1 hm.2.1
  have hcomp := (PlanarTangentResidual.residual_reduction ds m.quotientBasis
    m.candidate.direction hq.2.1 hv.2.1 hv.2.2
    (PlanarTangentResidual.inputRows m.candidate.direction ds m.quotientBasis)
    (PlanarTangentResidual.bracketRows m.candidate.direction m.quotientBasis) hc hq.1).2.2.2.2
  have hmap := congrArg (fun W : Submodule ℚ (PlanarPolynomialClosure.generated ds) =>
    W.map (PlanarPolynomialClosure.generated ds).toSubmodule.subtype) hcomp.sup_eq_top
  have hlift :
      (Submodule.span ℚ (Set.range (PlanarTangentResidual.liftFamily ds m.quotientBasis hq.2.1))).map
          (PlanarPolynomialClosure.generated ds).toSubmodule.subtype =
        listSpan (k := ℚ) FieldData.value m.quotientBasis := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  simpa only [Submodule.map_sup, hlift, Tangent.tangentIdeal_ambient_eq_inf,
    Submodule.map_top, Submodule.range_subtype] using hmap

/-- A scalar spanning list lifts to a spanning list of the entire original algebra. -/
theorem liftBasis_span (ds : List FieldData) (m : Model ds) (hm : m.Sound ds)
    (bs : List BivariateData)
    (hspan : listSpan (k := ℚ) polynomialValue bs =
      PlanarDirectionTests.coefficientSpace ds m.candidate.direction) :
    listSpan (k := ℚ) FieldData.value (liftBasis ds m bs) =
      (PlanarPolynomialClosure.generated ds).toSubmodule := by
  rw [liftBasis, listSpan_append, multiply_listSpan, hspan,
    PlanarTangentResidual.coefficientSpace_multiplier_map]
  exact quotient_sup_tangent ds m hm

/-- The exact scalar basis gives both finite dimensionality and the whole-algebra dimension. -/
theorem finite_dimension (ds : List FieldData) (m : Model ds) (hm : m.Sound ds)
    (bs : List BivariateData) (hli : LinearIndependent ℚ (family polynomialValue bs))
    (hspan : listSpan (k := ℚ) polynomialValue bs =
      PlanarDirectionTests.coefficientSpace ds m.candidate.direction) :
    FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) ∧
      Module.finrank ℚ (PlanarPolynomialClosure.generated ds) =
        m.quotientDimension + bs.length := by
  have hscalar : listSpan (k := ℚ) polynomialValue bs =
      PlanarTangentResidual.scalarSpan ds m.residuals
        (fun i => m.normalizers[i.val]) (fun j => m.seeds[j.val]) :=
    hspan.trans (m.scalar_generation ds hm).symm
  have hf : FiniteDimensional ℚ (listSpan (k := ℚ) polynomialValue bs) :=
    Module.Finite.span_of_finite ℚ (Set.finite_range (family polynomialValue bs))
  have hfs : FiniteDimensional ℚ (PlanarTangentResidual.scalarSpan ds m.residuals
      (fun i => m.normalizers[i.val]) (fun j => m.seeds[j.val])) := hscalar ▸ hf
  refine ⟨(m.finite_iff_scalarFinite ds hm).mpr hfs, ?_⟩
  rw [m.finrank_eq ds hm hfs, ← hscalar]
  exact congrArg (m.quotientDimension + ·)
    ((finrank_span_eq_card hli).trans (Fintype.card_fin bs.length))

/-- Complete Stage25-style output contract, with no external generation premise. -/
theorem finiteBasis_sound (ds : List FieldData) (m : Model ds) (hm : m.Sound ds)
    (bs : List BivariateData) (hli : LinearIndependent ℚ (family polynomialValue bs))
    (hspan : listSpan (k := ℚ) polynomialValue bs =
      PlanarDirectionTests.coefficientSpace ds m.candidate.direction) :
    PlanarAutomaticSolver.FiniteBasis ds (liftBasis ds m bs)
      (m.quotientDimension + bs.length) := by
  have hsp := liftBasis_span ds m hm bs hspan
  obtain ⟨hfd, hrank⟩ := finite_dimension ds m hm bs hli hspan
  have hlen : m.quotientDimension + bs.length = (liftBasis ds m bs).length := by
    rw [liftBasis_length, (m.quotient_sound ds hm).2.2.2.2.1]
  refine ⟨?_, hsp, hfd, hrank, hlen⟩
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card (Fin (liftBasis ds m bs).length) =
    Module.finrank ℚ (listSpan (k := ℚ) FieldData.value (liftBasis ds m bs))
  rw [Fintype.card_fin, hsp]
  change (liftBasis ds m bs).length = Module.finrank ℚ (PlanarPolynomialClosure.generated ds)
  rw [hrank, hlen]

/-- The closure algorithm may use the exact Stage28 scalar-word space directly. -/
theorem finiteBasis_sound_of_scalarSpan (ds : List FieldData) (m : Model ds) (hm : m.Sound ds)
    (bs : List BivariateData) (hli : LinearIndependent ℚ (family polynomialValue bs))
    (hspan : listSpan (k := ℚ) polynomialValue bs =
      PlanarTangentResidual.scalarSpan ds m.residuals
        (fun i => m.normalizers[i.val]) (fun j => m.seeds[j.val])) :
    PlanarAutomaticSolver.FiniteBasis ds (liftBasis ds m bs)
      (m.quotientDimension + bs.length) :=
  finiteBasis_sound ds m hm bs hli (hspan.trans (m.scalar_generation ds hm))

/-- The semantic basis consists of exactly the stored lifted fields in output order. -/
def finiteBasis (ds : List FieldData) (m : Model ds) (hm : m.Sound ds)
    (bs : List BivariateData) (hli : LinearIndependent ℚ (family polynomialValue bs))
    (hspan : listSpan (k := ℚ) polynomialValue bs =
      PlanarDirectionTests.coefficientSpace ds m.candidate.direction) :
    Module.Basis (Fin (liftBasis ds m bs).length) ℚ (PlanarPolynomialClosure.generated ds) :=
  (Module.Basis.span (finiteBasis_sound ds m hm bs hli hspan).1).map
    (LinearEquiv.ofEq _ _ (finiteBasis_sound ds m hm bs hli hspan).2.1)

@[simp] theorem finiteBasis_apply (ds : List FieldData) (m : Model ds) (hm : m.Sound ds)
    (bs : List BivariateData) (hli : LinearIndependent ℚ (family polynomialValue bs))
    (hspan : listSpan (k := ℚ) polynomialValue bs =
      PlanarDirectionTests.coefficientSpace ds m.candidate.direction)
    (i : Fin (liftBasis ds m bs).length) :
    ((finiteBasis ds m hm bs hli hspan i : PlanarPolynomialClosure.generated ds) : Generic.PolyDer ℚ) =
      family FieldData.value (liftBasis ds m bs) i := by
  simp only [finiteBasis, Module.Basis.map_apply, Module.Basis.span_apply]
  rfl

/-- The same actual-field basis, indexed by the reported total dimension. -/
def returnedBasis (ds : List FieldData) (m : Model ds) (hm : m.Sound ds)
    (bs : List BivariateData) (hli : LinearIndependent ℚ (family polynomialValue bs))
    (hspan : listSpan (k := ℚ) polynomialValue bs =
      PlanarDirectionTests.coefficientSpace ds m.candidate.direction) :
    Module.Basis (Fin (m.quotientDimension + bs.length)) ℚ
      (PlanarPolynomialClosure.generated ds) :=
  (finiteBasis ds m hm bs hli hspan).reindex
    (finCongr (finiteBasis_sound ds m hm bs hli hspan).2.2.2.2.symm)

/-- No duplicate raw field survives in the full returned basis. -/
theorem liftBasis_nodup (ds : List FieldData) (m : Model ds) (hm : m.Sound ds)
    (bs : List BivariateData) (hli : LinearIndependent ℚ (family polynomialValue bs))
    (hspan : listSpan (k := ℚ) polynomialValue bs =
      PlanarDirectionTests.coefficientSpace ds m.candidate.direction) :
    (liftBasis ds m bs).Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro i j hij
  exact (finiteBasis_sound ds m hm bs hli hspan).1.injective (congrArg FieldData.value hij)

end
end Closure.PlanarScalarBasisTransport
