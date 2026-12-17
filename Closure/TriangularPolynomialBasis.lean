module

public import Closure.TriangularPolynomialBasisData

@[expose] public section

/-!
# Certified bases of the entire generated triangular polynomial algebra

The computed finite output is independent and spans exactly the actual input
Lie algebra. Its returned natural number is proved equal to `Module.finrank`,
and a formal `Module.Basis` consists of these same stored polynomial fields.
All zero, repeated, dependent and overlapping-generator cases are included.
-/

namespace Closure.TriangularPolynomialBasis

noncomputable section

open Polynomial
open Closure.Generic
open Closure.TriangularPolynomialSolver (FieldData CoefficientField spanFields)

/-- The coefficient test has the exact specification required by the selector. -/
theorem independent_spec (ds : List FieldData) :
    TriangularFieldIndependence.independent ds = true ↔
      LinearIndependent ℚ (GreedyBasis.family FieldData.value ds) :=
  TriangularFieldIndependence.independent_eq_true_iff ds

theorem listSpan_eq_spanFields (ds : List FieldData) :
    GreedyBasis.listSpan (k := ℚ) FieldData.value ds = spanFields ds :=
  GreedyBasis.listSpan_eq_span_map FieldData.value ds

theorem spanFields_eq_span_range (ds : List FieldData) :
    spanFields ds = Submodule.span ℚ
      (Set.range (fun i : Fin ds.length => (ds[i.val]).value)) :=
  (listSpan_eq_spanFields ds).symm

/-- Every retained field is literally an entry of the original finite list. -/
theorem basisList_sublist (ds : List FieldData) : (basisList ds).Sublist ds :=
  GreedyBasis.select_sublist _ ds

theorem basisList_linearIndependent (ds : List FieldData) :
    LinearIndependent ℚ (fun i : Fin (basisList ds).length =>
      ((basisList ds)[i.val]).value) :=
  GreedyBasis.select_linearIndependent FieldData.value
    TriangularFieldIndependence.independent independent_spec ds

/-- Discarding dependencies preserves the exact space of actual planar fields. -/
theorem basisList_span (ds : List FieldData) : spanFields (basisList ds) = spanFields ds := by
  simpa only [basisList, listSpan_eq_spanFields] using
    GreedyBasis.select_span FieldData.value TriangularFieldIndependence.independent
      independent_spec ds

theorem basisList_value_ne_zero (ds : List FieldData) (d : FieldData)
    (hd : d ∈ basisList ds) : d.value ≠ 0 :=
  GreedyBasis.select_value_ne_zero FieldData.value TriangularFieldIndependence.independent
    independent_spec ds d hd

theorem basisList_nodup (ds : List FieldData) : (basisList ds).Nodup :=
  GreedyBasis.select_nodup FieldData.value TriangularFieldIndependence.independent
    independent_spec ds

/-- Exact dimension for any finite list of triangular polynomial fields. -/
theorem basisList_finrank_eq_length (ds : List FieldData) :
    Module.finrank ℚ (spanFields ds) = (basisList ds).length := by
  rw [← listSpan_eq_spanFields]
  exact GreedyBasis.select_finrank_eq_length FieldData.value
    TriangularFieldIndependence.independent independent_spec ds

/-- The selected stored fields themselves form a basis of the original span. -/
def basisOfList (ds : List FieldData) :
    Module.Basis (Fin (basisList ds).length) ℚ (spanFields ds) :=
  (GreedyBasis.basis FieldData.value TriangularFieldIndependence.independent
    independent_spec ds).map (LinearEquiv.ofEq _ _ (listSpan_eq_spanFields ds))

@[simp] theorem basisOfList_apply (ds : List FieldData) (i : Fin (basisList ds).length) :
    (basisOfList ds i : PolyDer ℚ) = ((basisList ds)[i.val]).value := by
  change ((GreedyBasis.basis FieldData.value TriangularFieldIndependence.independent
    independent_spec ds i : GreedyBasis.listSpan (k := ℚ) FieldData.value ds) : PolyDer ℚ) = _
  exact GreedyBasis.coe_basis_apply FieldData.value TriangularFieldIndependence.independent
    independent_spec ds i

/-- Every finite result refines precisely an actual Stage 24 spanning list. -/
theorem check_finite_data (p a b : ℚ[X]) (fs : List ℚ[X])
    (bs : List FieldData) (d : ℕ) (h : check p a b fs = .finiteBasis bs d) :
    ∃ ds, TriangularPolynomialSolver.check p a b fs = .finiteSpan ds ∧
      bs = basisList ds ∧ d = bs.length := by
  cases hs : TriangularPolynomialSolver.check p a b fs with
  | finiteSpan ds =>
      simp only [check, hs, Result.finiteBasis.injEq] at h
      exact ⟨ds, rfl, h.1.symm, h.2.symm.trans (congrArg List.length h.1)⟩
  | infiniteOrbit f => simp [check, hs] at h

theorem check_finite_dimension_eq_length (p a b : ℚ[X]) (fs : List ℚ[X])
    (bs : List FieldData) (d : ℕ) (h : check p a b fs = .finiteBasis bs d) :
    d = bs.length := by
  obtain ⟨_, _, _, hd⟩ := check_finite_data p a b fs bs d h
  exact hd

/-- The full output basis spans exactly the original generated Lie algebra. -/
theorem check_finite_span (p a b : ℚ[X]) (fs : List ℚ[X])
    (bs : List FieldData) (d : ℕ) (h : check p a b fs = .finiteBasis bs d) :
    spanFields bs = (TriangularPolynomial.generated p a b fs).toSubmodule := by
  obtain ⟨ds, hs, rfl, _⟩ := check_finite_data p a b fs bs d h
  rw [basisList_span]
  exact TriangularPolynomialSolver.check_finite_span p a b fs ds hs

theorem check_finite_linearIndependent (p a b : ℚ[X]) (fs : List ℚ[X])
    (bs : List FieldData) (d : ℕ) (h : check p a b fs = .finiteBasis bs d) :
    LinearIndependent ℚ (fun i : Fin bs.length => (bs[i.val]).value) := by
  obtain ⟨ds, _, rfl, _⟩ := check_finite_data p a b fs bs d h
  exact basisList_linearIndependent ds

theorem check_finite_finiteDimensional (p a b : ℚ[X]) (fs : List ℚ[X])
    (bs : List FieldData) (d : ℕ) (h : check p a b fs = .finiteBasis bs d) :
    FiniteDimensional ℚ (TriangularPolynomial.generated p a b fs) := by
  obtain ⟨ds, hs, _, _⟩ := check_finite_data p a b fs bs d h
  exact TriangularPolynomialSolver.check_finite_finiteDimensional p a b fs ds hs

/-- The reported dimension is exact, for the entire generated algebra. -/
theorem check_finite_finrank_eq (p a b : ℚ[X]) (fs : List ℚ[X])
    (bs : List FieldData) (d : ℕ) (h : check p a b fs = .finiteBasis bs d) :
    Module.finrank ℚ (TriangularPolynomial.generated p a b fs) = d := by
  obtain ⟨ds, hs, rfl, hd⟩ := check_finite_data p a b fs bs d h
  change Module.finrank ℚ (TriangularPolynomial.generated p a b fs).toSubmodule = d
  rw [← TriangularPolynomialSolver.check_finite_span p a b fs ds hs,
    basisList_finrank_eq_length, ← hd]

theorem check_finite_mem (p a b : ℚ[X]) (fs : List ℚ[X])
    (bs : List FieldData) (d : ℕ) (h : check p a b fs = .finiteBasis bs d)
    (v : FieldData) (hv : v ∈ bs) :
    v.value ∈ TriangularPolynomial.generated p a b fs := by
  have hm : v.value ∈ spanFields bs :=
    Submodule.subset_span (List.mem_map.mpr ⟨v, hv, rfl⟩)
  rw [check_finite_span p a b fs bs d h] at hm
  exact hm

/-- The actual output vectors form a formal basis of the actual Lie algebra. -/
def finiteBasis (p a b : ℚ[X]) (fs : List ℚ[X])
    (bs : List FieldData) (d : ℕ) (h : check p a b fs = .finiteBasis bs d) :
    Module.Basis (Fin bs.length) ℚ (TriangularPolynomial.generated p a b fs) :=
  (Module.Basis.span (check_finite_linearIndependent p a b fs bs d h)).map
    (LinearEquiv.ofEq _ _ ((spanFields_eq_span_range bs).symm.trans
      (check_finite_span p a b fs bs d h)))

@[simp] theorem finiteBasis_apply (p a b : ℚ[X]) (fs : List ℚ[X])
    (bs : List FieldData) (d : ℕ) (h : check p a b fs = .finiteBasis bs d)
    (i : Fin bs.length) :
    (finiteBasis p a b fs bs d h i : PolyDer ℚ) = (bs[i.val]).value := by
  simp only [finiteBasis, Module.Basis.map_apply, Module.Basis.span_apply]
  rfl

/-- A basis indexed by the computed dimension itself. -/
def returnedBasis (p a b : ℚ[X]) (fs : List ℚ[X])
    (bs : List FieldData) (d : ℕ) (h : check p a b fs = .finiteBasis bs d) :
    Module.Basis (Fin d) ℚ (TriangularPolynomial.generated p a b fs) :=
  (finiteBasis p a b fs bs d h).reindex
    (finCongr (check_finite_dimension_eq_length p a b fs bs d h).symm)

/-- Consolidated positive contract: a basis, exact dimension, and finite closure. -/
theorem check_finite_sound (p a b : ℚ[X]) (fs : List ℚ[X])
    (bs : List FieldData) (d : ℕ) (h : check p a b fs = .finiteBasis bs d) :
    LinearIndependent ℚ (fun i : Fin bs.length => (bs[i.val]).value) ∧
      spanFields bs = (TriangularPolynomial.generated p a b fs).toSubmodule ∧
      FiniteDimensional ℚ (TriangularPolynomial.generated p a b fs) ∧
      Module.finrank ℚ (TriangularPolynomial.generated p a b fs) = d ∧
      d = bs.length :=
  ⟨check_finite_linearIndependent p a b fs bs d h, check_finite_span p a b fs bs d h,
    check_finite_finiteDimensional p a b fs bs d h, check_finite_finrank_eq p a b fs bs d h,
    check_finite_dimension_eq_length p a b fs bs d h⟩

/-- The negative outcome is preserved, including the precise polynomial witness. -/
theorem check_infinite_iff (p a b : ℚ[X]) (fs : List ℚ[X]) (f : ℚ[X]) :
    check p a b fs = .infiniteOrbit f ↔
      TriangularPolynomialSolver.check p a b fs = .infiniteOrbit f := by
  cases hs : TriangularPolynomialSolver.check p a b fs <;> simp [check, hs]

theorem check_infinite_witness (p a b : ℚ[X]) (fs : List ℚ[X]) (f : ℚ[X])
    (h : check p a b fs = .infiniteOrbit f) :
    f ∈ fs ∧
      TriangularPolynomial.vertical f ∈ TriangularPolynomial.generated p a b fs ∧
      TriangularPolynomial.vertical f ≠ 0 ∧
      LinearIndependent ℚ (fun n : ℕ =>
        (fun D : PolyDer ℚ => ⁅TriangularPolynomial.field p a b, D⁆)^[n]
          (TriangularPolynomial.vertical f)) :=
  TriangularPolynomialSolver.check_infinite_witness p a b fs f
    ((check_infinite_iff p a b fs f).mp h)

theorem check_infinite_sound (p a b : ℚ[X]) (fs : List ℚ[X]) (f : ℚ[X])
    (h : check p a b fs = .infiniteOrbit f) :
    ¬ FiniteDimensional ℚ (TriangularPolynomial.generated p a b fs) :=
  TriangularPolynomialSolver.check_infinite_sound p a b fs f
    ((check_infinite_iff p a b fs f).mp h)

/-- Every member of the unchanged independent orbit stays in the input algebra. -/
theorem check_infinite_orbit_mem (p a b : ℚ[X]) (fs : List ℚ[X]) (f : ℚ[X])
    (h : check p a b fs = .infiniteOrbit f) (n : ℕ) :
    (fun D : PolyDer ℚ => ⁅TriangularPolynomial.field p a b, D⁆)^[n]
      (TriangularPolynomial.vertical f) ∈ TriangularPolynomial.generated p a b fs :=
  TriangularPolynomialSolver.check_infinite_orbit_mem p a b fs f
    ((check_infinite_iff p a b fs f).mp h) n

/-- Every finite algebra has a computed independent basis and exact dimension. -/
theorem exists_finiteBasis_iff_finiteDimensional (p a b : ℚ[X]) (fs : List ℚ[X]) :
    (∃ bs d, check p a b fs = .finiteBasis bs d) ↔
      FiniteDimensional ℚ (TriangularPolynomial.generated p a b fs) := by
  constructor
  · rintro ⟨bs, d, h⟩
    exact check_finite_finiteDimensional p a b fs bs d h
  · intro hfin
    cases h : check p a b fs with
    | finiteBasis bs d => exact ⟨bs, d, rfl⟩
    | infiniteOrbit f => exact False.elim (check_infinite_sound p a b fs f h hfin)

theorem exists_infiniteOrbit_iff_not_finiteDimensional (p a b : ℚ[X])
    (fs : List ℚ[X]) :
    (∃ f, check p a b fs = .infiniteOrbit f) ↔
      ¬ FiniteDimensional ℚ (TriangularPolynomial.generated p a b fs) := by
  simp only [check_infinite_iff]
  exact TriangularPolynomialSolver.exists_infiniteOrbit_iff_not_finiteDimensional p a b fs

/-- A finite dimension is returned exactly when it is the true finite dimension. -/
theorem exactDimension_eq_some_iff (p a b : ℚ[X]) (fs : List ℚ[X]) (d : ℕ) :
    exactDimension p a b fs = some d ↔
      FiniteDimensional ℚ (TriangularPolynomial.generated p a b fs) ∧
      Module.finrank ℚ (TriangularPolynomial.generated p a b fs) = d := by
  cases h : check p a b fs with
  | finiteBasis bs n =>
      have hfin := check_finite_finiteDimensional p a b fs bs n h
      have hrank := check_finite_finrank_eq p a b fs bs n h
      simp [exactDimension, h, hfin, hrank]
  | infiniteOrbit f =>
      have hn := check_infinite_sound p a b fs f h
      simp [exactDimension, h, hn]

/-- `none` denotes infinite closure, distinct from finite dimension zero. -/
theorem exactDimension_eq_none_iff (p a b : ℚ[X]) (fs : List ℚ[X]) :
    exactDimension p a b fs = none ↔
      ¬ FiniteDimensional ℚ (TriangularPolynomial.generated p a b fs) := by
  cases h : check p a b fs with
  | finiteBasis bs n =>
      have hfin := check_finite_finiteDimensional p a b fs bs n h
      simp [exactDimension, h, hfin]
  | infiniteOrbit f =>
      have hn := check_infinite_sound p a b fs f h
      simp [exactDimension, h, hn]

/-- The printable basis and dimension satisfy the same full positive contract. -/
theorem checkCoefficients_finite_sound (p a b : List ℚ) (fs : List (List ℚ))
    (bs : List CoefficientField) (d : ℕ)
    (h : checkCoefficients p a b fs = .finiteBasis bs d) :
    let pp := RationalInfinityInput.polynomialOfList p
    let aa := RationalInfinityInput.polynomialOfList a
    let bb := RationalInfinityInput.polynomialOfList b
    let seeds := fs.map RationalInfinityInput.polynomialOfList
    let fields := bs.map CoefficientField.decode
    LinearIndependent ℚ (fun i : Fin fields.length => (fields[i.val]).value) ∧
      spanFields fields = (TriangularPolynomial.generated pp aa bb seeds).toSubmodule ∧
      FiniteDimensional ℚ (TriangularPolynomial.generated pp aa bb seeds) ∧
      Module.finrank ℚ (TriangularPolynomial.generated pp aa bb seeds) = d ∧
      d = bs.length := by
  have hc := checkCoefficients_correct p a b fs
  rw [h] at hc
  change Result.finiteBasis (bs.map CoefficientField.decode) d = _ at hc
  simpa only [List.length_map] using check_finite_sound _ _ _ _ _ _ hc.symm

/-- A printable negative result retains the same actual planar witness. -/
theorem checkCoefficients_infinite_witness (p a b : List ℚ) (fs : List (List ℚ))
    (cs : List ℚ) (h : checkCoefficients p a b fs = .infiniteOrbit cs) :
    let pp := RationalInfinityInput.polynomialOfList p
    let aa := RationalInfinityInput.polynomialOfList a
    let bb := RationalInfinityInput.polynomialOfList b
    let seeds := fs.map RationalInfinityInput.polynomialOfList
    let f := RationalInfinityInput.polynomialOfList cs
    f ∈ seeds ∧
      TriangularPolynomial.vertical f ∈ TriangularPolynomial.generated pp aa bb seeds ∧
      TriangularPolynomial.vertical f ≠ 0 ∧
      LinearIndependent ℚ (fun n : ℕ =>
        (fun D : PolyDer ℚ => ⁅TriangularPolynomial.field pp aa bb, D⁆)^[n]
          (TriangularPolynomial.vertical f)) := by
  have hc := checkCoefficients_correct p a b fs
  rw [h] at hc
  change Result.infiniteOrbit (RationalInfinityInput.polynomialOfList cs) = _ at hc
  exact check_infinite_witness _ _ _ _ _ hc.symm

end
end Closure.TriangularPolynomialBasis
