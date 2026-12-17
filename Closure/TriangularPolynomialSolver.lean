module

public import Closure.TriangularPolynomialData
public import Closure.TriangularPolynomialModel

@[expose] public section

/-!
# End-to-end correctness for triangular polynomial Lie closure

All input data are rational univariate polynomials. The actual generated
algebra consists of derivations of the bivariate polynomial ring. The caller
does not supply a coordinate model, denominator factors, a generation theorem,
or a finite-dimensionality reduction. Every such connection is constructed
and proved for this class.
-/

namespace Closure.TriangularPolynomialSolver

noncomputable section

open Polynomial
open Closure.Generic

/-- Interpret the executable coefficient triple as an actual planar derivation. -/
def FieldData.value (d : FieldData) : PolyDer ℚ :=
  TriangularPolynomial.field d.p d.a d.b

@[simp] theorem FieldData.value_mk (p a b : ℚ[X]) :
    (FieldData.mk p a b).value = TriangularPolynomial.field p a b := rfl

@[simp] theorem value_verticalData (f : ℚ[X]) :
    (verticalData f).value = TriangularPolynomial.vertical f := by
  simp [verticalData, FieldData.value, TriangularPolynomial.field_zero_zero]

/-- The vector space spanned by the actual fields encoded in an output list. -/
def spanFields (ds : List FieldData) : Submodule ℚ (PolyDer ℚ) :=
  Submodule.span ℚ {D | D ∈ ds.map FieldData.value}

theorem spanFields_cons (d : FieldData) (ds : List FieldData) :
    spanFields (d :: ds) = Submodule.span ℚ {d.value} ⊔ spanFields ds := by
  have he : {D | D ∈ (d :: ds).map FieldData.value} =
      ({d.value} : Set (PolyDer ℚ)) ∪ {D | D ∈ ds.map FieldData.value} := by
    ext D
    simp
  rw [spanFields, he, Submodule.span_union]
  rfl

theorem spanFields_verticals (gs : List ℚ[X]) :
    spanFields (gs.map verticalData) =
      (PolynomialOrbitSolver.listSpan gs).map TriangularPolynomial.vertical := by
  rw [spanFields, PolynomialOrbitSolver.listSpan, Submodule.map_span]
  congr 1
  ext D
  simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨d, ⟨f, hf, rfl⟩, hd⟩
    exact ⟨f, hf, (value_verticalData f).symm.trans hd⟩
  · rintro ⟨f, hf, hd⟩
    exact ⟨verticalData f, ⟨f, hf, rfl⟩, (value_verticalData f).trans hd⟩

/-- The whole finite output retains the input field and every computed vertical. -/
theorem check_finite_data (p a b : ℚ[X]) (fs : List ℚ[X]) (ds : List FieldData)
    (h : check p a b fs = .finiteSpan ds) :
    ∃ gs, PolynomialOrbitSolver.check p a fs = .finiteSpan gs ∧
      ds = ⟨p, a, b⟩ :: gs.map verticalData := by
  cases hs : PolynomialOrbitSolver.check p a fs with
  | finiteSpan gs =>
      simp only [check, hs, Result.finiteSpan.injEq] at h
      exact ⟨gs, rfl, h.symm⟩
  | infiniteOrbit f => simp [check, hs] at h

/-- The reported negative witness is exactly the scalar solver's witness. -/
theorem check_infinite_data (p a b : ℚ[X]) (fs : List ℚ[X]) (f : ℚ[X])
    (h : check p a b fs = .infiniteOrbit f) :
    PolynomialOrbitSolver.check p a fs = .infiniteOrbit f := by
  cases hs : PolynomialOrbitSolver.check p a fs with
  | finiteSpan gs => simp [check, hs] at h
  | infiniteOrbit g =>
      simp only [check, hs, Result.infiniteOrbit.injEq] at h
      subst g
      rfl

/-- The returned list spans exactly the entire generated polynomial Lie algebra. -/
theorem check_finite_span (p a b : ℚ[X]) (fs : List ℚ[X]) (ds : List FieldData)
    (h : check p a b fs = .finiteSpan ds) :
    spanFields ds = (TriangularPolynomial.generated p a b fs).toSubmodule := by
  obtain ⟨gs, hg, rfl⟩ := check_finite_data p a b fs ds h
  rw [spanFields_cons, FieldData.value_mk, spanFields_verticals,
    PolynomialOrbitSolver.check_finite_span p a fs gs hg,
    TriangularPolynomial.generated_toSubmodule]

theorem check_finite_finiteDimensional (p a b : ℚ[X]) (fs : List ℚ[X])
    (ds : List FieldData) (h : check p a b fs = .finiteSpan ds) :
    FiniteDimensional ℚ (TriangularPolynomial.generated p a b fs) := by
  obtain ⟨gs, hg, _⟩ := check_finite_data p a b fs ds h
  exact (TriangularPolynomial.generated_finiteDimensional_iff p a b fs).mpr
    (PolynomialOrbitSolver.check_finite_finiteDimensional p a fs gs hg)

/-- Spanning-list length is an upper bound, with no independence assertion. -/
theorem spanFields_finrank_le_length (ds : List FieldData) :
    Module.finrank ℚ (spanFields ds) ≤ ds.length := by
  classical
  have he : {D | D ∈ ds.map FieldData.value} =
      (((ds.map FieldData.value).toFinset : Finset (PolyDer ℚ)) : Set (PolyDer ℚ)) := by
    ext D
    simp
  rw [spanFields, he]
  exact (finrank_span_finset_le_card (R := ℚ) _).trans
    (by simpa using List.toFinset_card_le (ds.map FieldData.value))

theorem check_finite_finrank_le_length (p a b : ℚ[X]) (fs : List ℚ[X])
    (ds : List FieldData) (h : check p a b fs = .finiteSpan ds) :
    Module.finrank ℚ (TriangularPolynomial.generated p a b fs) ≤ ds.length := by
  change Module.finrank ℚ (TriangularPolynomial.generated p a b fs).toSubmodule ≤ _
  rw [← check_finite_span p a b fs ds h]
  exact spanFields_finrank_le_length ds

theorem check_finite_mem (p a b : ℚ[X]) (fs : List ℚ[X]) (ds : List FieldData)
    (h : check p a b fs = .finiteSpan ds) (d : FieldData) (hd : d ∈ ds) :
    d.value ∈ TriangularPolynomial.generated p a b fs := by
  have hm : d.value ∈ spanFields ds :=
    Submodule.subset_span (List.mem_map.mpr ⟨d, hd, rfl⟩)
  rw [check_finite_span p a b fs ds h] at hm
  exact hm

/-- A negative answer supplies a nonzero input vertical field and independent
actual planar adjoint iterates, all inside the generated algebra. -/
theorem check_infinite_witness (p a b : ℚ[X]) (fs : List ℚ[X]) (f : ℚ[X])
    (h : check p a b fs = .infiniteOrbit f) :
    f ∈ fs ∧
      TriangularPolynomial.vertical f ∈ TriangularPolynomial.generated p a b fs ∧
      TriangularPolynomial.vertical f ≠ 0 ∧
      LinearIndependent ℚ (fun n : ℕ =>
        (fun D : PolyDer ℚ => ⁅TriangularPolynomial.field p a b, D⁆)^[n]
          (TriangularPolynomial.vertical f)) := by
  obtain ⟨hf, hli⟩ := PolynomialOrbitSolver.check_infinite_powers p a fs f
    (check_infinite_data p a b fs f h)
  have hv := TriangularPolynomial.vertical_orbit_linearIndependent p a b f hli
  exact ⟨hf, TriangularPolynomial.vertical_mem_generated p a b fs f hf,
    by simpa using hv.ne_zero (0 : ℕ), hv⟩

theorem check_infinite_sound (p a b : ℚ[X]) (fs : List ℚ[X]) (f : ℚ[X])
    (h : check p a b fs = .infiniteOrbit f) :
    ¬ FiniteDimensional ℚ (TriangularPolynomial.generated p a b fs) := by
  intro hfin
  exact PolynomialOrbitSolver.check_infinite_sound p a fs f
    (check_infinite_data p a b fs f h)
    ((TriangularPolynomial.generated_finiteDimensional_iff p a b fs).mp hfin)

/-- Every member of the reported independent orbit is in the input Lie algebra. -/
theorem check_infinite_orbit_mem (p a b : ℚ[X]) (fs : List ℚ[X]) (f : ℚ[X])
    (h : check p a b fs = .infiniteOrbit f) (n : ℕ) :
    (fun D : PolyDer ℚ => ⁅TriangularPolynomial.field p a b, D⁆)^[n]
      (TriangularPolynomial.vertical f) ∈ TriangularPolynomial.generated p a b fs := by
  induction n with
  | zero => exact (check_infinite_witness p a b fs f h).2.1
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (TriangularPolynomial.generated p a b fs).lie_mem
        (TriangularPolynomial.field_mem_generated p a b fs) ih

/-- The two output constructors cover every rational polynomial input. -/
theorem check_decisive (p a b : ℚ[X]) (fs : List ℚ[X]) :
    (∃ ds, check p a b fs = .finiteSpan ds) ∨
      (∃ f, check p a b fs = .infiniteOrbit f) := by
  cases h : check p a b fs with
  | finiteSpan ds => exact Or.inl ⟨ds, rfl⟩
  | infiniteOrbit f => exact Or.inr ⟨f, rfl⟩

/-- Full positive completeness for the actual generated polynomial algebra. -/
theorem exists_finiteSpan_iff_finiteDimensional (p a b : ℚ[X]) (fs : List ℚ[X]) :
    (∃ ds, check p a b fs = .finiteSpan ds) ↔
      FiniteDimensional ℚ (TriangularPolynomial.generated p a b fs) := by
  constructor
  · rintro ⟨ds, h⟩
    exact check_finite_finiteDimensional p a b fs ds h
  · intro hfin
    rcases check_decisive p a b fs with h | ⟨f, h⟩
    · exact h
    · exact False.elim (check_infinite_sound p a b fs f h hfin)

/-- Full negative completeness with an explicit returned polynomial witness. -/
theorem exists_infiniteOrbit_iff_not_finiteDimensional (p a b : ℚ[X])
    (fs : List ℚ[X]) :
    (∃ f, check p a b fs = .infiniteOrbit f) ↔
      ¬ FiniteDimensional ℚ (TriangularPolynomial.generated p a b fs) := by
  constructor
  · rintro ⟨f, h⟩
    exact check_infinite_sound p a b fs f h
  · intro hinf
    rcases check_decisive p a b fs with ⟨ds, h⟩ | h
    · exact False.elim (hinf (check_finite_finiteDimensional p a b fs ds h))
    · exact h

/-- The executable Boolean decides exactly finite-dimensional Lie closure. -/
theorem finiteDecision_iff (p a b : ℚ[X]) (fs : List ℚ[X]) :
    finiteDecision p a b fs = true ↔
      FiniteDimensional ℚ (TriangularPolynomial.generated p a b fs) := by
  cases h : check p a b fs with
  | finiteSpan ds =>
      simp only [finiteDecision, h]
      exact iff_of_true True.intro (check_finite_finiteDimensional p a b fs ds h)
  | infiniteOrbit f =>
      simp only [finiteDecision, h, Bool.false_eq_true]
      exact iff_of_false (by simp) (check_infinite_sound p a b fs f h)

/-- No vertical generators means the algebra generated by the single input field. -/
@[simp] theorem check_nil (p a b : ℚ[X]) :
    check p a b [] = .finiteSpan [⟨p, a, b⟩] := by
  simp [check, PolynomialOrbitSolver.check_nil]

/-- End-to-end positive correctness for the directly runnable list interface. -/
theorem checkCoefficients_finite_sound (p a b : List ℚ) (fs : List (List ℚ))
    (ds : List CoefficientField) (h : checkCoefficients p a b fs = .finiteSpan ds) :
    spanFields (ds.map CoefficientField.decode) =
      (TriangularPolynomial.generated
        (RationalInfinityInput.polynomialOfList p)
        (RationalInfinityInput.polynomialOfList a)
        (RationalInfinityInput.polynomialOfList b)
        (fs.map RationalInfinityInput.polynomialOfList)).toSubmodule ∧
      FiniteDimensional ℚ (TriangularPolynomial.generated
        (RationalInfinityInput.polynomialOfList p)
        (RationalInfinityInput.polynomialOfList a)
        (RationalInfinityInput.polynomialOfList b)
        (fs.map RationalInfinityInput.polynomialOfList)) ∧
      Module.finrank ℚ (TriangularPolynomial.generated
        (RationalInfinityInput.polynomialOfList p)
        (RationalInfinityInput.polynomialOfList a)
        (RationalInfinityInput.polynomialOfList b)
        (fs.map RationalInfinityInput.polynomialOfList)) ≤ ds.length := by
  have hc := checkCoefficients_correct p a b fs
  rw [h] at hc
  change Result.finiteSpan (ds.map CoefficientField.decode) = _ at hc
  exact ⟨check_finite_span _ _ _ _ _ hc.symm,
    check_finite_finiteDimensional _ _ _ _ _ hc.symm,
    by simpa using check_finite_finrank_le_length _ _ _ _ _ hc.symm⟩

/-- The printable negative coefficient list is a genuine planar Lie witness. -/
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
end Closure.TriangularPolynomialSolver
