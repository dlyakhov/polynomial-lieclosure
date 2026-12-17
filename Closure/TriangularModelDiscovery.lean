module

public import Closure.TriangularPolynomialBasis

@[expose] public section

/-!
# Automatic discovery of a one-direction triangular model

The caller supplies a list of arbitrary triangular coefficient triples, with
no distinguished generator. The program chooses a nonvertical input field,
computes the rational proportionality factors of the `(p,a)` components,
and extracts the remaining vertical polynomials. The recognition test is
complete precisely when those pairs span at most one rational direction.
A failed recognition is not a statement about infinite dimensionality.
-/

namespace Closure.TriangularModelDiscovery

open Polynomial Closure.Generic
open Closure.TriangularPolynomialSolver (FieldData)
open Closure.RationalResidueRoot (zeroTest)

/-- The automatically discovered distinguished field and vertical seeds. -/
structure ModelData where
  pivot : FieldData
  seeds : List ℚ[X]

/-- Executable zero field, also used when all supplied fields are vertical. -/
def zeroField : FieldData :=
  ⟨ExecutablePolynomial.zero, ExecutablePolynomial.zero, ExecutablePolynomial.zero⟩

/-- A field has a nonzero horizontal or linear-in-y component. -/
def transverse (d : FieldData) : Bool := !(zeroTest d.p && zeroTest d.a)

/-- The first nonvertical input field; zero for an entirely vertical list. -/
def choosePivot (ds : List FieldData) : FieldData :=
  (ds.find? transverse).getD zeroField

/-- Candidate proportionality factor, read from a nonzero pivot coefficient. -/
def ratio (base d : FieldData) : ℚ :=
  if zeroTest base.p then
    d.a.coeff base.a.natDegree / base.a.coeff base.a.natDegree
  else d.p.coeff base.p.natDegree / base.p.coeff base.p.natDegree

/-- Exact executable scalar multiplication of a rational polynomial. -/
def scale (c : ℚ) (f : ℚ[X]) : ℚ[X] :=
  ExecutablePolynomial.mul (ExecutablePolynomial.monomial 0 c) f

/-- The vertical coefficient remaining after subtracting the pivot multiple. -/
def residual (base d : FieldData) : ℚ[X] :=
  ExecutablePolynomial.sub d.b (scale (ratio base d) base.b)

/-- Both nonvertical polynomial components must have the same rational ratio. -/
def pairTest (base d : FieldData) : Bool :=
  zeroTest (ExecutablePolynomial.sub d.p (scale (ratio base d) base.p)) &&
  zeroTest (ExecutablePolynomial.sub d.a (scale (ratio base d) base.a))

def constructedModel (ds : List FieldData) : ModelData :=
  ⟨choosePivot ds, ds.map (residual (choosePivot ds))⟩

/-- Automatic model recognition; failure means this structural branch is absent. -/
def recognize (ds : List FieldData) : Option ModelData :=
  if ds.all (pairTest (choosePivot ds)) then some (constructedModel ds) else none

@[simp] theorem scale_eq (c : ℚ) (f : ℚ[X]) : scale c f = c • f := by
  simp [scale, Polynomial.C_mul']

@[simp] theorem residual_eq (base d : FieldData) :
    residual base d = d.b - ratio base d • base.b := by
  simp [residual]

theorem transverse_eq_false_iff (d : FieldData) :
    transverse d = false ↔ d.p = 0 ∧ d.a = 0 := by
  simp [transverse, RationalResidueRoot.zeroTest_iff]

theorem transverse_eq_true_iff (d : FieldData) :
    transverse d = true ↔ d.p ≠ 0 ∨ d.a ≠ 0 := by
  rw [← Bool.not_eq_false, transverse_eq_false_iff]
  tauto

theorem pairTest_eq_true_iff (base d : FieldData) :
    pairTest base d = true ↔
      d.p = ratio base d • base.p ∧ d.a = ratio base d • base.a := by
  simp [pairTest, RationalResidueRoot.zeroTest_iff, sub_eq_zero]

theorem choosePivot_mem_or_zero (ds : List FieldData) :
    choosePivot ds ∈ ds ∨ choosePivot ds = zeroField := by
  cases h : ds.find? transverse with
  | none => exact Or.inr (by simp [choosePivot, h])
  | some d =>
      exact Or.inl (by simpa [choosePivot, h] using List.mem_of_find?_eq_some h)

theorem recognize_eq_some_iff (ds : List FieldData) (m : ModelData) :
    recognize ds = some m ↔
      (∀ d ∈ ds, pairTest (choosePivot ds) d = true) ∧ constructedModel ds = m := by
  unfold recognize
  split_ifs with h <;> simp_all [List.all_eq_true]

theorem ratio_eq_of_proportional (base d : FieldData)
    (hb : base.p ≠ 0 ∨ base.a ≠ 0) (c : ℚ)
    (hp : d.p = c • base.p) (ha : d.a = c • base.a) :
    ratio base d = c := by
  unfold ratio
  split_ifs with h
  · have hp0 := (RationalResidueRoot.zeroTest_iff base.p).mp h
    have ha0 : base.a ≠ 0 := hb.resolve_left (not_not.mpr hp0)
    have hc : base.a.coeff base.a.natDegree ≠ 0 := by
      simpa using Polynomial.leadingCoeff_ne_zero.mpr ha0
    rw [ha, Polynomial.coeff_smul, smul_eq_mul]
    exact mul_div_cancel_right₀ c hc
  · have hp0 : base.p ≠ 0 := by
      intro hp0
      exact h ((RationalResidueRoot.zeroTest_iff base.p).mpr hp0)
    have hc : base.p.coeff base.p.natDegree ≠ 0 := by
      simpa using Polynomial.leadingCoeff_ne_zero.mpr hp0
    rw [hp, Polynomial.coeff_smul, smul_eq_mul]
    exact mul_div_cancel_right₀ c hc

theorem pairTest_of_proportional (base d : FieldData)
    (hb : base.p ≠ 0 ∨ base.a ≠ 0) (c : ℚ)
    (hp : d.p = c • base.p) (ha : d.a = c • base.a) :
    pairTest base d = true := by
  rw [pairTest_eq_true_iff, ratio_eq_of_proportional base d hb c hp ha]
  exact ⟨hp, ha⟩

/-- Exact recognized class: all `(p,a)` pairs lie on one rational line,
including its degenerate zero case. -/
def CommonDirection (ds : List FieldData) : Prop :=
  ∃ u v : ℚ[X], ∀ d ∈ ds, ∃ c : ℚ, d.p = c • u ∧ d.a = c • v

theorem recognize_commonDirection (ds : List FieldData) (m : ModelData)
    (h : recognize ds = some m) : CommonDirection ds := by
  obtain ⟨hm, _⟩ := (recognize_eq_some_iff ds m).mp h
  refine ⟨(choosePivot ds).p, (choosePivot ds).a, ?_⟩
  intro d hd
  exact ⟨ratio (choosePivot ds) d, (pairTest_eq_true_iff _ _).mp (hm d hd)⟩

theorem recognize_complete (ds : List FieldData) (h : CommonDirection ds) :
    recognize ds = some (constructedModel ds) := by
  apply (recognize_eq_some_iff ds _).mpr
  refine ⟨?_, rfl⟩
  cases hf : ds.find? transverse with
  | none =>
      have hall := List.find?_eq_none.mp hf
      intro d hd
      have hz : d.p = 0 ∧ d.a = 0 :=
        (transverse_eq_false_iff d).mp (Bool.eq_false_iff.mpr (hall d hd))
      rw [pairTest_eq_true_iff]
      simp [choosePivot, hf, zeroField, hz]
  | some base =>
      have hbmem := List.mem_of_find?_eq_some hf
      have hb : base.p ≠ 0 ∨ base.a ≠ 0 :=
        (transverse_eq_true_iff base).mp (List.find?_some hf)
      obtain ⟨u, v, huv⟩ := h
      obtain ⟨c0, hp0, ha0⟩ := huv base hbmem
      have hc0 : c0 ≠ 0 := by
        intro hz
        simp only [hz, zero_smul] at hp0 ha0
        exact hb.elim (fun h => h hp0) (fun h => h ha0)
      intro d hd
      obtain ⟨c, hp, ha⟩ := huv d hd
      have hdp : d.p = (c / c0) • base.p := by
        rw [hp0, smul_smul, div_mul_cancel₀ c hc0]
        exact hp
      have hda : d.a = (c / c0) • base.a := by
        rw [ha0, smul_smul, div_mul_cancel₀ c hc0]
        exact ha
      simpa only [choosePivot, hf, Option.getD_some] using
        pairTest_of_proportional base d hb (c / c0) hdp hda

theorem recognize_isSome_iff (ds : List FieldData) :
    (recognize ds).isSome = true ↔ CommonDirection ds := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp h
    exact recognize_commonDirection ds m hm
  · intro h
    rw [recognize_complete ds h]
    rfl

theorem recognize_all_vertical (ds : List FieldData)
    (h : ∀ d ∈ ds, d.p = 0 ∧ d.a = 0) :
    recognize ds = some (constructedModel ds) := by
  apply recognize_complete
  refine ⟨0, 0, ?_⟩
  intro d hd
  exact ⟨0, by simpa using h d hd⟩

noncomputable section

/-- The actual Lie algebra generated by the supplied list, without a pivot. -/
def generated (ds : List FieldData) : LieSubalgebra ℚ (PolyDer ℚ) :=
  LieSubalgebra.lieSpan ℚ (PolyDer ℚ) {D | D ∈ ds.map FieldData.value}

theorem mem_generated (ds : List FieldData) (d : FieldData) (hd : d ∈ ds) :
    d.value ∈ generated ds :=
  LieSubalgebra.subset_lieSpan (List.mem_map.mpr ⟨d, hd, rfl⟩)

@[simp] theorem zeroField_value : zeroField.value = 0 := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i <;> simp [zeroField, FieldData.value]

theorem choosePivot_mem_generated (ds : List FieldData) :
    (choosePivot ds).value ∈ generated ds := by
  rcases choosePivot_mem_or_zero ds with h | h
  · exact mem_generated ds _ h
  · rw [h, zeroField_value]
    exact (generated ds).zero_mem

/-- Each successful scalar check is an identity of actual planar fields. -/
theorem value_decomposition (base d : FieldData) (h : pairTest base d = true) :
    d.value = ratio base d • base.value + TriangularPolynomial.vertical (residual base d) := by
  obtain ⟨hp, ha⟩ := (pairTest_eq_true_iff base d).mp h
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i
  · simp [FieldData.value, hp]
  · simp [FieldData.value, ha, residual_eq, smul_add]

/-- Successful recognition preserves the entire generated Lie algebra. -/
theorem recognize_generated_eq (ds : List FieldData) (m : ModelData)
    (h : recognize ds = some m) :
    generated ds = TriangularPolynomial.generated m.pivot.p m.pivot.a m.pivot.b m.seeds := by
  obtain ⟨hm, rfl⟩ := (recognize_eq_some_iff ds m).mp h
  let base := choosePivot ds
  let fs := ds.map (residual base)
  change generated ds = TriangularPolynomial.generated base.p base.a base.b fs
  apply le_antisymm
  · apply LieSubalgebra.lieSpan_le.mpr
    intro D hD
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hD
    rw [value_decomposition base d (hm d hd)]
    exact (TriangularPolynomial.generated base.p base.a base.b fs).add_mem
      ((TriangularPolynomial.generated base.p base.a base.b fs).smul_mem _
        (TriangularPolynomial.field_mem_generated base.p base.a base.b fs))
      (TriangularPolynomial.vertical_mem_generated base.p base.a base.b fs _
        (List.mem_map.mpr ⟨d, hd, rfl⟩))
  · apply LieSubalgebra.lieSpan_le.mpr
    intro D hD
    rcases Set.mem_insert_iff.mp hD with rfl | hD
    · exact choosePivot_mem_generated ds
    · obtain ⟨f, hf, rfl⟩ := hD
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hf
      have he := value_decomposition base d (hm d hd)
      have hv : TriangularPolynomial.vertical (residual base d) =
          d.value - ratio base d • base.value := by
        rw [he]
        module
      rw [hv]
      exact (generated ds).sub_mem (mem_generated ds d hd)
        ((generated ds).smul_mem _ (choosePivot_mem_generated ds))

end
end Closure.TriangularModelDiscovery
