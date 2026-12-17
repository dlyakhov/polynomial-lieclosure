module

public import Closure.PlanarPolynomialData

@[expose] public section

/-!
# Exact recognition of triangular coefficient shape

The recognizer accepts arbitrary polynomial data, including redundant zero
coefficient rows, and constructs the triangular model whenever the supplied
coordinates have that shape. Failure reports absence of this shape only.
-/

namespace Closure.PlanarPolynomial

open Polynomial
open scoped Polynomial.Bivariate

/-- All stored coefficients in `y` of exponent at least `n` vanish. -/
def zeroAbove (n : ℕ) (p : BivariateData) : Bool :=
  (List.range p.length).all (fun j =>
    if n ≤ j then RationalResidueRoot.zeroTest (coeff p j) else true)

/-- Recognize `p(x) ∂x + (a(x)y+b(x)) ∂y` in the supplied coordinates. -/
def toTriangular (d : FieldData) : Option TriangularPolynomialSolver.FieldData :=
  if zeroAbove 1 d.p && zeroAbove 2 d.q then
    some ⟨coeff d.p 0, coeff d.q 1, coeff d.q 0⟩
  else none

/-- Embed a triangular result back into the raw planar input representation. -/
def ofTriangular (d : TriangularPolynomialSolver.FieldData) : FieldData :=
  ⟨[d.p], [d.b, d.a]⟩

/-- Recognize every generator, preserving the input order. -/
def toTriangularList : List FieldData → Option (List TriangularPolynomialSolver.FieldData)
  | [] => some []
  | d :: ds =>
      match toTriangular d, toTriangularList ds with
      | some t, some ts => some (t :: ts)
      | _, _ => none

theorem zeroAbove_eq_true_iff (n : ℕ) (p : BivariateData) :
    zeroAbove n p = true ↔ ∀ j, n ≤ j → coeff p j = 0 := by
  simp only [zeroAbove, List.all_eq_true, List.mem_range]
  constructor
  · intro h j hj
    by_cases hlt : j < p.length
    · have hz := h j hlt
      simpa only [hj, ite_true, RationalResidueRoot.zeroTest_iff] using hz
    · exact coeff_eq_zero_of_length_le p j (by omega)
  · intro h j _
    by_cases hj : n ≤ j
    · simp [hj, RationalResidueRoot.zeroTest_iff, h j hj]
    · simp [hj]

noncomputable section

theorem decode_eq_constant (p : BivariateData) (hp : zeroAbove 1 p = true) :
    decode p = Polynomial.C (coeff p 0) := by
  apply Polynomial.ext
  intro j
  cases j with
  | zero => simp
  | succ j =>
      simp [(zeroAbove_eq_true_iff 1 p).mp hp (j + 1) (by omega)]

theorem decode_eq_affine (p : BivariateData) (hp : zeroAbove 2 p = true) :
    decode p = Polynomial.C (coeff p 1) * Polynomial.X + Polynomial.C (coeff p 0) := by
  apply Polynomial.ext
  intro j
  cases j with
  | zero => simp
  | succ j =>
      cases j with
      | zero => simp
      | succ j =>
          simp [(zeroAbove_eq_true_iff 2 p).mp hp (j + 2) (by omega)]

@[simp] theorem equivMvPolynomial_C (f : ℚ[X]) :
    Polynomial.Bivariate.equivMvPolynomial ℚ (Polynomial.C f) =
      TriangularPolynomial.embedX f := by
  simp [Polynomial.Bivariate.equivMvPolynomial, TriangularPolynomial.embedX,
    Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

@[simp] theorem ofTriangular_value (d : TriangularPolynomialSolver.FieldData) :
    (ofTriangular d).value = d.value := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i
  · change (ofTriangular d).value (MvPolynomial.X 0) =
      TriangularPolynomial.field d.p d.a d.b (MvPolynomial.X 0)
    simp [ofTriangular, polynomialValue, decode]
  · change (ofTriangular d).value (MvPolynomial.X 1) =
      TriangularPolynomial.field d.p d.a d.b (MvPolynomial.X 1)
    simp only [FieldData.value_y, ofTriangular, polynomialValue, decode_cons, decode_nil,
      mul_zero, add_zero, map_add, map_mul, equivMvPolynomial_C,
      Polynomial.Bivariate.equivMvPolynomial_X, TriangularPolynomial.field_y]
    ring

/-- Successful recognition preserves the actual two-dimensional vector field. -/
theorem toTriangular_sound (d : FieldData) (t : TriangularPolynomialSolver.FieldData)
    (h : toTriangular d = some t) : d.value = t.value := by
  unfold toTriangular at h
  split at h
  next hs =>
    have hs' : zeroAbove 1 d.p = true ∧ zeroAbove 2 d.q = true := by simpa using hs
    have hp := decode_eq_constant d.p hs'.1
    have hq := decode_eq_affine d.q hs'.2
    cases h
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i <;>
      simp [FieldData.value, components, hp, hq,
        TriangularPolynomialSolver.FieldData.value, TriangularPolynomial.field]
  next hs => simp at h

/-- Recognition is complete for this shape in the supplied coordinate system. -/
theorem toTriangular_complete (d : FieldData) (t : TriangularPolynomialSolver.FieldData)
    (h : d.value = t.value) : toTriangular d = some t := by
  have hv : d.value = (ofTriangular t).value := h.trans (ofTriangular_value t).symm
  have hc := fieldMap_injective hv
  have hp := congrFun hc (0 : Fin 2)
  have hq := congrFun hc (1 : Fin 2)
  change decode d.p = decode [t.p] at hp
  change decode d.q = decode [t.b, t.a] at hq
  simp only [decode_cons, decode_nil, mul_zero, add_zero] at hp hq
  have hp0 : coeff d.p 0 = t.p := by
    simpa using congrArg (fun p : ℚ[X][Y] => p.coeff 0) hp
  have hq0 : coeff d.q 0 = t.b := by
    simpa using congrArg (fun p : ℚ[X][Y] => p.coeff 0) hq
  have hq1 : coeff d.q 1 = t.a := by
    simpa using congrArg (fun p : ℚ[X][Y] => p.coeff 1) hq
  have hps : zeroAbove 1 d.p = true := by
    apply (zeroAbove_eq_true_iff 1 d.p).mpr
    intro j hj
    rw [← decode_coeff, hp]
    cases j with
    | zero => omega
    | succ j => simp
  have hqs : zeroAbove 2 d.q = true := by
    apply (zeroAbove_eq_true_iff 2 d.q).mpr
    intro j hj
    rw [← decode_coeff, hq]
    cases j with
    | zero => omega
    | succ j =>
        cases j with
        | zero => omega
        | succ j => simp
  simp [toTriangular, hps, hqs, hp0, hq0, hq1]

/-- Successful shape recognition is equivalent to equality of actual fields. -/
theorem toTriangular_eq_some_iff (d : FieldData) (t : TriangularPolynomialSolver.FieldData) :
    toTriangular d = some t ↔ d.value = t.value :=
  ⟨toTriangular_sound d t, toTriangular_complete d t⟩

@[simp] theorem toTriangular_ofTriangular (d : TriangularPolynomialSolver.FieldData) :
    toTriangular (ofTriangular d) = some d := by
  cases d
  simp [toTriangular, ofTriangular, zeroAbove, coeff, List.range_succ]

/-- Every successfully recognized input generator retains its exact semantic value. -/
theorem toTriangularList_sound (ds : List FieldData)
    (ts : List TriangularPolynomialSolver.FieldData) (h : toTriangularList ds = some ts) :
    ds.map FieldData.value = ts.map TriangularPolynomialSolver.FieldData.value := by
  induction ds generalizing ts with
  | nil => simp [toTriangularList] at h; subst ts; rfl
  | cons d ds ih =>
      cases ht : toTriangular d with
      | none => simp [toTriangularList, ht] at h
      | some t =>
          cases hs : toTriangularList ds with
          | none => simp [toTriangularList, ht, hs] at h
          | some us =>
              simp only [toTriangularList, ht, hs, Option.some.injEq] at h
              subst ts
              simp only [List.map_cons]
              rw [toTriangular_sound d t ht, ih us hs]

end
end Closure.PlanarPolynomial
