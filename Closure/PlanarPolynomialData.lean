module

public import Closure.TriangularPolynomialBasisData
public import Mathlib.Algebra.Polynomial.Bivariate

@[expose] public section

/-!
# Executable arbitrary planar polynomial fields

A bivariate polynomial is stored by its finite list of coefficients in `y`,
each of which is a rational polynomial in `x`.  This avoids noncomputable
nested polynomial ring instances in the executable path.  The semantic map
is the usual algebra equivalence to `MvPolynomial (Fin 2) ℚ`.
-/

namespace Closure.PlanarPolynomial

open Polynomial
open scoped Polynomial.Bivariate
open Closure.Generic

abbrev BivariateData := List ℚ[X]

/-- Raw coefficients are ordered first by powers of `y`, then by powers of `x`. -/
def ofCoefficients (cs : List (List ℚ)) : BivariateData :=
  cs.map RationalInfinityInput.polynomialOfList

/-- A coefficient outside the stored rows is zero. -/
def coeff (p : BivariateData) (j : ℕ) : ℚ[X] :=
  p.getD j ExecutablePolynomial.zero

/-- Materialize the first `N` polynomial coefficient rows. -/
def ofCoeff (N : ℕ) (f : ℕ → ℚ[X]) : BivariateData :=
  (List.range N).map f

def add (p q : BivariateData) : BivariateData :=
  ofCoeff (max p.length q.length) (fun j => ExecutablePolynomial.add (coeff p j) (coeff q j))

def sub (p q : BivariateData) : BivariateData :=
  ofCoeff (max p.length q.length) (fun j => ExecutablePolynomial.sub (coeff p j) (coeff q j))

/-- Multiply every coefficient row by a polynomial in `x`. -/
def mulX (f : ℚ[X]) (p : BivariateData) : BivariateData :=
  p.map (ExecutablePolynomial.mul f)

/-- Horner multiplication, using exact executable rational polynomial arithmetic. -/
def mul : BivariateData → BivariateData → BivariateData
  | [], _ => []
  | f :: p, q => add (mulX f q) (ExecutablePolynomial.zero :: mul p q)

def dx (p : BivariateData) : BivariateData := p.map ExecutablePolynomial.derivative

def dy (p : BivariateData) : BivariateData :=
  ofCoeff p.length (fun j => ExecutablePolynomial.mul (coeff p (j + 1))
    (ExecutablePolynomial.monomial 0 (j + 1 : ℚ)))

def scale (c : ℚ) (p : BivariateData) : BivariateData :=
  mulX (ExecutablePolynomial.monomial 0 c) p

structure FieldData where
  p : BivariateData
  q : BivariateData

def FieldData.ofCoefficients (p q : List (List ℚ)) : FieldData :=
  ⟨PlanarPolynomial.ofCoefficients p, PlanarPolynomial.ofCoefficients q⟩

def FieldData.add (d e : FieldData) : FieldData := ⟨PlanarPolynomial.add d.p e.p, PlanarPolynomial.add d.q e.q⟩
def FieldData.sub (d e : FieldData) : FieldData := ⟨PlanarPolynomial.sub d.p e.p, PlanarPolynomial.sub d.q e.q⟩
def FieldData.scale (c : ℚ) (d : FieldData) : FieldData := ⟨PlanarPolynomial.scale c d.p, PlanarPolynomial.scale c d.q⟩

def FieldData.act (d : FieldData) (f : BivariateData) : BivariateData :=
  PlanarPolynomial.add (mul d.p (dx f)) (mul d.q (dy f))

/-- The coefficient formula for the actual planar Lie bracket. -/
def FieldData.bracket (d e : FieldData) : FieldData :=
  ⟨PlanarPolynomial.sub (d.act e.p) (e.act d.p), PlanarPolynomial.sub (d.act e.q) (e.act d.q)⟩

noncomputable section

/-- Standard nested polynomial interpretation, with `y` the outer variable. -/
def decode : BivariateData → ℚ[X][Y]
  | [] => 0
  | f :: p => Polynomial.C f + Polynomial.X * decode p

@[simp] theorem decode_nil : decode [] = 0 := rfl
@[simp] theorem decode_cons (f : ℚ[X]) (p : BivariateData) :
    decode (f :: p) = Polynomial.C f + Polynomial.X * decode p := rfl

@[simp] theorem decode_coeff (p : BivariateData) (j : ℕ) :
    (decode p).coeff j = coeff p j := by
  induction p generalizing j with
  | nil => simp [decode, coeff]
  | cons f p ih =>
      cases j with
      | zero => simp [decode, coeff]
      | succ j => simpa [decode, coeff, Polynomial.coeff_X_mul] using ih j

@[simp] theorem coeff_ofCoeff (N : ℕ) (f : ℕ → ℚ[X]) (j : ℕ) :
    coeff (ofCoeff N f) j = if j < N then f j else 0 := by
  simp [coeff, ofCoeff, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hj : j < N <;> simp [hj]

theorem coeff_eq_zero_of_length_le (p : BivariateData) (j : ℕ) (hj : p.length ≤ j) :
    coeff p j = 0 := by
  unfold coeff
  rw [List.getD_eq_default _ _ hj, ExecutablePolynomial.zero_eq]

/-- Every bivariate polynomial has a finite raw coefficient representation. -/
theorem decode_surjective : Function.Surjective decode := by
  intro p
  refine ⟨ofCoeff (p.natDegree + 1) p.coeff, ?_⟩
  apply Polynomial.ext
  intro j
  by_cases hj : j < p.natDegree + 1
  · simp [hj]
  · have hz : p.natDegree < j := by omega
    simp [hj, Polynomial.coeff_eq_zero_of_natDegree_lt hz]

@[simp] theorem decode_add (p q : BivariateData) : decode (add p q) = decode p + decode q := by
  ext j
  by_cases hj : j < max p.length q.length
  · simp [add, hj]
  · have hp := coeff_eq_zero_of_length_le p j (by omega)
    have hq := coeff_eq_zero_of_length_le q j (by omega)
    simp [add, hj, hp, hq]

@[simp] theorem decode_sub (p q : BivariateData) : decode (sub p q) = decode p - decode q := by
  ext j
  by_cases hj : j < max p.length q.length
  · simp [sub, hj]
  · have hp := coeff_eq_zero_of_length_le p j (by omega)
    have hq := coeff_eq_zero_of_length_le q j (by omega)
    simp [sub, hj, hp, hq]

@[simp] theorem decode_mulX (f : ℚ[X]) (p : BivariateData) :
    decode (mulX f p) = Polynomial.C f * decode p := by
  induction p with
  | nil => simp [mulX]
  | cons g p ih =>
      simp only [mulX, List.map_cons, decode_cons, ExecutablePolynomial.mul_eq]
      change Polynomial.C (f * g) + Polynomial.X * decode (mulX f p) = _
      rw [ih, map_mul]
      ring

@[simp] theorem decode_mul (p q : BivariateData) : decode (mul p q) = decode p * decode q := by
  induction p with
  | nil => simp [mul]
  | cons f p ih =>
      simp only [mul, decode_add, decode_mulX, decode_cons, ExecutablePolynomial.zero_eq,
        map_zero, zero_add, ih]
      ring

@[simp] theorem decode_dx (p : BivariateData) :
    decode (dx p) = PolynomialModule.equivPolynomialSelf (Polynomial.derivative'.mapCoeffs (decode p)) := by
  apply Polynomial.ext
  intro j
  change (decode (dx p)).coeff j = ((decode p).coeff j).derivative
  rw [decode_coeff, decode_coeff]
  unfold dx coeff
  have hz : ExecutablePolynomial.derivative ExecutablePolynomial.zero =
      ExecutablePolynomial.zero := by simp
  calc
    (List.map ExecutablePolynomial.derivative p).getD j ExecutablePolynomial.zero =
        (List.map ExecutablePolynomial.derivative p).getD j
          (ExecutablePolynomial.derivative ExecutablePolynomial.zero) := by rw [hz]
    _ = ExecutablePolynomial.derivative (p.getD j ExecutablePolynomial.zero) :=
      by rw [List.getD_map]
    _ = _ := ExecutablePolynomial.derivative_eq _

@[simp] theorem decode_dy (p : BivariateData) : decode (dy p) = (decode p).derivative := by
  ext j
  by_cases hj : j < p.length
  · simp [dy, hj, Polynomial.coeff_derivative, Polynomial.monomial_zero_left]
  · have hp := coeff_eq_zero_of_length_le p (j + 1) (by omega)
    simp [dy, hj, hp, Polynomial.coeff_derivative]

@[simp] theorem decode_scale (c : ℚ) (p : BivariateData) : decode (scale c p) = c • decode p := by
  simp [scale, Polynomial.monomial_zero_left, Algebra.smul_def]

/-- The standard faithful interpretation as a polynomial on the plane. -/
def polynomialValue (p : BivariateData) : Generic.Poly ℚ :=
  Polynomial.Bivariate.equivMvPolynomial ℚ (decode p)

/-- Semantic polynomial components, in the order horizontal then vertical. -/
def components (d : FieldData) : Fin 2 → ℚ[X][Y] := ![decode d.p, decode d.q]

/-- Pairs of bivariate polynomials determine actual polynomial derivations. -/
def fieldMap : (Fin 2 → ℚ[X][Y]) →ₗ[ℚ] Generic.PolyDer ℚ where
  toFun f := MvPolynomial.mkDerivation ℚ
    (fun i => Polynomial.Bivariate.equivMvPolynomial ℚ (f i))
  map_add' f g := by
    apply MvPolynomial.derivation_ext
    intro i
    simp
  map_smul' c f := by
    apply MvPolynomial.derivation_ext
    intro i
    simp

/-- Every actual planar polynomial derivation is determined by a component pair. -/
theorem fieldMap_surjective : Function.Surjective fieldMap := by
  intro D
  refine ⟨fun i => (Polynomial.Bivariate.equivMvPolynomial ℚ).symm
    (D (MvPolynomial.X i)), ?_⟩
  apply MvPolynomial.derivation_ext
  intro i
  simp [fieldMap]

@[simp] theorem fieldMap_X (f : Fin 2 → ℚ[X][Y]) (i : Fin 2) :
    fieldMap f (MvPolynomial.X i) = Polynomial.Bivariate.equivMvPolynomial ℚ (f i) := by
  simp [fieldMap]

theorem fieldMap_injective : Function.Injective fieldMap := by
  intro f g h
  funext i
  apply (Polynomial.Bivariate.equivMvPolynomial ℚ).injective
  have hi := congrArg (fun D : Generic.PolyDer ℚ => D (MvPolynomial.X i)) h
  simpa only [fieldMap_X] using hi

def FieldData.value (d : FieldData) : Generic.PolyDer ℚ := fieldMap (components d)

@[simp] theorem fieldMap_components (d : FieldData) : fieldMap (components d) = d.value := rfl
/-- The raw input type covers every planar polynomial field over the rationals. -/
theorem FieldData.value_surjective : Function.Surjective FieldData.value := by
  intro D
  obtain ⟨f, hf⟩ := fieldMap_surjective D
  obtain ⟨p, hp⟩ := decode_surjective (f 0)
  obtain ⟨q, hq⟩ := decode_surjective (f 1)
  refine ⟨⟨p, q⟩, ?_⟩
  have hc : components (⟨p, q⟩ : FieldData) = f := by
    funext i
    fin_cases i <;> simp [components, hp, hq]
  simpa only [FieldData.value, hc] using hf


@[simp] theorem FieldData.value_x (d : FieldData) :
    d.value (MvPolynomial.X 0) = polynomialValue d.p := by simp [FieldData.value, components, polynomialValue]

@[simp] theorem FieldData.value_y (d : FieldData) :
    d.value (MvPolynomial.X 1) = polynomialValue d.q := by simp [FieldData.value, components, polynomialValue]

@[simp] theorem polynomialValue_add (p q : BivariateData) :
    polynomialValue (add p q) = polynomialValue p + polynomialValue q := by simp [polynomialValue]
@[simp] theorem polynomialValue_sub (p q : BivariateData) :
    polynomialValue (sub p q) = polynomialValue p - polynomialValue q := by simp [polynomialValue]
@[simp] theorem polynomialValue_mul (p q : BivariateData) :
    polynomialValue (mul p q) = polynomialValue p * polynomialValue q := by simp [polynomialValue]
@[simp] theorem polynomialValue_scale (c : ℚ) (p : BivariateData) :
    polynomialValue (scale c p) = c • polynomialValue p := by simp [polynomialValue]

@[simp] theorem polynomialValue_dx (p : BivariateData) :
    polynomialValue (dx p) = MvPolynomial.pderiv 0 (polynomialValue p) := by
  simp only [polynomialValue, decode_dx,
    Polynomial.Bivariate.pderiv_zero_equivMvPolynomial]

@[simp] theorem polynomialValue_dy (p : BivariateData) :
    polynomialValue (dy p) = MvPolynomial.pderiv 1 (polynomialValue p) := by
  simp only [polynomialValue, decode_dy,
    Polynomial.Bivariate.pderiv_one_equivMvPolynomial]

@[simp] theorem FieldData.act_value (d : FieldData) (p : BivariateData) :
    polynomialValue (d.act p) = d.value (polynomialValue p) := by
  rw [Generic.derivation_apply_two]
  simp [FieldData.act]

@[simp] theorem FieldData.bracket_value (d e : FieldData) :
    (d.bracket e).value = ⁅d.value, e.value⁆ := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i <;> simp [FieldData.bracket, Derivation.commutator_apply]

@[simp] theorem FieldData.add_value (d e : FieldData) :
    (d.add e).value = d.value + e.value := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i <;> simp [FieldData.add]

@[simp] theorem FieldData.sub_value (d e : FieldData) :
    (d.sub e).value = d.value - e.value := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i <;> simp [FieldData.sub]

@[simp] theorem FieldData.scale_value (c : ℚ) (d : FieldData) :
    (FieldData.scale c d).value = c • d.value := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i <;> simp [FieldData.scale]

end
end Closure.PlanarPolynomial
