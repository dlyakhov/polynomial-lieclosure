module

public import Closure.PolynomialOrbitSolver

@[expose] public section

/-!
# Executable input and output for triangular polynomial families

The triple `(p,a,b)` denotes `p(x) ∂x + (a(x)y+b(x)) ∂y`.
The finite answer includes the distinguished input field itself, followed by
the vertical generators returned by the scalar solver. A negative answer
stores the polynomial coefficient of an explicit vertical witness.

The coefficient-list interface is a proved, lossless serialization of this
same answer, not a separate decision procedure. Coefficients are ordered from
constant term upwards; the zero polynomial is printed as `[0]`.
-/

namespace Closure.TriangularPolynomialSolver

open Polynomial
open Closure.RationalInfinityInput (polynomialOfList)

/-- Executable coefficients of a triangular polynomial vector field. -/
structure FieldData where
  p : ℚ[X]
  a : ℚ[X]
  b : ℚ[X]

/-- Coefficient data for the vertical field `f(x) ∂y`. -/
def verticalData (f : ℚ[X]) : FieldData :=
  ⟨ExecutablePolynomial.zero, ExecutablePolynomial.zero, f⟩

/-- The two mathematically meaningful outcomes for this entire input class. -/
inductive Result where
  | finiteSpan (generators : List FieldData)
  | infiniteOrbit (witness : ℚ[X])

/-- The complete executable solver on triangular polynomial input data. -/
def check (p a b : ℚ[X]) (fs : List ℚ[X]) : Result :=
  match PolynomialOrbitSolver.check p a fs with
  | .finiteSpan gs => .finiteSpan (⟨p, a, b⟩ :: gs.map verticalData)
  | .infiniteOrbit f => .infiniteOrbit f

/-- Public descriptive alias for the same solver. -/
def checkTriangular (p a b : ℚ[X]) (fs : List ℚ[X]) : Result := check p a b fs

/-- The Boolean decision extracted from the same certified output. -/
def finiteDecision (p a b : ℚ[X]) (fs : List ℚ[X]) : Bool :=
  match check p a b fs with
  | .finiteSpan _ => true
  | .infiniteOrbit _ => false

/-- The inhomogeneous coefficient changes the field, but not this decision. -/
theorem finiteDecision_independent_b (p a b c : ℚ[X]) (fs : List ℚ[X]) :
    finiteDecision p a b fs = finiteDecision p a c fs := by
  unfold finiteDecision check
  cases PolynomialOrbitSolver.check p a fs <;> rfl

/-- Dense rational coefficients in increasing exponent order. -/
def coefficients (f : ℚ[X]) : List ℚ :=
  (List.range (f.natDegree + 1)).map f.coeff

/-- The printable data for one triangular vector field. -/
structure CoefficientField where
  p : List ℚ
  a : List ℚ
  b : List ℚ
  deriving Repr, BEq

/-- A printable answer; an infinite witness `f` denotes `f(x) ∂y`. -/
inductive CoefficientResult where
  | finiteSpan (generators : List CoefficientField)
  | infiniteOrbit (witness : List ℚ)
  deriving Repr, BEq

def FieldData.toCoefficients (d : FieldData) : CoefficientField :=
  ⟨coefficients d.p, coefficients d.a, coefficients d.b⟩

def CoefficientField.decode (d : CoefficientField) : FieldData :=
  ⟨polynomialOfList d.p, polynomialOfList d.a, polynomialOfList d.b⟩

def Result.toCoefficients : Result → CoefficientResult
  | .finiteSpan ds => .finiteSpan (ds.map FieldData.toCoefficients)
  | .infiniteOrbit f => .infiniteOrbit (coefficients f)

def CoefficientResult.decode : CoefficientResult → Result
  | .finiteSpan ds => .finiteSpan (ds.map CoefficientField.decode)
  | .infiniteOrbit cs => .infiniteOrbit (polynomialOfList cs)

/-- Direct runnable interface using only lists of exact rational numbers. -/
def checkCoefficients (p a b : List ℚ) (fs : List (List ℚ)) : CoefficientResult :=
  (check (polynomialOfList p) (polynomialOfList a) (polynomialOfList b)
    (fs.map polynomialOfList)).toCoefficients

/-- Printing and re-reading a polynomial preserves every coefficient. -/
@[simp] theorem polynomialOfList_coefficients (f : ℚ[X]) :
    polynomialOfList (coefficients f) = f := by
  change ExecutablePolynomial.ofCoeff (f.natDegree + 1) f.coeff = f
  ext i
  rw [ExecutablePolynomial.coeff_ofCoeff]
  split_ifs with hi
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

@[simp] theorem FieldData.decode_toCoefficients (d : FieldData) :
    d.toCoefficients.decode = d := by
  cases d
  simp [FieldData.toCoefficients, CoefficientField.decode]

@[simp] theorem Result.decode_toCoefficients (r : Result) :
    r.toCoefficients.decode = r := by
  cases r with
  | finiteSpan ds =>
      simp [Result.toCoefficients, CoefficientResult.decode, List.map_map, Function.comp_def]
  | infiniteOrbit f =>
      simp [Result.toCoefficients, CoefficientResult.decode]

/-- The printable interface returns exactly the certified solver result. -/
theorem checkCoefficients_correct (p a b : List ℚ) (fs : List (List ℚ)) :
    (checkCoefficients p a b fs).decode =
      check (polynomialOfList p) (polynomialOfList a) (polynomialOfList b)
        (fs.map polynomialOfList) := by
  exact Result.decode_toCoefficients _

end Closure.TriangularPolynomialSolver
