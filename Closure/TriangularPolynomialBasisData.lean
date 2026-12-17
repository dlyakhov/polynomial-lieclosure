module

public import Closure.GreedyIndependentBasis
public import Closure.TriangularFieldIndependence

@[expose] public section

/-!
# Executable independent bases and exact dimensions for triangular input

The Stage 24 result is refined by selecting an independent sublist of its
actual polynomial field generators. Selection examines the list from right
to left and preserves the relative order of the retained entries. The exact
dimension is the length of the returned independent basis, including zero
for the empty basis. An infinite result retains the original witness.
-/

namespace Closure.TriangularPolynomialBasis

open Polynomial
open Closure.TriangularPolynomialSolver (FieldData CoefficientField)
open Closure.RationalInfinityInput (polynomialOfList)

/-- Remove all linear dependencies from a finite list of actual field data. -/
def basisList (ds : List FieldData) : List FieldData :=
  GreedyBasis.select TriangularFieldIndependence.independent ds

/-- A finite answer includes an independent basis and its exact dimension. -/
inductive Result where
  | finiteBasis (basis : List FieldData) (dimension : ℕ)
  | infiniteOrbit (witness : ℚ[X])

/-- Refine the complete Stage 24 closure computation by exact basis selection. -/
def check (p a b : ℚ[X]) (fs : List ℚ[X]) : Result :=
  match TriangularPolynomialSolver.check p a b fs with
  | .finiteSpan ds =>
      let bs := basisList ds
      .finiteBasis bs bs.length
  | .infiniteOrbit f => .infiniteOrbit f

/-- `some d` means finite closure of exact dimension `d`; `none` means infinite. -/
def exactDimension (p a b : ℚ[X]) (fs : List ℚ[X]) : Option ℕ :=
  match check p a b fs with
  | .finiteBasis _ d => some d
  | .infiniteOrbit _ => none

/-- Printable exact rational coefficient data for the two outcomes. -/
inductive CoefficientResult where
  | finiteBasis (basis : List CoefficientField) (dimension : ℕ)
  | infiniteOrbit (witness : List ℚ)
  deriving Repr, BEq

def Result.toCoefficients : Result → CoefficientResult
  | .finiteBasis ds d => .finiteBasis (ds.map FieldData.toCoefficients) d
  | .infiniteOrbit f => .infiniteOrbit (TriangularPolynomialSolver.coefficients f)

def CoefficientResult.decode : CoefficientResult → Result
  | .finiteBasis ds d => .finiteBasis (ds.map CoefficientField.decode) d
  | .infiniteOrbit cs => .infiniteOrbit (polynomialOfList cs)

/-- Direct input and output as finite lists of exact rational coefficients. -/
def checkCoefficients (p a b : List ℚ) (fs : List (List ℚ)) : CoefficientResult :=
  (check (polynomialOfList p) (polynomialOfList a) (polynomialOfList b)
    (fs.map polynomialOfList)).toCoefficients

@[simp] theorem Result.decode_toCoefficients (r : Result) :
    r.toCoefficients.decode = r := by
  cases r with
  | finiteBasis ds d =>
      simp [Result.toCoefficients, CoefficientResult.decode, List.map_map, Function.comp_def]
  | infiniteOrbit f =>
      simp [Result.toCoefficients, CoefficientResult.decode]

/-- Printing preserves both the full basis and the exact returned dimension. -/
theorem checkCoefficients_correct (p a b : List ℚ) (fs : List (List ℚ)) :
    (checkCoefficients p a b fs).decode =
      check (polynomialOfList p) (polynomialOfList a) (polynomialOfList b)
        (fs.map polynomialOfList) :=
  Result.decode_toCoefficients _

end Closure.TriangularPolynomialBasis
