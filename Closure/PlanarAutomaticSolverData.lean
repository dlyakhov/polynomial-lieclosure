module

public import Closure.PlanarAutomaticModel
public import Closure.PlanarTransverseTest
public import Closure.PlanarCoordinateSwap

@[expose] public section

/-!
# Executable automatic dispatch for arbitrary planar polynomial input

Recognized structural branches can decide without saturation fuel. Both
coordinate orientations are tried automatically. Remaining input uses the
general finite-stage search, whose unresolved output is explicitly distinct
from either certified answer.
-/

namespace Closure.PlanarAutomaticSolver

open Closure.PlanarPolynomial (FieldData swapField)
open Closure.PlanarPolynomialClosure (CoefficientField encodeField)

/-- Both conclusive outcomes and an explicitly unfinished finite search. -/
inductive Result where
  | finiteBasis (basis : List FieldData) (dimension : ℕ)
  | infiniteOrbit (operator witness : FieldData)
  | infiniteTransverse (swapped : Bool) (witnesses : List FieldData)
  | unresolved (basis : List FieldData) (dimensionLowerBound : ℕ)

/-- Bring a result obtained after exchanging the axes back to the input coordinates. -/
def Result.swap : Result → Result
  | .finiteBasis bs d => .finiteBasis (bs.map swapField) d
  | .infiniteOrbit x z => .infiniteOrbit (swapField x) (swapField z)
  | .infiniteTransverse s bs => .infiniteTransverse (!s) (bs.map swapField)
  | .unresolved bs d => .unresolved (bs.map swapField) d

/-- First try an exact scalar model, then the transverse quotient obstruction. -/
def tryDirect (ds : List FieldData) : Option Result :=
  match PlanarAutomaticModel.check ds with
  | some (.finiteBasis bs d) => some (.finiteBasis bs d)
  | some (.infiniteOrbit x z) => some (.infiniteOrbit x z)
  | none => (PlanarTransverseTest.detect ds).map (fun ws => .infiniteTransverse false ws)

/-- Automatic structural discovery in either coordinate orientation. -/
def tryStructure (ds : List FieldData) : Option Result :=
  match tryDirect ds with
  | some r => some r
  | none => (tryDirect (ds.map swapField)).map Result.swap

/-- The public raw solver. Fuel bounds only the remaining ordinary closure search. -/
def check (ds : List FieldData) (fuel : ℕ) : Result :=
  match tryStructure ds with
  | some r => r
  | none =>
      match PlanarPolynomialClosure.check ds fuel with
      | .closed bs => .finiteBasis bs bs.length
      | .pending bs => .unresolved bs bs.length

/-- Exact, printable input-coordinate fields for every result variant. -/
inductive CoefficientResult where
  | finiteBasis (basis : List CoefficientField) (dimension : ℕ)
  | infiniteOrbit (operator witness : CoefficientField)
  | infiniteTransverse (swapped : Bool) (witnesses : List CoefficientField)
  | unresolved (basis : List CoefficientField) (dimensionLowerBound : ℕ)
  deriving Repr, BEq

def Result.toCoefficients : Result → CoefficientResult
  | .finiteBasis bs d => .finiteBasis (bs.map encodeField) d
  | .infiniteOrbit x z => .infiniteOrbit (encodeField x) (encodeField z)
  | .infiniteTransverse s bs => .infiniteTransverse s (bs.map encodeField)
  | .unresolved bs d => .unresolved (bs.map encodeField) d

def CoefficientResult.decode : CoefficientResult → Result
  | .finiteBasis bs d => .finiteBasis (bs.map CoefficientField.decode) d
  | .infiniteOrbit x z => .infiniteOrbit x.decode z.decode
  | .infiniteTransverse s bs => .infiniteTransverse s (bs.map CoefficientField.decode)
  | .unresolved bs d => .unresolved (bs.map CoefficientField.decode) d

def checkCoefficients (ds : List CoefficientField) (fuel : ℕ) : CoefficientResult :=
  (check (ds.map CoefficientField.decode) fuel).toCoefficients

@[simp] theorem Result.decode_toCoefficients (r : Result) : r.toCoefficients.decode = r := by
  cases r <;> simp [Result.toCoefficients, CoefficientResult.decode,
    List.map_map, Function.comp_def]

theorem checkCoefficients_correct (ds : List CoefficientField) (fuel : ℕ) :
    (checkCoefficients ds fuel).decode = check (ds.map CoefficientField.decode) fuel :=
  Result.decode_toCoefficients _

noncomputable section

/-- The complete positive contract, in the original input coordinates. -/
def FiniteBasis (ds bs : List FieldData) (d : ℕ) : Prop :=
  LinearIndependent ℚ (GreedyBasis.family FieldData.value bs) ∧
    GreedyBasis.listSpan (k := ℚ) FieldData.value bs =
      (PlanarPolynomialClosure.generated ds).toSubmodule ∧
    FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) ∧
    Module.finrank ℚ (PlanarPolynomialClosure.generated ds) = d ∧ d = bs.length

/-- Concrete actual members with a linearly independent infinite adjoint orbit. -/
def InfiniteOrbit (ds : List FieldData) (x z : FieldData) : Prop :=
  ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) ∧
    x.value ∈ PlanarPolynomialClosure.generated ds ∧
    z.value ∈ PlanarPolynomialClosure.generated ds ∧ z.value ≠ 0 ∧
    LinearIndependent ℚ (fun n : ℕ =>
      (fun D : Generic.PolyDer ℚ => ⁅x.value, D⁆)^[n] z.value)

/-- The coordinate orientation used by a transverse certificate. -/
def oriented (s : Bool) (D : Generic.PolyDer ℚ) : Generic.PolyDer ℚ :=
  if s then PlanarPolynomial.swapEquiv D else D

/-- A transverse certificate records normalization, independent projections,
actual witness membership, and infinite dimensionality of the entire input. -/
def InfiniteTransverse (ds : List FieldData) (s : Bool) (ws : List FieldData) : Prop :=
  ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) ∧
    (∀ d ∈ ds, PlanarTransverseTest.Projectable (oriented s d.value)) ∧
    3 < ws.length ∧
    LinearIndependent ℚ (GreedyBasis.family
      (fun d : FieldData => PlanarTransverseTest.project (oriented s d.value)) ws) ∧
    (∀ w ∈ ws, w.value ∈ PlanarPolynomialClosure.generated ds)

/-- Structural discovery produces only conclusive, certified answers. -/
def ConclusiveSound (ds : List FieldData) : Result → Prop
  | .finiteBasis bs d => FiniteBasis ds bs d
  | .infiniteOrbit x z => InfiniteOrbit ds x z
  | .infiniteTransverse s ws => InfiniteTransverse ds s ws
  | .unresolved _ _ => False

end
end Closure.PlanarAutomaticSolver
