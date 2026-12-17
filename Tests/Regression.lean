module

public import Solution
meta import Closure.PlanarCertifiedDecision

/-!
# Regression tests for the planar solver

The four positive replay tests reduce the decoded payloads in Lean's kernel.
The negative controls change the data, the chosen axis or the original input.
The runtime tests call the total solver on finite inputs. They use the supplied
witness for the infinite example, so no enumeration up to that code is needed.
-/
@[expose] public section

namespace Stage38DRegression
open Closure
open Closure.PlanarPolynomial (FieldData BivariateData)
open Closure.PlanarC1 (Word)
open Closure.PlanarCertifiedDecision
open Closure.RationalInfinityInput (polynomialOfList)
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

def input : List FieldData :=
  [FieldData.ofCoefficients [[0,0,1],[],[-2]] [],
   FieldData.ofCoefficients [[0,0,1],[],[-3]] []]

def u : Word (Fin input.length) := .generator ⟨0,by decide +kernel⟩
def v : Word (Fin input.length) := .generator ⟨1,by decide +kernel⟩

def certificate : Closure.PlanarC1AlgebraicFiniteCheck.Data where
  x := 0
  y := 0
  d := 2
  e := 2
  k := 1
  l := 0
  inf := false
  defining := polynomialOfList [-2,0,1]
  lowerFirst := [(polynomialOfList [1],polynomialOfList [])]
  lowerSecond := []
  bracketSecond := false
  bracketBezout := ⟨polynomialOfList [-1/2,0,1/2],polynomialOfList [0,1/4]⟩
  resonance := .zero (polynomialOfList [])
    ⟨polynomialOfList [-1/2],polynomialOfList [0,-1/4]⟩


def xDir : FieldData := FieldData.ofCoefficients [[1]] []
def yDir : FieldData := FieldData.ofCoefficients [] [[1]]
def one : BivariateData := PlanarPolynomial.ofCoefficients [[1]]
def zero : BivariateData := PlanarPolynomial.ofCoefficients []
def minusY : BivariateData := PlanarPolynomial.ofCoefficients [[], [-1]]

def hermite : List FieldData := [FieldData.ofCoefficients [[], [0,1]] [[1]], xDir]
def hermiteD : Word (Fin hermite.length) := .generator ⟨0, by decide +kernel⟩
def hermiteZ : Word (Fin hermite.length) := .generator ⟨1, by decide +kernel⟩

def quadratic : List FieldData := [xDir, FieldData.ofCoefficients [[0,0,1]] []]
def quadD : Word (Fin quadratic.length) := .generator ⟨0, by decide +kernel⟩
def quadZ : Word (Fin quadratic.length) := .generator ⟨1, by decide +kernel⟩
def c2Factors : Fin 4 → BivariateData := ![one, PlanarPolynomial.ofCoefficients [[0,1]],
    PlanarPolynomial.ofCoefficients [[0,0,1]], PlanarPolynomial.ofCoefficients [[],[1]]]
def c2Input : List FieldData := List.ofFn (fun j : Fin 4 => ⟨c2Factors j, []⟩)
def c2Words (i : Fin 4) : Word (Fin c2Input.length) := .generator ⟨i.val, by
  simp [c2Input]⟩
def c2Pick : Fin 3 → Fin 4 := ![0,1,2]
def c4Input : List FieldData := [FieldData.ofCoefficients [[1]] [[1]],
  FieldData.ofCoefficients [[0,1]] [[],[1]],
  FieldData.ofCoefficients [[0,0,1]] [[],[],[1]],
  FieldData.ofCoefficients [[0,0,0,1]] [[],[],[],[1]]]
def c4Words (i : Fin 4) : Word (Fin c4Input.length) := .generator ⟨i.val, by
  simp [c4Input]⟩
def yPrimitive : PlanarPrimitiveCertificate.Evidence :=
  ⟨[], one, [], one, Closure.RationalInfinityInput.polynomialOfList [1],
    Closure.RationalInfinityInput.polynomialOfList [1]⟩

def c1Code : Certificate := makeC1 input u v certificate
def c2Code : Certificate := makeC2 c2Input c2Words xDir c2Factors c2Pick
def c3Code : Certificate := makeC3 hermite hermiteD hermiteZ 0 0
def c4Code : Certificate := makeC4 c4Input c4Words yDir yPrimitive

-- Symbolic decoding followed by small kernel reductions, not a huge code scan.
theorem c1_replay : replay input c1Code = true := by
  unfold c1Code
  rw [replay_makeC1]
  decide +kernel

theorem c2_replay : replay c2Input c2Code = true := by
  unfold c2Code
  rw [replay_makeC2]
  decide +kernel

theorem c3_replay : replay hermite c3Code = true := by
  unfold c3Code
  rw [replay_makeC3]
  decide +kernel

theorem c4_replay : replay c4Input c4Code = true := by
  unfold c4Code
  rw [replay_makeC4]
  decide +kernel

theorem c1_wrong_point : replay input (makeC1 input u v {certificate with x := 1}) = false := by
  rw [replay_makeC1]
  decide +kernel

theorem c2_wrong_triple : replay c2Input (makeC2 c2Input c2Words xDir c2Factors ![0,1,3]) = false := by
  rw [replay_makeC2]
  decide +kernel

theorem c3_wrong_axis : replay hermite (makeC3 hermite hermiteD hermiteZ 1 0) = false := by
  rw [replay_makeC3]
  decide +kernel

theorem c3_changed_input : replay quadratic c3Code = false := by
  change replay quadratic (makeC3 quadratic quadD quadZ 0 0) = false
  rw [replay_makeC3]
  decide +kernel

theorem c4_wrong_primitive : replay c4Input (makeC4 c4Input c4Words yDir
    ⟨[], [], [], [], polynomialOfList [1], polynomialOfList [1]⟩) = false := by
  rw [replay_makeC4]
  decide +kernel

theorem hermite_recovered : solveWithHint hermite c3Code = .infinite c3Code := by
  simp [solveWithHint,c3_replay]

theorem hermite_recovered_sound :
    ¬ FiniteDimensional ℚ (Closure.PlanarPolynomialClosure.generated hermite) :=
  replay_sound hermite c3Code (solveWithHint_checked hermite c3Code c3Code hermite_recovered)

theorem hermite_recovered_complex :
    ¬ FiniteDimensional ℂ
      (LieSubalgebra.lieSpan ℂ Plane.PlaneDerivation
        (Set.range (Plane.C1.FiniteStage.complexFamily hermite))) :=
  replay_sound_complex hermite c3Code c3_replay

theorem hermite_payload_recovered : ∃ d, decodePayload hermite.length c3Code = some d :=
  replay_decodes hermite c3Code c3_replay

def assertDimension (label : String) (ds : List FieldData) (expected : ℕ) : IO Unit := do
  match solveWithCertificate ds with
  | .finite bs =>
      if bs.length = expected then IO.println s!"{label}: CERTIFIED SOLVER PASS dimension {expected}"
      else throw (IO.userError s!"{label}: incorrect dimension {bs.length}")
  | _ => throw (IO.userError s!"{label}: expected a finite result")

def assertHermite : IO Unit := do
  match solveWithHint hermite c3Code with
  | .infinite c =>
      if c ≠ c3Code then throw (IO.userError "certificate changed")
      if !(replay hermite c) then throw (IO.userError "returned code rejected")
      if replay quadratic c then throw (IO.userError "finite changed input accepted")
      match decodePayload hermite.length c with
      | none => throw (IO.userError "certificate payload not decodable")
      | some d => IO.println s!"CERTIFICATE_PAYLOAD: {repr d}"
      IO.println ("CERTIFICATE_JSON: " ++ certificateBundleJson hermite c)
      IO.println "Hermite: CERTIFIED HINT PASS"
  | _ => throw (IO.userError "expected an infinite result with certificate")

#eval assertDimension "empty" [] 0
#eval assertDimension "quadratic" quadratic 3
#eval assertHermite

-- Rejected hints must not suppress the normal finite solver.
#eval do
  match solveWithHint quadratic c3Code with
  | .finite bs =>
      if bs.length = 3 then IO.println "invalid hint fallback: PASS"
      else throw (IO.userError "wrong fallback dimension")
  | _ => throw (IO.userError "invalid hint altered verdict")

end Stage38DRegression

-- Public statements
#print axioms PlanarLie.input_covers_plane
#print axioms PlanarLie.solve_total
#print axioms PlanarLie.finite_iff
#print axioms PlanarLie.finite_basis
#print axioms PlanarLie.infinite_iff
#print axioms PlanarLie.returned_certificate_checks
#print axioms PlanarLie.replay_sound
#print axioms PlanarLie.complex_finite_iff

-- Solver API
#print axioms Closure.PlanarCertifiedDecision.replay_valid
#print axioms Closure.PlanarCertifiedDecision.replay_sound
#print axioms Closure.PlanarCertifiedDecision.replay_sound_complex
#print axioms Closure.PlanarCertifiedDecision.certificateAt_spec
#print axioms Closure.PlanarCertifiedDecision.certificateAt_sound
#print axioms Closure.PlanarCertifiedDecision.certificateAt_complete
#print axioms Closure.PlanarCertifiedDecision.decode_encodePayload
#print axioms Closure.PlanarCertifiedDecision.replay_makeC1
#print axioms Closure.PlanarCertifiedDecision.replay_makeC2
#print axioms Closure.PlanarCertifiedDecision.replay_makeC3
#print axioms Closure.PlanarCertifiedDecision.replay_makeC4
#print axioms Closure.PlanarCertifiedDecision.replay_decodes
#print axioms Closure.PlanarCertifiedDecision.round_finite_closed
#print axioms Closure.PlanarCertifiedDecision.round_infinite_checked
#print axioms Closure.PlanarCertifiedDecision.eventually_decisive
#print axioms Closure.PlanarCertifiedDecision.solve_decisive
#print axioms Closure.PlanarCertifiedDecision.solve_not_pending
#print axioms Closure.PlanarCertifiedDecision.solve_certificate_checked
#print axioms Closure.PlanarCertifiedDecision.solve_certificate_at_budget
#print axioms Closure.PlanarCertifiedDecision.solve_certificate_valid
#print axioms Closure.PlanarCertifiedDecision.solve_certificate_decodes
#print axioms Closure.PlanarCertifiedDecision.solve_finite_basis
#print axioms Closure.PlanarCertifiedDecision.solve_infinite_iff
#print axioms Closure.PlanarCertifiedDecision.solve_finite_iff
#print axioms Closure.PlanarCertifiedDecision.solve_complex_infinite_iff
#print axioms Closure.PlanarCertifiedDecision.solve_complex_finite_iff
#print axioms Closure.PlanarCertifiedDecision.agrees_infinite
#print axioms Closure.PlanarCertifiedDecision.solveWithHint_checked
#print axioms Closure.PlanarCertifiedDecision.solveWithHint_not_pending
#print axioms Closure.PlanarCertifiedDecision.solveWithHint_finite_basis
#print axioms Closure.PlanarCertifiedDecision.replay
#print axioms Closure.PlanarCertifiedDecision.certificateAt
#print axioms Closure.PlanarCertifiedDecision.encodePayload
#print axioms Closure.PlanarCertifiedDecision.decodePayload
#print axioms Closure.PlanarCertifiedDecision.makeC1
#print axioms Closure.PlanarCertifiedDecision.makeC2
#print axioms Closure.PlanarCertifiedDecision.makeC3
#print axioms Closure.PlanarCertifiedDecision.makeC4
#print axioms Closure.PlanarCertifiedDecision.round
#print axioms Closure.PlanarCertifiedDecision.firstBudget
#print axioms Closure.PlanarCertifiedDecision.solveWithCertificate
#print axioms Closure.PlanarCertifiedDecision.solveWithHint
#print axioms Closure.PlanarCertifiedDecision.certificateJson
#print axioms Closure.PlanarCertifiedDecision.certificateBundleJson

-- Regression theorems
#print axioms Stage38DRegression.c1_replay
#print axioms Stage38DRegression.c2_replay
#print axioms Stage38DRegression.c3_replay
#print axioms Stage38DRegression.c4_replay
#print axioms Stage38DRegression.c1_wrong_point
#print axioms Stage38DRegression.c2_wrong_triple
#print axioms Stage38DRegression.c3_wrong_axis
#print axioms Stage38DRegression.c3_changed_input
#print axioms Stage38DRegression.c4_wrong_primitive
#print axioms Stage38DRegression.hermite_recovered
#print axioms Stage38DRegression.hermite_recovered_sound
#print axioms Stage38DRegression.hermite_recovered_complex
#print axioms Stage38DRegression.hermite_payload_recovered
