module

public import Closure.PlanarPrimitiveCertificate
public import Closure.PlanarPolynomialClosure
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Logic.Equiv.List

@[expose] public section

/-!
# Computable codes for polynomial directions and primitive evidence

Only finite lists of rational coefficients are encoded. No computability
instance for abstract polynomial rings is used. Every raw direction and
certificate has an exact serialized representative and hence a natural code.
-/

namespace Closure.PlanarDirectionEncoding

open Closure.PlanarPolynomial (FieldData)
open Closure.PlanarPolynomialClosure (CoefficientField encodeField)
open Closure.PlanarPrimitiveCertificate (Evidence)

abbrev BivariateCoefficients := List (List ℚ)

/-- Serializable evidence for two univariate elimination identities. -/
structure EvidenceData where
  ax : BivariateCoefficients
  bx : BivariateCoefficients
  ay : BivariateCoefficients
  byCoeff : BivariateCoefficients
  rx : List ℚ
  sy : List ℚ
  deriving Repr, BEq

/-- A completely serializable direction together with its primitive evidence. -/
structure CandidateData where
  direction : CoefficientField
  evidence : EvidenceData
  deriving Repr, BEq

/-- The raw polynomial data obtained by decoding one candidate. -/
structure Candidate where
  direction : FieldData
  evidence : Evidence

instance coefficientFieldEncodable : Encodable CoefficientField :=
  Encodable.ofEquiv (BivariateCoefficients × BivariateCoefficients)
    { toFun := fun d => (d.p,d.q)
      invFun := fun p => ⟨p.1,p.2⟩
      left_inv := by intro d; cases d; rfl
      right_inv := by intro p; cases p; rfl }

instance evidenceDataEncodable : Encodable EvidenceData :=
  Encodable.ofEquiv (BivariateCoefficients × BivariateCoefficients ×
    BivariateCoefficients × BivariateCoefficients × List ℚ × List ℚ)
    { toFun := fun e => (e.ax,e.bx,e.ay,e.byCoeff,e.rx,e.sy)
      invFun := fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2⟩
      left_inv := by intro e; cases e; rfl
      right_inv := by rintro ⟨ax,bx,ay,byCoeff,rx,sy⟩; rfl }

instance candidateDataEncodable : Encodable CandidateData :=
  Encodable.ofEquiv (CoefficientField × EvidenceData)
    { toFun := fun c => (c.direction,c.evidence)
      invFun := fun p => ⟨p.1,p.2⟩
      left_inv := by intro c; cases c; rfl
      right_inv := by intro p; cases p; rfl }

/-- Decode each finite coefficient row using the executable polynomial constructor. -/
def EvidenceData.decode (e : EvidenceData) : Evidence :=
  ⟨PlanarPolynomial.ofCoefficients e.ax, PlanarPolynomial.ofCoefficients e.bx,
    PlanarPolynomial.ofCoefficients e.ay, PlanarPolynomial.ofCoefficients e.byCoeff,
    RationalInfinityInput.polynomialOfList e.rx, RationalInfinityInput.polynomialOfList e.sy⟩

/-- Serialize existing raw polynomial evidence without changing its values. -/
def encodeEvidence (e : Evidence) : EvidenceData :=
  ⟨e.ax.map TriangularPolynomialSolver.coefficients,
    e.bx.map TriangularPolynomialSolver.coefficients,
    e.ay.map TriangularPolynomialSolver.coefficients,
    e.byCoeff.map TriangularPolynomialSolver.coefficients,
    TriangularPolynomialSolver.coefficients e.rx,
    TriangularPolynomialSolver.coefficients e.sy⟩

def CandidateData.decode (c : CandidateData) : Candidate :=
  ⟨c.direction.decode,c.evidence.decode⟩

def encodeCandidate (v : FieldData) (e : Evidence) : CandidateData :=
  ⟨encodeField v,encodeEvidence e⟩

/-- Decode a natural index; gaps in the encoding are explicitly skipped. -/
def candidateAt (n : ℕ) : Option Candidate :=
  (Encodable.decode (α := CandidateData) n).map CandidateData.decode

@[simp] theorem decode_encodeEvidence (e : Evidence) : (encodeEvidence e).decode = e := by
  cases e
  simp [encodeEvidence,EvidenceData.decode,PlanarPolynomial.ofCoefficients,
    List.map_map,Function.comp_def]

@[simp] theorem decode_encodeCandidate (v : FieldData) (e : Evidence) :
    (encodeCandidate v e).decode = ⟨v,e⟩ := by
  simp [encodeCandidate,CandidateData.decode]

theorem EvidenceData.decode_surjective : Function.Surjective EvidenceData.decode :=
  fun e => ⟨encodeEvidence e,decode_encodeEvidence e⟩

theorem CandidateData.decode_surjective : Function.Surjective CandidateData.decode := by
  intro c
  exact ⟨encodeCandidate c.direction c.evidence,decode_encodeCandidate _ _⟩

/-- Every concrete raw direction/certificate pair occurs at its explicit code. -/
@[simp] theorem candidateAt_encodeCandidate (v : FieldData) (e : Evidence) :
    candidateAt (Encodable.encode (encodeCandidate v e)) = some ⟨v,e⟩ := by
  simp [candidateAt]

/-- Finite coefficient enumeration covers every raw polynomial certificate. -/
theorem candidateAt_surjective (c : Candidate) : ∃ n, candidateAt n = some c :=
  ⟨Encodable.encode (encodeCandidate c.direction c.evidence),candidateAt_encodeCandidate _ _⟩

end Closure.PlanarDirectionEncoding
