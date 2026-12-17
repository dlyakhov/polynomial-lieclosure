module

public import Closure.PlanarC1AlgebraicFiniteCheck
public import Closure.PlanarC1AlgebraicEncoding
public import Closure.PlanarFiniteCodeSearch

@[expose] public section

/-! Complete natural-number enumeration of the finite algebraic C1 format.
The codes contain rational/integer coefficient lists and finite words only. -/
namespace Closure.PlanarC1AlgebraicCodeSearch
open Closure.PlanarPolynomial (FieldData)
open Closure.PlanarC1 (Word)
open Closure.PlanarUnifiedCertificate (Valid)
open Closure.PlanarFiniteCodeSearch (Code encodeWord decodeWord)
open Closure.PlanarC1AlgebraicEncoding
open Closure.PlanarC1AlgebraicFiniteCheck (Data)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option Elab.async false

abbrev PolynomialCode := List ℚ
abbrev LowerCode := List (PolynomialCode × PolynomialCode)

def encodeLower (v : List (Polynomial ℚ × Polynomial ℚ)) : LowerCode :=
  v.map fun p => (TriangularPolynomialSolver.coefficients p.1,
    TriangularPolynomialSolver.coefficients p.2)

def decodeLower (v : LowerCode) : List (Polynomial ℚ × Polynomial ℚ) :=
  v.map fun p => (RationalInfinityInput.polynomialOfList p.1,
    RationalInfinityInput.polynomialOfList p.2)

@[simp] theorem decode_encodeLower (v : List (Polynomial ℚ × Polynomial ℚ)) :
    decodeLower (encodeLower v) = v := by
  simp [encodeLower,decodeLower,List.map_map,Function.comp_def]

abbrev DataCode := (ℚ × ℚ) × (ℕ × ℕ) × (ℕ × ℕ) × (Bool × Bool) ×
  PolynomialCode × LowerCode × LowerCode × BezoutCode × ResonanceCode

def encodeData (v : Data) : DataCode :=
  ((v.x,v.y),(v.d,v.e),(v.k,v.l),(v.inf,v.bracketSecond),
    TriangularPolynomialSolver.coefficients v.defining,
    encodeLower v.lowerFirst,encodeLower v.lowerSecond,
    encodeBezout v.bracketBezout,encodeResonance v.resonance)

def decodeData : DataCode → Data
  | (p,de,kl,flags,f,low1,low2,b,r) => {
      x := p.1, y := p.2, d := de.1, e := de.2, k := kl.1, l := kl.2,
      inf := flags.1, bracketSecond := flags.2,
      defining := RationalInfinityInput.polynomialOfList f,
      lowerFirst := decodeLower low1, lowerSecond := decodeLower low2,
      bracketBezout := decodeBezout b, resonance := decodeResonance r }

@[simp] theorem decode_encodeData (v : Data) : decodeData (encodeData v) = v := by
  cases v
  simp [decodeData,encodeData]

abbrev CertificateCode (m : ℕ) := Code (Fin m) × Code (Fin m) × DataCode

def c1At (ds : List FieldData) (n : ℕ) : Bool :=
  match Encodable.decode (α := CertificateCode ds.length) n with
  | none => false
  | some (uc,vc,q) =>
      match decodeWord uc with
      | none => false
      | some u =>
          match decodeWord vc with
          | none => false
          | some v => PlanarC1AlgebraicFiniteCheck.check ds u v (decodeData q)

theorem c1At_sound (ds : List FieldData) (n : ℕ) (h : c1At ds n = true) :
    Valid ds .c1 := by
  cases he : Encodable.decode (α := CertificateCode ds.length) n with
  | none => simp [c1At,he] at h
  | some q =>
      rcases q with ⟨uc,vc,q⟩
      cases hu : decodeWord uc with
      | none => simp [c1At,he,hu] at h
      | some u =>
          cases hv : decodeWord vc with
          | none => simp [c1At,he,hu,hv] at h
          | some v =>
              exact PlanarC1AlgebraicFiniteCheck.check_sound ds u v (decodeData q)
                (by simpa [c1At,he,hu,hv] using h)

theorem c1At_complete (ds : List FieldData)
    (h : ∃ (u v : Word (Fin ds.length)) (q : Data),
      PlanarC1AlgebraicFiniteCheck.check ds u v q = true) :
    ∃ n, c1At ds n = true := by
  obtain ⟨u,v,q,hq⟩ := h
  let code : CertificateCode ds.length := (encodeWord u,encodeWord v,encodeData q)
  exact ⟨Encodable.encode code,by simpa [c1At,code] using hq⟩

theorem exists_c1At_iff (ds : List FieldData) :
    (∃ n, c1At ds n = true) ↔
      ∃ (u v : Word (Fin ds.length)) (q : Data),
        PlanarC1AlgebraicFiniteCheck.check ds u v q = true := by
  constructor
  · rintro ⟨n,h⟩
    cases he : Encodable.decode (α := CertificateCode ds.length) n with
    | none => simp [c1At,he] at h
    | some q =>
        rcases q with ⟨uc,vc,q⟩
        cases hu : decodeWord uc with
        | none => simp [c1At,he,hu] at h
        | some u =>
            cases hv : decodeWord vc with
            | none => simp [c1At,he,hu,hv] at h
            | some v => exact ⟨u,v,decodeData q,by simpa [c1At,he,hu,hv] using h⟩
  · exact c1At_complete ds

end Closure.PlanarC1AlgebraicCodeSearch
