module

public import Closure.PlanarFiniteCertificateCompleteness
public import Closure.PlanarDirectionEncoding
public import Closure.PlanarFairSearch

@[expose] public section

/-! Stage38C: an explicit finite syntax enumeration for C2/C4. No encoding
of abstract derivations, real/complex numbers or proof terms is needed. -/
namespace Closure.PlanarFiniteCodeSearch
open Closure.PlanarPolynomial (FieldData BivariateData)
open Closure.PlanarPolynomialClosure (CoefficientField encodeField)
open Closure.PlanarDirectionEncoding (EvidenceData encodeEvidence BivariateCoefficients)
open Closure.PlanarPrimitiveCertificate (Evidence)
open Closure.PlanarC1 (Word)
open Closure.PlanarUnifiedCertificate (Valid Kind c2Check c4Check)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option Elab.async false

/-- Postfix syntax: generator, binary bracket/add, scalar multiplication. -/
abbrev Token (ι : Type*) := Sum ι (Sum Bool ℚ)
abbrev Code (ι : Type*) := List (Token ι)

def encodeWord : Word ι → Code ι
  | .generator i => [.inl i]
  | .bracket u v => encodeWord u ++ encodeWord v ++ [.inr (.inl true)]
  | .add u v => encodeWord u ++ encodeWord v ++ [.inr (.inl false)]
  | .scale q u => encodeWord u ++ [.inr (.inr q)]

def parseStack : Code ι → List (Word ι) → Option (List (Word ι))
  | [], st => some st
  | .inl i :: ts, st => parseStack ts (.generator i :: st)
  | .inr (.inl b) :: ts, v :: u :: st =>
      parseStack ts ((if b then .bracket u v else .add u v) :: st)
  | .inr (.inr q) :: ts, u :: st => parseStack ts (.scale q u :: st)
  | _, _ => none

def decodeWord (ts : Code ι) : Option (Word ι) :=
  match parseStack ts [] with
  | some [w] => some w
  | _ => none

theorem parseStack_encodeWord (w : Word ι) (tail : Code ι) (st : List (Word ι)) :
    parseStack (encodeWord w ++ tail) st = parseStack tail (w :: st) := by
  induction w generalizing tail st with
  | generator i => rfl
  | bracket u v hu hv =>
      simp only [encodeWord,List.append_assoc]
      rw [hu,hv]
      rfl
  | add u v hu hv =>
      simp only [encodeWord,List.append_assoc]
      rw [hu,hv]
      rfl
  | scale q u hu =>
      simp only [encodeWord,List.append_assoc]
      rw [hu]
      rfl

@[simp] theorem decode_encodeWord (w : Word ι) : decodeWord (encodeWord w) = some w := by
  have h := parseStack_encodeWord w [] []
  simp only [List.append_nil,parseStack] at h
  simp [decodeWord,h]

/-- Use tuples of finite raw data so that standard `Encodable` instances
cover the candidates. The existing primitive-evidence encoding is reused. -/
abbrev Four (T : Type*) := T × T × T × T
abbrev Three (T : Type*) := T × T × T

def packFour (f : Fin 4 → T) : Four T := (f 0,f 1,f 2,f 3)
def unpackFour (a : Four T) : Fin 4 → T := ![a.1,a.2.1,a.2.2.1,a.2.2.2]
def packThree (f : Fin 3 → T) : Three T := (f 0,f 1,f 2)
def unpackThree (a : Three T) : Fin 3 → T := ![a.1,a.2.1,a.2.2]
@[simp] theorem unpack_packFour (f : Fin 4 → T) : unpackFour (packFour f) = f := by
  funext i; fin_cases i <;> rfl
@[simp] theorem unpack_packThree (f : Fin 3 → T) : unpackThree (packThree f) = f := by
  funext i; fin_cases i <;> rfl

def encodeWords (ws : Fin 4 → Word ι) : Four (Code ι) := packFour (encodeWord ∘ ws)
def decodeWords (ws : Four (Code ι)) : Option (Fin 4 → Word ι) := do
  let w0 ← decodeWord ws.1
  let w1 ← decodeWord ws.2.1
  let w2 ← decodeWord ws.2.2.1
  let w3 ← decodeWord ws.2.2.2
  return ![w0,w1,w2,w3]
@[simp] theorem decode_encodeWords (ws : Fin 4 → Word ι) :
    decodeWords (encodeWords ws) = some ws := by
  have he : (![ws 0,ws 1,ws 2,ws 3] : Fin 4 → Word ι) = ws := unpack_packFour ws
  simp [decodeWords,encodeWords,packFour,Function.comp_def,he]

def encodePolynomial (p : BivariateData) : BivariateCoefficients :=
  p.map TriangularPolynomialSolver.coefficients
@[simp] theorem decode_encodePolynomial (p : BivariateData) :
    PlanarPolynomial.ofCoefficients (encodePolynomial p) = p := by
  simp [encodePolynomial,PlanarPolynomial.ofCoefficients,List.map_map,Function.comp_def]

def encodeFactors (f : Fin 4 → BivariateData) : Four BivariateCoefficients :=
  packFour (encodePolynomial ∘ f)
def decodeFactors (f : Four BivariateCoefficients) : Fin 4 → BivariateData :=
  PlanarPolynomial.ofCoefficients ∘ unpackFour f
@[simp] theorem decode_encodeFactors (f : Fin 4 → BivariateData) :
    decodeFactors (encodeFactors f) = f := by
  funext i
  change PlanarPolynomial.ofCoefficients (unpackFour (packFour (encodePolynomial ∘ f)) i) = f i
  rw [unpack_packFour]
  exact decode_encodePolynomial (f i)

abbrev C2Data (m : ℕ) := Four (Code (Fin m)) × CoefficientField × Four BivariateCoefficients × Three (Fin 4)
abbrev C4Data (m : ℕ) := Four (Code (Fin m)) × CoefficientField × EvidenceData

def c2At (ds : List FieldData) (n : ℕ) : Bool :=
  match Encodable.decode (α := C2Data ds.length) n with
  | none => false
  | some (ws,v,f,pick) =>
      match decodeWords ws with
      | none => false
      | some w => c2Check ds w v.decode (decodeFactors f) (unpackThree pick)

def c4At (ds : List FieldData) (n : ℕ) : Bool :=
  match Encodable.decode (α := C4Data ds.length) n with
  | none => false
  | some (ws,v,e) =>
      match decodeWords ws with
      | none => false
      | some w => c4Check ds w v.decode e.decode

/-- The enumeration evaluates only verified Boolean checks. -/
theorem c2At_sound (ds : List FieldData) (n : ℕ) (h : c2At ds n = true) : Valid ds .c2 := by
  unfold c2At at h
  split at h
  · contradiction
  · rename_i data he
    rcases data with ⟨ws,v,f,pick⟩
    split at h
    · contradiction
    · exact PlanarUnifiedCertificate.c2Check_sound _ _ _ _ _ h

theorem c4At_sound (ds : List FieldData) (n : ℕ) (h : c4At ds n = true) : Valid ds .c4 := by
  unfold c4At at h
  split at h
  · contradiction
  · rename_i data he
    rcases data with ⟨ws,v,e⟩
    split at h
    · contradiction
    · exact PlanarUnifiedCertificate.c4Check_sound _ _ _ _ h

/-- No C2 witness can escape the enumeration of natural codes. -/
theorem c2At_complete (ds : List FieldData) (h : Valid ds .c2) :
    ∃ n, c2At ds n = true := by
  obtain ⟨ws,v,f,pick,hc⟩ := PlanarFiniteCertificateCompleteness.c2Check_complete ds h
  let data : C2Data ds.length := (encodeWords ws,encodeField v,encodeFactors f,packThree pick)
  exact ⟨Encodable.encode data,by simpa [c2At,data] using hc⟩

/-- No C4 witness can escape the enumeration of natural codes. -/
theorem c4At_complete (ds : List FieldData) (h : Valid ds .c4) :
    ∃ n, c4At ds n = true := by
  obtain ⟨ws,v,e,hc⟩ := PlanarFiniteCertificateCompleteness.c4Check_complete ds h
  let data : C4Data ds.length := (encodeWords ws,encodeField v,encodeEvidence e)
  exact ⟨Encodable.encode data,by simpa [c4At,data] using hc⟩

/-- The remaining search obligations are isolated to C1 and C3. -/
def allAt (ds : List FieldData) (c1 c3 : ℕ → Bool) (n : ℕ) : Bool :=
  c1 n || c2At ds n || c3 n || c4At ds n

theorem allAt_sound (ds : List FieldData) (c1 c3 : ℕ → Bool)
    (h1 : ∀ n, c1 n = true → Valid ds .c1)
    (h3 : ∀ n, c3 n = true → Valid ds .c3)
    (n : ℕ) (h : allAt ds c1 c3 n = true) : ∃ kind : Kind, Valid ds kind := by
  simp only [allAt,Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact ⟨.c1,h1 n h⟩
  · exact ⟨.c2,c2At_sound ds n h⟩
  · exact ⟨.c3,h3 n h⟩
  · exact ⟨.c4,c4At_sound ds n h⟩

/-- Conditional termination of the combined loop; C2 and C4 require no
new completeness hypotheses. -/
theorem eventually_decisive_of_c1_c3_complete (ds : List FieldData) (c1 c3 : ℕ → Bool)
    (hc1 : Valid ds .c1 → ∃ n, c1 n = true)
    (hc3 : Valid ds .c3 → ∃ n, c3 n = true) :
    ∃ n, PlanarFairSearch.decisive (PlanarFairSearch.round ds (allAt ds c1 c3) n) := by
  apply PlanarFairSearch.eventually_decisive
  intro hi
  rcases (PlanarCompleteness.infinite_iff_four ds).mp hi with h | h | h | h
  · obtain ⟨n,hn⟩ := hc1 h
    exact ⟨n,by simp [allAt,hn]⟩
  · obtain ⟨n,hn⟩ := c2At_complete ds h
    exact ⟨n,by simp [allAt,hn]⟩
  · obtain ⟨n,hn⟩ := hc3 h
    exact ⟨n,by simp [allAt,hn]⟩
  · obtain ⟨n,hn⟩ := c4At_complete ds h
    exact ⟨n,by simp [allAt,hn]⟩

end Closure.PlanarFiniteCodeSearch
