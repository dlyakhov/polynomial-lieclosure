module

public import Closure.PlanarEffectiveDecision

@[expose] public section

/-! # Certificate-preserving effective decision (Stage38D)

Keep Stage38C immutable. A certificate is its criterion tag and the exact
natural code of its finite rational/algebraic data. Replay uses the selected
checker, not a search or an untrusted claimed outcome.

The new fair loop tests the current code only. Every earlier code is tested
at its own round, so the already proved existential coverage suffices.
-/
namespace Closure.PlanarCertifiedDecision
open Closure.PlanarPolynomial (FieldData BivariateData)
open Closure.PlanarUnifiedCertificate (Kind Valid)
open Closure.PlanarC1 (Word)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

structure Certificate where
  kind : Kind
  code : ℕ
  deriving Repr, DecidableEq

/-- Check this particular certificate, against the actual source input. -/
def replay (ds : List FieldData) (c : Certificate) : Bool :=
  match c.kind with
  | .c1 => PlanarC1AlgebraicCodeSearch.c1At ds c.code
  | .c2 => PlanarFiniteCodeSearch.c2At ds c.code
  | .c3 => PlanarTransversalCodeSearch.c3At ds c.code
  | .c4 => PlanarFiniteCodeSearch.c4At ds c.code

theorem replay_valid (ds : List FieldData) (c : Certificate)
    (h : replay ds c = true) : Valid ds c.kind := by
  rcases c with ⟨kind,n⟩
  cases kind with
  | c1 => exact PlanarC1AlgebraicCodeSearch.c1At_sound ds n h
  | c2 => exact PlanarFiniteCodeSearch.c2At_sound ds n h
  | c3 => exact PlanarTransversalCodeSearch.c3At_sound ds n h
  | c4 => exact PlanarFiniteCodeSearch.c4At_sound ds n h

theorem replay_sound (ds : List FieldData) (c : Certificate)
    (h : replay ds c = true) :
    ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) :=
  PlanarUnifiedCertificate.sound ds c.kind (replay_valid ds c h)

theorem replay_sound_complex (ds : List FieldData) (c : Certificate)
    (h : replay ds c = true) :
    ¬ FiniteDimensional ℂ
      (LieSubalgebra.lieSpan ℂ Plane.PlaneDerivation
        (Set.range (Plane.C1.FiniteStage.complexFamily ds))) :=
  PlanarUnifiedCertificate.sound_complex ds c.kind (replay_valid ds c h)

/-- Recover the actual code and the first accepted criterion. No proof-level
existential is used to construct computational data. -/
def certificateAt (ds : List FieldData) (n : ℕ) : Option Certificate :=
  if PlanarC1AlgebraicCodeSearch.c1At ds n then some ⟨.c1,n⟩
  else if PlanarFiniteCodeSearch.c2At ds n then some ⟨.c2,n⟩
  else if PlanarTransversalCodeSearch.c3At ds n then some ⟨.c3,n⟩
  else if PlanarFiniteCodeSearch.c4At ds n then some ⟨.c4,n⟩
  else none

theorem certificateAt_spec (ds : List FieldData) (n : ℕ) :
    match certificateAt ds n with
    | none => PlanarEffectiveDecision.allAt ds n = false
    | some c => replay ds c = true ∧ c.code = n := by
  cases h1 : PlanarC1AlgebraicCodeSearch.c1At ds n <;>
    cases h2 : PlanarFiniteCodeSearch.c2At ds n <;>
    cases h3 : PlanarTransversalCodeSearch.c3At ds n <;>
    cases h4 : PlanarFiniteCodeSearch.c4At ds n <;>
    simp [certificateAt,replay,PlanarEffectiveDecision.allAt,
      PlanarTransversalCodeSearch.allAt,PlanarFiniteCodeSearch.allAt,h1,h2,h3,h4]

theorem certificateAt_sound (ds : List FieldData) (n : ℕ) (c : Certificate)
    (h : certificateAt ds n = some c) : replay ds c = true ∧ c.code = n := by
  simpa only [h] using certificateAt_spec ds n

theorem certificateAt_complete (ds : List FieldData) (n : ℕ)
    (h : PlanarEffectiveDecision.allAt ds n = true) :
    ∃ c, certificateAt ds n = some c := by
  cases he : certificateAt ds n with
  | none =>
      have hn : PlanarEffectiveDecision.allAt ds n = false := by
        simpa only [he] using certificateAt_spec ds n
      rw [h] at hn
      contradiction
  | some c => exact ⟨c,rfl⟩

/-- Finite raw payloads, decoded using the pinned Stage38C encodings. -/
inductive Payload (m : ℕ) where
  | c1 (data : PlanarC1AlgebraicCodeSearch.CertificateCode m)
  | c2 (data : PlanarFiniteCodeSearch.C2Data m)
  | c3 (data : PlanarTransversalCodeSearch.C3Data m)
  | c4 (data : PlanarFiniteCodeSearch.C4Data m)
  deriving Repr

def encodePayload : Payload m → Certificate
  | .c1 d => ⟨.c1,Encodable.encode d⟩
  | .c2 d => ⟨.c2,Encodable.encode d⟩
  | .c3 d => ⟨.c3,Encodable.encode d⟩
  | .c4 d => ⟨.c4,Encodable.encode d⟩

def decodePayload (m : ℕ) (c : Certificate) : Option (Payload m) :=
  match c.kind with
  | .c1 => (Encodable.decode (α := PlanarC1AlgebraicCodeSearch.CertificateCode m) c.code).map Payload.c1
  | .c2 => (Encodable.decode (α := PlanarFiniteCodeSearch.C2Data m) c.code).map Payload.c2
  | .c3 => (Encodable.decode (α := PlanarTransversalCodeSearch.C3Data m) c.code).map Payload.c3
  | .c4 => (Encodable.decode (α := PlanarFiniteCodeSearch.C4Data m) c.code).map Payload.c4

@[simp] theorem decode_encodePayload (d : Payload m) :
    decodePayload m (encodePayload d) = some d := by
  cases d <;> simp [decodePayload,encodePayload]

/-- Typed constructors for certificate generators: no hand-built natural codes. -/
def makeC1 (ds : List FieldData) (u v : Word (Fin ds.length))
    (q : PlanarC1AlgebraicFiniteCheck.Data) : Certificate :=
  encodePayload (m := ds.length) (Payload.c1 (PlanarFiniteCodeSearch.encodeWord u,
    PlanarFiniteCodeSearch.encodeWord v,PlanarC1AlgebraicCodeSearch.encodeData q))

def makeC2 (ds : List FieldData) (ws : Fin 4 → Word (Fin ds.length))
    (v : FieldData) (f : Fin 4 → BivariateData) (pick : Fin 3 → Fin 4) : Certificate :=
  encodePayload (m := ds.length) (Payload.c2 (PlanarFiniteCodeSearch.encodeWords ws,
    PlanarPolynomialClosure.encodeField v,PlanarFiniteCodeSearch.encodeFactors f,
    PlanarFiniteCodeSearch.packThree pick))

def makeC3 (ds : List FieldData) (u w : Word (Fin ds.length))
    (i : Fin 2) (c : ℚ) : Certificate :=
  encodePayload (m := ds.length) (Payload.c3 (PlanarFiniteCodeSearch.encodeWord u,
    PlanarFiniteCodeSearch.encodeWord w,i,c))

def makeC4 (ds : List FieldData) (ws : Fin 4 → Word (Fin ds.length))
    (v : FieldData) (e : PlanarPrimitiveCertificate.Evidence) : Certificate :=
  encodePayload (m := ds.length) (Payload.c4 (PlanarFiniteCodeSearch.encodeWords ws,
    PlanarPolynomialClosure.encodeField v,PlanarDirectionEncoding.encodeEvidence e))

@[simp] theorem replay_makeC1 (ds : List FieldData) (u v : Word (Fin ds.length))
    (q : PlanarC1AlgebraicFiniteCheck.Data) :
    replay ds (makeC1 ds u v q) = PlanarC1AlgebraicFiniteCheck.check ds u v q := by
  simp [makeC1,encodePayload,replay,PlanarC1AlgebraicCodeSearch.c1At]

@[simp] theorem replay_makeC2 (ds : List FieldData) (ws : Fin 4 → Word (Fin ds.length))
    (v : FieldData) (f : Fin 4 → BivariateData) (pick : Fin 3 → Fin 4) :
    replay ds (makeC2 ds ws v f pick) = PlanarUnifiedCertificate.c2Check ds ws v f pick := by
  simp [makeC2,encodePayload,replay,PlanarFiniteCodeSearch.c2At]

@[simp] theorem replay_makeC3 (ds : List FieldData) (u w : Word (Fin ds.length))
    (i : Fin 2) (c : ℚ) :
    replay ds (makeC3 ds u w i c) = PlanarTransversalFiniteCheck.checkPolynomial ds u w i c := by
  simp [makeC3,encodePayload,replay,PlanarTransversalCodeSearch.c3At]

@[simp] theorem replay_makeC4 (ds : List FieldData) (ws : Fin 4 → Word (Fin ds.length))
    (v : FieldData) (e : PlanarPrimitiveCertificate.Evidence) :
    replay ds (makeC4 ds ws v e) = PlanarUnifiedCertificate.c4Check ds ws v e := by
  simp [makeC4,encodePayload,replay,PlanarFiniteCodeSearch.c4At]

/-- A decoded payload is syntax only. Its acceptance is a separate test. -/
theorem replay_decodes (ds : List FieldData) (c : Certificate)
    (h : replay ds c = true) : ∃ d, decodePayload ds.length c = some d := by
  rcases c with ⟨kind,n⟩
  cases kind with
  | c1 =>
      change PlanarC1AlgebraicCodeSearch.c1At ds n = true at h
      cases he : Encodable.decode (α := PlanarC1AlgebraicCodeSearch.CertificateCode ds.length) n with
      | none => simp [PlanarC1AlgebraicCodeSearch.c1At,he] at h
      | some d => exact ⟨.c1 d,by simp [decodePayload,he]⟩
  | c2 =>
      change PlanarFiniteCodeSearch.c2At ds n = true at h
      cases he : Encodable.decode (α := PlanarFiniteCodeSearch.C2Data ds.length) n with
      | none => simp [PlanarFiniteCodeSearch.c2At,he] at h
      | some d => exact ⟨.c2 d,by simp [decodePayload,he]⟩
  | c3 =>
      change PlanarTransversalCodeSearch.c3At ds n = true at h
      cases he : Encodable.decode (α := PlanarTransversalCodeSearch.C3Data ds.length) n with
      | none => simp [PlanarTransversalCodeSearch.c3At,he] at h
      | some d => exact ⟨.c3 d,by simp [decodePayload,he]⟩
  | c4 =>
      change PlanarFiniteCodeSearch.c4At ds n = true at h
      cases he : Encodable.decode (α := PlanarFiniteCodeSearch.C4Data ds.length) n with
      | none => simp [PlanarFiniteCodeSearch.c4At,he] at h
      | some d => exact ⟨.c4 d,by simp [decodePayload,he]⟩

/-- The full encoded negative witness is retained in the answer. -/
inductive Answer where
  | pending
  | finite (basis : List FieldData)
  | infinite (certificate : Certificate)

def decisive : Answer → Prop
  | .pending => False
  | .finite _ => True
  | .infinite _ => True

instance (a : Answer) : Decidable (decisive a) := by
  cases a <;> unfold decisive <;> infer_instance

/-- One exact-code round, not a repeated scan of all preceding codes. -/
def round (ds : List FieldData) (n : ℕ) : Answer :=
  match PlanarPolynomialClosure.check ds n with
  | .closed bs => .finite bs
  | .pending _ =>
      match certificateAt ds n with
      | none => .pending
      | some c => .infinite c

theorem round_finite_closed (ds : List FieldData) (n : ℕ) (bs : List FieldData)
    (h : round ds n = .finite bs) : PlanarPolynomialClosure.check ds n = .closed bs := by
  unfold round at h
  split at h
  · rename_i b he
    cases h
    exact he
  · split at h <;> contradiction

theorem round_infinite_checked (ds : List FieldData) (n : ℕ) (c : Certificate)
    (h : round ds n = .infinite c) : replay ds c = true ∧ c.code = n := by
  cases hc : PlanarPolynomialClosure.check ds n with
  | closed bs => simp [round,hc] at h
  | pending bs =>
      cases ha : certificateAt ds n with
      | none => simp [round,hc,ha] at h
      | some a =>
          have he : a = c := by simpa [round,hc,ha] using h
          subst c
          exact certificateAt_sound ds n a ha

/-- Coverage is inherited from the unconditional Stage38C theorem.
Since every natural code has its own round, prefix rescans are unnecessary. -/
theorem eventually_decisive (ds : List FieldData) : ∃ n, decisive (round ds n) := by
  classical
  by_cases hf : FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds)
  · obtain ⟨n,bs,h⟩ := (PlanarPolynomialClosure.exists_closed_iff_finiteDimensional ds).mpr hf
    exact ⟨n,by simp [round,h,decisive]⟩
  · obtain ⟨n,hn⟩ := PlanarEffectiveDecision.negative_complete ds hf
    obtain ⟨c,hc⟩ := certificateAt_complete ds n hn
    cases he : PlanarPolynomialClosure.check ds n with
    | closed bs => exact (hf (PlanarPolynomialClosure.check_closed_sound ds n bs he).2.2.1).elim
    | pending bs => exact ⟨n,by simp [round,he,hc,decisive]⟩

/-- Proof of termination is erased, only the actual finite tests are run. -/
def firstBudget (ds : List FieldData) : ℕ := Nat.find (eventually_decisive ds)

def solveWithCertificate (ds : List FieldData) : Answer := round ds (firstBudget ds)

theorem solve_decisive (ds : List FieldData) : decisive (solveWithCertificate ds) :=
  Nat.find_spec (eventually_decisive ds)

theorem solve_not_pending (ds : List FieldData) : solveWithCertificate ds ≠ .pending := by
  intro h
  have hd := solve_decisive ds
  simp [h,decisive] at hd

theorem solve_certificate_checked (ds : List FieldData) (c : Certificate)
    (h : solveWithCertificate ds = .infinite c) : replay ds c = true :=
  (round_infinite_checked ds (firstBudget ds) c h).1

theorem solve_certificate_at_budget (ds : List FieldData) (c : Certificate)
    (h : solveWithCertificate ds = .infinite c) : c.code = firstBudget ds :=
  (round_infinite_checked ds (firstBudget ds) c h).2

theorem solve_certificate_valid (ds : List FieldData) (c : Certificate)
    (h : solveWithCertificate ds = .infinite c) : Valid ds c.kind :=
  replay_valid ds c (solve_certificate_checked ds c h)

theorem solve_certificate_decodes (ds : List FieldData) (c : Certificate)
    (h : solveWithCertificate ds = .infinite c) : ∃ d, decodePayload ds.length c = some d :=
  replay_decodes ds c (solve_certificate_checked ds c h)

theorem solve_finite_basis (ds bs : List FieldData)
    (h : solveWithCertificate ds = .finite bs) :
    LinearIndependent ℚ (GreedyBasis.family FieldData.value bs) ∧
      GreedyBasis.listSpan (k := ℚ) FieldData.value bs =
        (PlanarPolynomialClosure.generated ds).toSubmodule ∧
      FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) ∧
      Module.finrank ℚ (PlanarPolynomialClosure.generated ds) = bs.length :=
  PlanarPolynomialClosure.check_closed_sound ds (firstBudget ds) bs
    (round_finite_closed ds (firstBudget ds) bs h)

theorem solve_infinite_iff (ds : List FieldData) :
    (∃ c, solveWithCertificate ds = .infinite c) ↔
      ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) := by
  constructor
  · rintro ⟨c,h⟩
    exact replay_sound ds c (solve_certificate_checked ds c h)
  · intro hi
    cases he : solveWithCertificate ds with
    | pending => exact (solve_not_pending ds he).elim
    | finite bs => exact (hi (solve_finite_basis ds bs he).2.2.1).elim
    | infinite c => exact ⟨c,rfl⟩

theorem solve_finite_iff (ds : List FieldData) :
    (∃ bs, solveWithCertificate ds = .finite bs) ↔
      FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) := by
  constructor
  · rintro ⟨bs,h⟩
    exact (solve_finite_basis ds bs h).2.2.1
  · intro hf
    cases he : solveWithCertificate ds with
    | pending => exact (solve_not_pending ds he).elim
    | finite bs => exact ⟨bs,rfl⟩
    | infinite c => exact (replay_sound ds c (solve_certificate_checked ds c he) hf).elim

theorem solve_complex_infinite_iff (ds : List FieldData) :
    (∃ c, solveWithCertificate ds = .infinite c) ↔
      ¬ FiniteDimensional ℂ
        (LieSubalgebra.lieSpan ℂ Plane.PlaneDerivation
          (Set.range (Plane.C1.FiniteStage.complexFamily ds))) := by
  rw [PlanarCompleteness.finite_complex_iff_finite_rational,solve_infinite_iff]

theorem solve_complex_finite_iff (ds : List FieldData) :
    (∃ bs, solveWithCertificate ds = .finite bs) ↔
      FiniteDimensional ℂ
        (LieSubalgebra.lieSpan ℂ Plane.PlaneDerivation
          (Set.range (Plane.C1.FiniteStage.complexFamily ds))) := by
  rw [PlanarCompleteness.finite_complex_iff_finite_rational,solve_finite_iff]

/-- The original API is unchanged; the two solvers agree on the classification. -/
theorem agrees_infinite (ds : List FieldData) :
    (∃ c, solveWithCertificate ds = .infinite c) ↔
      PlanarEffectiveDecision.solve ds = .infinite := by
  rw [solve_infinite_iff,PlanarEffectiveDecision.solve_infinite_iff]

/-- Optional fast path: a proposed certificate is accepted only by replay.
A rejected proposal falls back to the total solver, never to a finite verdict. -/
def solveWithHint (ds : List FieldData) (c : Certificate) : Answer :=
  if replay ds c then .infinite c else solveWithCertificate ds

theorem solveWithHint_checked (ds : List FieldData) (hint c : Certificate)
    (h : solveWithHint ds hint = .infinite c) : replay ds c = true := by
  unfold solveWithHint at h
  split at h
  · rename_i hp
    cases h
    exact hp
  · exact solve_certificate_checked ds c h

theorem solveWithHint_not_pending (ds : List FieldData) (hint : Certificate) :
    solveWithHint ds hint ≠ .pending := by
  intro h
  unfold solveWithHint at h
  split at h
  · contradiction
  · exact solve_not_pending ds h

theorem solveWithHint_finite_basis (ds bs : List FieldData) (hint : Certificate)
    (h : solveWithHint ds hint = .finite bs) :
    LinearIndependent ℚ (GreedyBasis.family FieldData.value bs) ∧
      GreedyBasis.listSpan (k := ℚ) FieldData.value bs =
        (PlanarPolynomialClosure.generated ds).toSubmodule ∧
      FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) ∧
      Module.finrank ℚ (PlanarPolynomialClosure.generated ds) = bs.length := by
  unfold solveWithHint at h
  split at h
  · contradiction
  · exact solve_finite_basis ds bs h

/-- Decimal string for the code, avoiding JSON-number precision loss. The
version identifies the encoding; replay still requires the original input. -/
def kindName : Kind → String
  | .c1 => "C1"
  | .c2 => "C2"
  | .c3 => "C3"
  | .c4 => "C4"

def certificateJson (c : Certificate) : String :=
  "{\"format\":\"stage38c-code-v1\",\"kind\":\"" ++ kindName c.kind ++
    "\",\"code\":\"" ++ toString c.code ++ "\"}"

/-- A self-contained exchange record: the original ordered coefficient list
and the exact encoded witness. Rationals are strings, so no floating-point
conversion is needed by a consumer. -/
def jsonArray (items : List String) : String :=
  "[" ++ String.intercalate "," items ++ "]"

def rationalJson (q : ℚ) : String :=
  "\"" ++ toString q.num ++ "/" ++ toString q.den ++ "\""

def rowsJson (rows : List (List ℚ)) : String :=
  jsonArray (rows.map fun row => jsonArray (row.map rationalJson))

def fieldJson (d : FieldData) : String :=
  let f := PlanarPolynomialClosure.encodeField d
  "{\"p\":" ++ rowsJson f.p ++ ",\"q\":" ++ rowsJson f.q ++ "}"

def certificateBundleJson (ds : List FieldData) (c : Certificate) : String :=
  "{\"input\":" ++ jsonArray (ds.map fieldJson) ++
    ",\"certificate\":" ++ certificateJson c ++ "}"

end Closure.PlanarCertifiedDecision
