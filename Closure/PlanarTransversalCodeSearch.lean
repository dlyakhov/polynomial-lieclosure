module

public import Closure.PlanarFiniteCodeSearch
public import Closure.PlanarTransversalFiniteCheck
public import Closure.PlanarTransversalCompleteness

@[expose] public section

/-!
# Natural-number enumeration of finite transverse C3 certificates

The data consists only of two finite word programs, an axis and a rational
slice coordinate. Every test is executable; no independence proof or
irreducible-place proof is part of an input code.
-/
namespace Closure.PlanarTransversalCodeSearch

open Closure.PlanarPolynomial (FieldData)
open Closure.PlanarC1 (Word)
open Closure.PlanarUnifiedCertificate (Kind Valid)
open Closure.PlanarFiniteCodeSearch (Code encodeWord decodeWord)
open Closure.PlanarTransversalFiniteCheck (checkPolynomial)

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option Elab.async false

abbrev C3Data (m : ℕ) := Code (Fin m) × Code (Fin m) × Fin 2 × ℚ

/-- One total finite test at a natural-number code. -/
def c3At (ds : List FieldData) (n : ℕ) : Bool :=
  match Encodable.decode (α := C3Data ds.length) n with
  | none => false
  | some (uc,wc,i,c) =>
      match decodeWord uc with
      | none => false
      | some u =>
          match decodeWord wc with
          | none => false
          | some w => checkPolynomial ds u w i c

/-- Every accepted natural code proves an actual C3 witness. -/
theorem c3At_sound (ds : List FieldData) (n : ℕ) (h : c3At ds n = true) :
    Valid ds .c3 := by
  cases he : Encodable.decode (α := C3Data ds.length) n with
  | none => simp [c3At,he] at h
  | some data =>
      rcases data with ⟨uc,wc,i,c⟩
      cases hu : decodeWord uc with
      | none => simp [c3At,he,hu] at h
      | some u =>
          cases hw : decodeWord wc with
          | none => simp [c3At,he,hu,hw] at h
          | some w =>
              exact PlanarTransversalFiniteCheck.checkPolynomial_sound ds u w i c
                (by simpa [c3At,he,hu,hw] using h)

/-- Every finite transverse witness occurs at a concrete natural code. -/
theorem c3At_complete (ds : List FieldData)
    (h : ∃ u w : Word (Fin ds.length), ∃ i : Fin 2, ∃ c : ℚ,
      checkPolynomial ds u w i c = true) : ∃ n, c3At ds n = true := by
  obtain ⟨u,w,i,c,hc⟩ := h
  let data : C3Data ds.length := (encodeWord u,encodeWord w,i,c)
  exact ⟨Encodable.encode data,by simpa [c3At,data] using hc⟩

/-- Exact correspondence between an accepting natural code and the finite
transverse input format. This does not assert completeness of arbitrary C3
proof-level witnesses. -/
theorem exists_c3At_iff (ds : List FieldData) :
    (∃ n, c3At ds n = true) ↔
      ∃ u w : Word (Fin ds.length), ∃ i : Fin 2, ∃ c : ℚ,
        checkPolynomial ds u w i c = true := by
  constructor
  · rintro ⟨n,h⟩
    cases he : Encodable.decode (α := C3Data ds.length) n with
    | none => simp [c3At,he] at h
    | some data =>
        rcases data with ⟨uc,wc,i,c⟩
        cases hu : decodeWord uc with
        | none => simp [c3At,he,hu] at h
        | some u =>
            cases hw : decodeWord wc with
            | none => simp [c3At,he,hu,hw] at h
            | some w => exact ⟨u,w,i,c,by simpa [c3At,he,hu,hw] using h⟩
  · exact c3At_complete ds

/-- C2, C3 and C4 now have concrete total code checkers. -/
def allAt (ds : List FieldData) (c1 : ℕ → Bool) (n : ℕ) : Bool :=
  PlanarFiniteCodeSearch.allAt ds c1 (c3At ds) n

theorem allAt_sound (ds : List FieldData) (c1 : ℕ → Bool)
    (h1 : ∀ n, c1 n = true → Valid ds .c1)
    (n : ℕ) (h : allAt ds c1 n = true) : ∃ kind : Kind, Valid ds kind :=
  PlanarFiniteCodeSearch.allAt_sound ds c1 (c3At ds) h1 (c3At_sound ds) n h

/-- A returned finite answer has the actual dimension and spanning basis. -/
theorem round_finite_sound (ds : List FieldData) (c1 : ℕ → Bool)
    (n : ℕ) (bs : List FieldData)
    (h : PlanarFairSearch.round ds (allAt ds c1) n = .finite bs) :
    FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) ∧
      Module.finrank ℚ (PlanarPolynomialClosure.generated ds) = bs.length :=
  PlanarFairSearch.finite_sound ds (allAt ds c1) n bs h

/-- The combined negative answer is sound whenever its supplied C1 checker
is sound; the other three branches are fixed verified finite tests. -/
theorem round_infinite_sound (ds : List FieldData) (c1 : ℕ → Bool)
    (h1 : ∀ n, c1 n = true → Valid ds .c1)
    (n : ℕ) (h : PlanarFairSearch.round ds (allAt ds c1) n = .infinite) :
    ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) :=
  PlanarFairSearch.infinite_sound ds (allAt ds c1) (allAt_sound ds c1 h1) n h

/-- All remaining negative coverage is isolated to C1. The C3 branch is
obtained from the structural theorem rather than by assuming an executable
representation of every arbitrary proof-level C3 witness. -/
theorem negative_complete_of_c1_complete (ds : List FieldData) (c1 : ℕ → Bool)
    (hc1 : Valid ds .c1 → ∃ n, c1 n = true)
    (hinf : ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds)) :
    ∃ n, allAt ds c1 n = true := by
  rcases PlanarTransversalCompleteness.infinite_has_finite_c3_alternative ds hinf with
    h1 | h2 | h3 | h4
  · obtain ⟨n,hn⟩ := hc1 h1
    exact ⟨n,by simp [allAt,PlanarFiniteCodeSearch.allAt,hn]⟩
  · obtain ⟨n,hn⟩ := PlanarFiniteCodeSearch.c2At_complete ds h2
    exact ⟨n,by simp [allAt,PlanarFiniteCodeSearch.allAt,hn]⟩
  · obtain ⟨n,hn⟩ := c3At_complete ds h3
    exact ⟨n,by simp [allAt,PlanarFiniteCodeSearch.allAt,hn]⟩
  · obtain ⟨n,hn⟩ := PlanarFiniteCodeSearch.c4At_complete ds h4
    exact ⟨n,by simp [allAt,PlanarFiniteCodeSearch.allAt,hn]⟩

/-- Fair search needs only the C1 coverage hypothesis; the finite C2/C3/C4
coverage is supplied by the theorems above. -/
theorem eventually_decisive_of_c1_complete (ds : List FieldData) (c1 : ℕ → Bool)
    (hc1 : Valid ds .c1 → ∃ n, c1 n = true) :
    ∃ n, PlanarFairSearch.decisive (PlanarFairSearch.round ds (allAt ds c1) n) :=
  PlanarFairSearch.eventually_decisive ds (allAt ds c1)
    (negative_complete_of_c1_complete ds c1 hc1)

/-- The executable unbounded search specialized to the fixed C2/C3/C4 code
checkers. Its only remaining coverage parameter concerns C1. -/
def solve (ds : List FieldData) (c1 : ℕ → Bool)
    (hc1 : Valid ds .c1 → ∃ n, c1 n = true) : PlanarFairSearch.Answer :=
  PlanarFairSearch.solve ds (allAt ds c1) (negative_complete_of_c1_complete ds c1 hc1)

theorem solve_decisive (ds : List FieldData) (c1 : ℕ → Bool)
    (hc1 : Valid ds .c1 → ∃ n, c1 n = true) :
    PlanarFairSearch.decisive (solve ds c1 hc1) :=
  PlanarFairSearch.solve_decisive ds (allAt ds c1)
    (negative_complete_of_c1_complete ds c1 hc1)

theorem solve_infinite_iff (ds : List FieldData) (c1 : ℕ → Bool)
    (h1 : ∀ n, c1 n = true → Valid ds .c1)
    (hc1 : Valid ds .c1 → ∃ n, c1 n = true) :
    solve ds c1 hc1 = .infinite ↔
      ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) :=
  PlanarFairSearch.solve_infinite_iff ds (allAt ds c1) (allAt_sound ds c1 h1)
    (negative_complete_of_c1_complete ds c1 hc1)

theorem solve_finite_iff (ds : List FieldData) (c1 : ℕ → Bool)
    (h1 : ∀ n, c1 n = true → Valid ds .c1)
    (hc1 : Valid ds .c1 → ∃ n, c1 n = true) :
    (∃ bs, solve ds c1 hc1 = .finite bs) ↔
      FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) :=
  PlanarFairSearch.solve_finite_iff ds (allAt ds c1) (allAt_sound ds c1 h1)
    (negative_complete_of_c1_complete ds c1 hc1)

/-- In the absence of C1 there is no external completeness assumption:
the fixed three remaining code enumerations eventually decide the input. -/
theorem eventually_decisive_without_c1 (ds : List FieldData) (hno : ¬ Valid ds .c1) :
    ∃ n, PlanarFairSearch.decisive
      (PlanarFairSearch.round ds (allAt ds (fun _ => false)) n) :=
  eventually_decisive_of_c1_complete ds (fun _ => false) (fun h => (hno h).elim)

end Closure.PlanarTransversalCodeSearch
