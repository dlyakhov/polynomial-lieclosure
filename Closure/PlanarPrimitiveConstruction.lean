module

public import Closure.PlanarPrimitiveFactor
public import Closure.PlanarPrimitiveExistence
public import Mathlib.Data.Nat.Find

@[expose] public section

/-!
# Total primitive extraction over the rationals

Existence of complete finite certificates justifies a computable unbounded
search. The reference construction terminates on every nonzero input, but the
natural-number encoding is intended as a completeness argument, not a fast gcd
implementation. A checked proposal gives an efficient exact fast path.
-/

namespace Closure.PlanarPrimitiveFactor

open Closure.PlanarPolynomial
open Closure.PlanarDirectionTests
open Closure.Generic

/-- Every nonzero planar field has a finite, checkable primitive factorization. -/
theorem exists_checked_factor (w : FieldData) (hw : w.value ≠ 0) :
    ∃ c : Data, check w c = true := by
  classical
  let : GCDMonoid (Generic.Poly ℚ) := UniqueFactorizationMonoid.toGCDMonoid (Generic.Poly ℚ)
  let p := w.value (MvPolynomial.X 0)
  let q := w.value (MvPolynomial.X 1)
  let g := gcd p q
  obtain ⟨a,b,ha,hb,hu⟩ := extract_gcd p q
  let V : PolyDer ℚ := MvPolynomial.mkDerivation ℚ ![a,b]
  have hprimitive : PrimitiveField V := by
    simpa [PrimitiveField, V] using (gcd_isUnit_iff_isRelPrime.mp hu)
  have hfactor : w.value = g • V := by
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i
    · simpa [V, g, p, Derivation.smul_apply, smul_eq_mul] using ha
    · simpa [V, g, q, Derivation.smul_apply, smul_eq_mul] using hb
  obtain ⟨v,hv⟩ := FieldData.value_surjective V
  obtain ⟨raw,hraw⟩ := decode_surjective
    ((Polynomial.Bivariate.equivMvPolynomial ℚ).symm g)
  have hraw' : polynomialValue raw = g := by simp [polynomialValue, hraw]
  have hprim : PrimitiveField v.value := hv.symm ▸ hprimitive
  obtain ⟨e,he⟩ := PlanarPrimitiveCertificate.check_complete v hprim
  refine ⟨⟨raw,v,e⟩,(check_eq_true_iff w ⟨raw,v,e⟩).mpr ⟨hw,?_,he⟩⟩
  simpa only [hraw', hv] using hfactor

/-- Completeness of finite coefficient codes makes the searched predicate inhabited. -/
theorem exists_checked_code (w : FieldData) (hw : w.value ≠ 0) :
    ∃ n, checkAt w n = true := by
  obtain ⟨c,hc⟩ := exists_checked_factor w hw
  obtain ⟨n,hn⟩ := factorAt_surjective c
  exact ⟨n,(checkAt_eq_true_iff w n).mpr ⟨c,hn,hc⟩⟩

/-- A total computable search index; no classical choice occurs in executable code. -/
def extractCode (w : FieldData) (hw : w.value ≠ 0) : ℕ :=
  Nat.find (exists_checked_code w hw)

theorem extractCode_spec (w : FieldData) (hw : w.value ≠ 0) :
    ∃ c, factorAt (extractCode w hw) = some c ∧ check w c = true :=
  (checkAt_eq_true_iff w _).mp (Nat.find_spec (exists_checked_code w hw))

/-- Extract a certified primitive part of every nonzero polynomial field. -/
def extract (w : FieldData) (hw : w.value ≠ 0) : Data :=
  (factorAt (extractCode w hw)).get (by
    obtain ⟨c,hc,_⟩ := extractCode_spec w hw
    simp [hc])

theorem extract_checked (w : FieldData) (hw : w.value ≠ 0) :
    check w (extract w hw) = true := by
  obtain ⟨c,hc,hcheck⟩ := extractCode_spec w hw
  simpa [extract, hc] using hcheck

theorem extract_sound (w : FieldData) (hw : w.value ≠ 0) :
    PrimitiveField (extract w hw).direction.value ∧
      (extract w hw).direction.value ≠ 0 ∧
      polynomialValue (extract w hw).factor ≠ 0 ∧
      w.value = polynomialValue (extract w hw).factor • (extract w hw).direction.value :=
  (check_sound w (extract w hw) (extract_checked w hw)).2

/-- A checked fast proposal is used immediately; otherwise the total search runs. -/
def extractWithHint (w : FieldData) (hw : w.value ≠ 0) (hint : Data) : Data :=
  if check w hint then hint else extract w hw

theorem extractWithHint_checked (w : FieldData) (hw : w.value ≠ 0) (hint : Data) :
    check w (extractWithHint w hw hint) = true := by
  unfold extractWithHint
  split_ifs with h
  · exact h
  · exact extract_checked w hw

theorem extractWithHint_eq_of_checked (w : FieldData) (hw : w.value ≠ 0) (hint : Data)
    (h : check w hint = true) : extractWithHint w hw hint = hint := by
  simp [extractWithHint, h]

/-- A cheap constant-axis proposal, verified before it can be returned.
It gives an immediate primitive part whenever either component vanishes. -/
def axisProposal (w : FieldData) : Data :=
  if polynomialZero w.p then
    ⟨w.q, ⟨[], [ExecutablePolynomial.one]⟩,
      ⟨[], [ExecutablePolynomial.one], [], [ExecutablePolynomial.one],
        ExecutablePolynomial.one, ExecutablePolynomial.one⟩⟩
  else
    ⟨w.p, ⟨[ExecutablePolynomial.one], []⟩,
      ⟨[ExecutablePolynomial.one], [], [ExecutablePolynomial.one], [],
        ExecutablePolynomial.one, ExecutablePolynomial.one⟩⟩

/-- Every nonzero field with a vanishing coordinate accepts its axis proposal. -/
theorem axisProposal_checked (w : FieldData) (hw : w.value ≠ 0)
    (haxis : polynomialZero w.p = true ∨ polynomialZero w.q = true) :
    check w (axisProposal w) = true := by
  by_cases hp : polynomialZero w.p = true
  · have hp' := (polynomialZero_eq_true_iff w.p).mp hp
    apply (check_eq_true_iff w (axisProposal w)).mpr
    refine ⟨hw, ?_, ?_⟩
    · apply MvPolynomial.derivation_ext
      intro i
      fin_cases i
      · simpa [axisProposal, hp, Derivation.smul_apply, smul_eq_mul,
          polynomialValue, decode] using hp'
      · simp [axisProposal, hp, Derivation.smul_apply, smul_eq_mul, polynomialValue, decode]
    · simp [axisProposal, hp, PlanarPrimitiveCertificate.check_eq_true_iff, decode]
  · have hq : polynomialZero w.q = true := haxis.resolve_left hp
    have hq' := (polynomialZero_eq_true_iff w.q).mp hq
    apply (check_eq_true_iff w (axisProposal w)).mpr
    refine ⟨hw, ?_, ?_⟩
    · apply MvPolynomial.derivation_ext
      intro i
      fin_cases i
      · simp [axisProposal, hp, Derivation.smul_apply, smul_eq_mul, polynomialValue, decode]
      · simpa [axisProposal, hp, Derivation.smul_apply, smul_eq_mul,
          polynomialValue, decode] using hq'
    · simp [axisProposal, hp, PlanarPrimitiveCertificate.check_eq_true_iff, decode]

/-- Uniform zero-safe interface, with a checked constant-axis fast proposal.
The only rejected input is the zero field. -/
def primitivePart (w : FieldData) : Option Data :=
  if h : fieldZero w = true then none
  else some (extractWithHint w ((fieldZero_eq_false_iff w).mp (Bool.eq_false_iff.mpr h))
    (axisProposal w))

/-- Pure-axis extraction takes the checked fast branch, without the reference search. -/
theorem primitivePart_eq_axisProposal (w : FieldData) (hw : w.value ≠ 0)
    (haxis : polynomialZero w.p = true ∨ polynomialZero w.q = true) :
    primitivePart w = some (axisProposal w) := by
  have hz : fieldZero w = false := (fieldZero_eq_false_iff w).mpr hw
  simp [primitivePart, hz, extractWithHint, axisProposal_checked w hw haxis]

theorem primitivePart_eq_none_iff (w : FieldData) :
    primitivePart w = none ↔ w.value = 0 := by
  unfold primitivePart
  split_ifs with h
  · simp [(fieldZero_eq_true_iff w).mp h]
  · have hn : w.value ≠ 0 := (fieldZero_eq_false_iff w).mp (Bool.eq_false_iff.mpr h)
    simp [hn]

theorem primitivePart_checked (w : FieldData) (c : Data)
    (h : primitivePart w = some c) : check w c = true := by
  unfold primitivePart at h
  split_ifs at h with hz
  cases h
  exact extractWithHint_checked w _ _

theorem primitivePart_exists_iff (w : FieldData) :
    (∃ c, primitivePart w = some c) ↔ w.value ≠ 0 := by
  constructor
  · rintro ⟨c,hc⟩
    exact (check_sound w c (primitivePart_checked w c hc)).1
  · intro hw
    cases h : primitivePart w with
    | none => exact (hw ((primitivePart_eq_none_iff w).mp h)).elim
    | some c => exact ⟨c,rfl⟩

end Closure.PlanarPrimitiveFactor
