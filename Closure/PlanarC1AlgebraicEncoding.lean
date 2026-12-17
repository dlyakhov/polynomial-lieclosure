module

public import Closure.PlanarC1AlgebraicQuotient
public import Closure.TriangularPolynomialData
public import Mathlib.Data.Rat.Encodable

@[expose] public section

/-! Lossless executable encodings of the finite algebraic arithmetic data.
No algebraic numbers, irreducibility proofs or infinite predicates are encoded. -/
namespace Closure.PlanarC1AlgebraicEncoding
open Closure.PlanarC1AlgebraicQuotient

def integerPolynomialOfList (cs : List ℤ) : Polynomial ℤ :=
  Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff cs.toFinsupp)

@[simp] theorem integerPolynomialOfList_coeff (cs : List ℤ) (i : ℕ) :
    (integerPolynomialOfList cs).coeff i = cs.getD i 0 := rfl

def integerCoefficients (p : Polynomial ℤ) : List ℤ :=
  (List.range (p.natDegree+1)).map p.coeff

@[simp] theorem integerPolynomialOfList_coefficients (p : Polynomial ℤ) :
    integerPolynomialOfList (integerCoefficients p) = p := by
  ext i
  simp only [integerPolynomialOfList_coeff,integerCoefficients,
    List.getD_eq_getElem?_getD,List.getElem?_map]
  by_cases hi : i < p.natDegree+1
  · simp [hi]
  · have hz := Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (show p.natDegree < i by omega)
    simp [hi,hz]

abbrev BezoutCode := List ℚ × List ℚ

def encodeBezout (v : BezoutData) : BezoutCode :=
  (TriangularPolynomialSolver.coefficients v.left,TriangularPolynomialSolver.coefficients v.right)

def decodeBezout (v : BezoutCode) : BezoutData :=
  ⟨RationalInfinityInput.polynomialOfList v.1,RationalInfinityInput.polynomialOfList v.2⟩

@[simp] theorem decode_encodeBezout (v : BezoutData) : decodeBezout (encodeBezout v) = v := by
  cases v
  simp [decodeBezout,encodeBezout]

abbrev ResonanceCode := Sum (List ℚ × BezoutCode) (BezoutCode × List ℤ × List ℚ)

def encodeResonance : ResonanceData → ResonanceCode
  | .zero q b => .inl (TriangularPolynomialSolver.coefficients q,encodeBezout b)
  | .nonzero b p q => .inr
      (encodeBezout b,integerCoefficients p,TriangularPolynomialSolver.coefficients q)

def decodeResonance : ResonanceCode → ResonanceData
  | .inl (q,b) => .zero (RationalInfinityInput.polynomialOfList q) (decodeBezout b)
  | .inr (b,p,q) => .nonzero (decodeBezout b) (integerPolynomialOfList p)
      (RationalInfinityInput.polynomialOfList q)

@[simp] theorem decode_encodeResonance (v : ResonanceData) :
    decodeResonance (encodeResonance v) = v := by
  cases v <;> simp [decodeResonance,encodeResonance]

def resonanceAt (f k l : QP) (n : ℕ) : Bool :=
  match Encodable.decode (α := ResonanceCode) n with
  | none => false
  | some v => (decodeResonance v).check f k l

theorem resonanceAt_sound (f k l : QP) (n : ℕ) (h : resonanceAt f k l n = true)
    (z : ℂ) (hz : Polynomial.aeval z f = 0) :
    ∀ j : ℕ, Polynomial.aeval z k + (j : ℂ) * Polynomial.aeval z l ≠ 0 := by
  unfold resonanceAt at h
  split at h
  · contradiction
  · exact ResonanceData.sound _ _ _ _ h z hz

theorem resonanceAt_complete (z : ℂ) (hz : IsAlgebraic ℚ z) (k l : QP)
    (h : ∀ j : ℕ, Polynomial.aeval z k + (j : ℂ) * Polynomial.aeval z l ≠ 0) :
    ∃ n, resonanceAt (minpoly ℚ z) k l n = true := by
  obtain ⟨v,hv⟩ := exists_resonance_data z hz k l h
  exact ⟨Encodable.encode (encodeResonance v),by simpa [resonanceAt] using hv⟩

end Closure.PlanarC1AlgebraicEncoding
