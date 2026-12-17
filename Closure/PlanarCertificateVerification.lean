module

public import Closure.PlanarMultiplierCertificates

@[expose] public section

/-!
# Kernel reduction lemmas for generated exact coefficient certificates

Abstract polynomial support and degree need not reduce by `decide`. Generated
proofs use these semantic identities to expand finite coefficient rows, then
check polynomial equalities with `ring`. Nonzero claims retain an explicit
nonzero coefficient witness. All executable checkers remain unchanged.
-/

namespace Closure.PlanarCertificateVerification

open Polynomial
open scoped Polynomial.Bivariate
open Closure.PlanarPolynomial
open Closure.PlanarDirectionTests
open Closure.PlanarMultiplierCertificates

@[simp] theorem polynomialOfList_nil : RationalInfinityInput.polynomialOfList [] = 0 := by
  apply Polynomial.ext
  intro i
  simp

@[simp] theorem polynomialOfList_cons (c : ℚ) (cs : List ℚ) :
    RationalInfinityInput.polynomialOfList (c :: cs) =
      Polynomial.C c + Polynomial.X * RationalInfinityInput.polynomialOfList cs := by
  apply Polynomial.ext
  intro i
  cases i with
  | zero => simp
  | succ i => simp [Polynomial.coeff_X_mul]

theorem polynomialOfList_ne_zero_of_getD (cs : List ℚ) (i : ℕ)
    (h : cs.getD i 0 ≠ 0) : RationalInfinityInput.polynomialOfList cs ≠ 0 := by
  intro hz
  have hi := congrArg (fun p : ℚ[X] => p.coeff i) hz
  exact h (by simpa using hi)

theorem fieldZero_eq_true_iff_components (d : FieldData) :
    fieldZero d = true ↔ decode d.p = 0 ∧ decode d.q = 0 := by
  simp only [fieldZero, Bool.and_eq_true, polynomialZero_eq_true_iff_decode]

theorem field_nonzero_of_p_coefficient (d : FieldData) (i j : ℕ)
    (h : ((decode d.p).coeff j).coeff i ≠ 0) : d.value ≠ 0 := by
  intro hz
  have hp := ((fieldZero_eq_true_iff_components d).mp ((fieldZero_eq_true_iff d).mpr hz)).1
  simp [hp] at h

theorem field_nonzero_of_q_coefficient (d : FieldData) (i j : ℕ)
    (h : ((decode d.q).coeff j).coeff i ≠ 0) : d.value ≠ 0 := by
  intro hz
  have hq := ((fieldZero_eq_true_iff_components d).mp ((fieldZero_eq_true_iff d).mpr hz)).2
  simp [hq] at h

/-- Polynomial scalar equality reduced to the two nested polynomial components. -/
theorem tangentCoefficientTest_eq_true_iff_components (v d : FieldData) (f : BivariateData) :
    tangentCoefficientTest v d f = true ↔
      decode d.p = decode f * decode v.p ∧ decode d.q = decode f * decode v.q := by
  simp only [tangentCoefficientTest, fieldZero_eq_true_iff_components, FieldData.sub,
    PlanarPrimitiveFactor.multiply, decode_sub, decode_mul, sub_eq_zero]

/-- Bracket scalar equality reduced to exact polynomial component identities. -/
theorem normalizerCoefficientTest_eq_true_iff_components (d v : FieldData) (a : BivariateData) :
    normalizerCoefficientTest d v a = true ↔
      decode (d.act v.p) - decode (v.act d.p) = decode a * decode v.p ∧
      decode (d.act v.q) - decode (v.act d.q) = decode a * decode v.q := by
  simp only [normalizerCoefficientTest, tangentCoefficientTest_eq_true_iff_components,
    FieldData.bracket, decode_sub]

/-- A component action leaves only finite-row differentiation in `x`. -/
theorem decode_act (d : FieldData) (f : BivariateData) :
    decode (d.act f) = decode d.p * decode (dx f) + decode d.q * (decode f).derivative := by
  simp only [FieldData.act, decode_add, decode_mul, decode_dy]

@[simp] theorem decode_dx_nil : decode (dx []) = 0 := rfl

@[simp] theorem decode_dx_cons (f : ℚ[X]) (fs : BivariateData) :
    decode (dx (f :: fs)) = Polynomial.C f.derivative + Polynomial.X * decode (dx fs) := by
  simp only [dx, List.map_cons, decode_cons, ExecutablePolynomial.derivative_eq]

/-- An injective field embedding lets `ring` normalize rational coefficients
without treating each embedded rational as a separate polynomial atom. -/
theorem bivariate_eq_of_fraction_eq (p q : ℚ[X][Y])
    (h : algebraMap ℚ[X][Y] (FractionRing ℚ[X][Y]) p =
      algebraMap ℚ[X][Y] (FractionRing ℚ[X][Y]) q) : p = q :=
  IsFractionRing.injective ℚ[X][Y] (FractionRing ℚ[X][Y]) h

@[simp] theorem fraction_C_C (r : ℚ) :
    algebraMap ℚ[X][Y] (FractionRing ℚ[X][Y]) (Polynomial.C (Polynomial.C r)) =
      (r : FractionRing ℚ[X][Y]) := by
  let φ : ℚ →+* FractionRing ℚ[X][Y] :=
    (algebraMap ℚ[X][Y] (FractionRing ℚ[X][Y])).comp (Polynomial.C.comp Polynomial.C)
  change φ r = (r : FractionRing ℚ[X][Y])
  simpa only [Rat.cast_id] using map_ratCast φ r

end Closure.PlanarCertificateVerification
