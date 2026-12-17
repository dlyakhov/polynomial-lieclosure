module

public import Closure.PlanarC1WordBridge
public import Closure.PlanarCertificateVerification

@[expose] public section

/-!
# Stage 36: small reflection lemmas for concrete rational C1 proofs

All generated certificates use ordinary kernel-checked proofs.  The
fraction field is used only to normalize polynomial identities; its
embedding is injective.  No external computation is asserted as an axiom.
-/

namespace Closure.PlanarC1.Concrete

open Closure.Generic Closure.Plane
open Closure.PlanarPolynomial

noncomputable section

/-- A concrete bivariate monomial with explicit rational coefficient. -/
def ratMonomial (i j : ℕ) (c : ℚ) : Closure.Generic.Poly ℚ :=
  MvPolynomial.C c * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j

theorem term_homogeneous (i j : ℕ) (c : ℚ) : (ratMonomial i j c).IsHomogeneous (i+j) := by
  exact (MvPolynomial.isHomogeneous_C_mul_X_pow c (0 : Fin 2) i).mul
    (MvPolynomial.isHomogeneous_X_pow (R := ℚ) (1 : Fin 2) j)

/-- Finite selection of a homogeneous degree, before any complex extension. -/
theorem component_term (n i j : ℕ) (c : ℚ) :
    MvPolynomial.homogeneousComponent n (ratMonomial i j c) =
      if n = i+j then ratMonomial i j c else 0 := by
  by_cases hn : n = i+j
  · rw [if_pos hn, hn]
    exact MvPolynomial.homogeneousComponent_eq_self (term_homogeneous i j c)
  · simp only [MvPolynomial.homogeneousComponent_of_mem (term_homogeneous i j c), if_neg hn]

/-- Algebraic normalization of rational coefficients in an injective field. -/
theorem poly_eq_of_fraction_eq (p q : Closure.Generic.Poly ℚ)
    (h : algebraMap (Closure.Generic.Poly ℚ) (FractionRing (Closure.Generic.Poly ℚ)) p =
      algebraMap (Closure.Generic.Poly ℚ) (FractionRing (Closure.Generic.Poly ℚ)) q) : p = q :=
  IsFractionRing.injective _ _ h

@[simp] theorem fraction_C (c : ℚ) :
    algebraMap (Closure.Generic.Poly ℚ) (FractionRing (Closure.Generic.Poly ℚ)) (MvPolynomial.C c) =
      (c : FractionRing (Closure.Generic.Poly ℚ)) := by
  let f : ℚ →+* FractionRing (Closure.Generic.Poly ℚ) :=
    (algebraMap (Closure.Generic.Poly ℚ) (FractionRing (Closure.Generic.Poly ℚ))).comp MvPolynomial.C
  change f c = _
  simpa only [Rat.cast_id] using map_ratCast f c

/-- The checked formula for a bracket on the two coordinate functions. -/
theorem bracket_coordinate (D E : PolyDer ℚ) (i : Fin 2) :
    ⁅D, E⁆ (MvPolynomial.X i) =
      (D (MvPolynomial.X 0) * MvPolynomial.pderiv 0 (E (MvPolynomial.X i)) +
       D (MvPolynomial.X 1) * MvPolynomial.pderiv 1 (E (MvPolynomial.X i))) -
      (E (MvPolynomial.X 0) * MvPolynomial.pderiv 0 (D (MvPolynomial.X i)) +
       E (MvPolynomial.X 1) * MvPolynomial.pderiv 1 (D (MvPolynomial.X i))) := by
  rw [Derivation.commutator_apply, Generic.derivation_apply_two D (E (MvPolynomial.X i)),
    Generic.derivation_apply_two E (D (MvPolynomial.X i))]

/-- A nonzero raw coefficient certifies a nonzero coordinate polynomial. -/
theorem polynomialValue_ne_zero_of_coefficient (p : BivariateData) (i j : ℕ)
    (h : ((decode p).coeff j).coeff i ≠ 0) : polynomialValue p ≠ 0 := by
  intro hz
  have he : decode p = 0 := (Polynomial.Bivariate.equivMvPolynomial ℚ).injective (by
    simpa only [polynomialValue, map_zero] using hz)
  exact h (by rw [he]; simp)

/-- Normalize the two representations of the rational embedding into ℂ. -/
theorem complex_rat (c : ℚ) : algebraMap ℚ ℂ c = (c : ℂ) := by
  simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ ℂ) c

/-- Dehomogenization of a rational monomial computes exactly its chart term. -/
theorem dehom_term (i j : ℕ) (c : ℚ) :
    Closure.Plane.dehom (MvPolynomial.map (algebraMap ℚ ℂ) (ratMonomial i j c)) =
      Polynomial.C (c : ℂ) * Polynomial.X ^ i := by
  simp only [ratMonomial, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
    Closure.Plane.dehom_C, Closure.Plane.dehom_X0, Closure.Plane.dehom_X1,
    one_pow, mul_one, complex_rat]

/-- A coefficient of the second chart numerator, including the endpoint n=0. -/
theorem second_coeff (F : Closure.Plane.ChartField) (n : ℕ) :
    F.second.coeff n = if n = 0 then 0 else F.q.coeff (n-1) := by
  cases n with
  | zero => simp [Closure.Plane.ChartField.second]
  | succ n => simp [Closure.Plane.ChartField.second, Polynomial.coeff_X_mul]

/-- Reflection in a concrete degree; the out-of-range case is not omitted. -/
theorem reflect_coeff (p : Polynomial ℂ) (N n : ℕ) :
    (Polynomial.reflect N p).coeff n = p.coeff (if n ≤ N then N-n else n) := by
  rw [Polynomial.coeff_reflect]
  by_cases hn : n ≤ N
  · rw [if_pos hn, Polynomial.revAt_le hn]
  · rw [if_neg hn, Polynomial.revAt_eq_self_of_lt (by omega)]

end
end Closure.PlanarC1.Concrete
