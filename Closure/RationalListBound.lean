module

public import Closure.RationalFinitePlace
public import Closure.ExecutablePolynomial
public import Closure.RationalDenominatorAssembly
public import Closure.RationalBoundDecision
public import Closure.RationalInfinityCertificate

@[expose] public section

/-!
# Executable assembly from a finite list of local bounds

The list may contain repeated places and places absent from the input. Its
product remains a valid common denominator whenever the list covers the input
poles and the indicated multiplicity bounds hold. Repeated entries only enlarge
the product and the resulting dimension bound.
-/

namespace Closure.RationalListBound

open Polynomial UniqueFactorizationMonoid Closure.RationalPoleSupport
open Closure.CyclicOperators Closure.RationalFiniteInput

/-- The product of the bounded powers, computed by finite coefficient arithmetic. -/
def denominator : List (Place × ℕ) → ℚ[X]
  | [] => ExecutablePolynomial.one
  | e :: es => ExecutablePolynomial.mul
      (ExecutablePolynomial.pow e.1.polynomial e.2) (denominator es)

/-- The degree of the product, computed without expanding the product itself. -/
def degreeBound : List (Place × ℕ) → ℕ
  | [] => 0
  | e :: es => e.1.polynomial.natDegree * e.2 + degreeBound es

@[simp] theorem denominator_nil : denominator [] = 1 :=
  ExecutablePolynomial.one_eq

@[simp] theorem denominator_cons (e : Place × ℕ) (es : List (Place × ℕ)) :
    denominator (e :: es) = e.1.polynomial ^ e.2 * denominator es := by
  simp only [denominator, ExecutablePolynomial.mul_eq, ExecutablePolynomial.pow_eq]

@[simp] theorem degreeBound_nil : degreeBound [] = 0 := rfl

@[simp] theorem degreeBound_cons (e : Place × ℕ) (es : List (Place × ℕ)) :
    degreeBound (e :: es) = e.1.polynomial.natDegree * e.2 + degreeBound es := rfl

theorem denominator_ne_zero (es : List (Place × ℕ)) : denominator es ≠ 0 := by
  induction es with
  | nil => simp
  | cons e es ih =>
      rw [denominator_cons]
      exact mul_ne_zero (pow_ne_zero _ e.1.irreducible.ne_zero) ih

theorem denominator_natDegree (es : List (Place × ℕ)) :
    (denominator es).natDegree = degreeBound es := by
  induction es with
  | nil => simp
  | cons e es ih =>
      rw [denominator_cons, degreeBound_cons,
        Polynomial.natDegree_mul (pow_ne_zero _ e.1.irreducible.ne_zero)
          (denominator_ne_zero es), Polynomial.natDegree_pow, ih]
      rw [Nat.mul_comm e.2]

/-- Each listed bounded power divides the assembled product, even with duplicates. -/
theorem power_dvd_denominator (es : List (Place × ℕ))
    (e : Place × ℕ) (he : e ∈ es) : e.1.polynomial ^ e.2 ∣ denominator es := by
  induction es with
  | nil => simp at he
  | cons d es ih =>
      rw [denominator_cons]
      rcases List.mem_cons.mp he with h | h
      · subst e
        exact dvd_mul_right _ _
      · exact (ih h).trans (dvd_mul_left _ _)

/-- A cover and the local bounds force every supported normalized denominator to
 divide the executable product. No factorization procedure is used by the product. -/
theorem denom_dvd_of_cover (es : List (Place × ℕ)) (p : ℚ[X])
    (g : RatFunc ℚ) (hsupport : SupportedBy p g)
    (hcover : ∀ r : ℚ[X], Irreducible r → r ∣ p →
      ∃ e ∈ es, Associated r e.1.polynomial)
    (hbound : ∀ e ∈ es, multiplicity e.1.polynomial g.denom ≤ e.2) :
    g.denom ∣ denominator es := by
  classical
  apply (dvd_iff_multiplicity_le g.denom_ne_zero (denominator_ne_zero es)).mpr
  intro r hr
  by_cases hdiv : r ∣ g.denom
  · obtain ⟨e, he, hre⟩ := hcover r hr.irreducible
      (hsupport.irreducible_dvd hr.irreducible hdiv)
    have hm : multiplicity r g.denom = multiplicity e.1.polynomial g.denom :=
      multiplicity_eq_of_associated_left hre.symm
    have hpow : r ^ multiplicity r g.denom ∣ e.1.polynomial ^ e.2 := by
      apply pow_dvd_pow_of_dvd_of_le hre.dvd
      rw [hm]
      exact hbound e he
    exact (FiniteMultiplicity.of_prime_left hr
      (denominator_ne_zero es)).le_multiplicity_of_pow_dvd
        (hpow.trans (power_dvd_denominator es e he))
  · rw [multiplicity_eq_zero_of_not_dvd hdiv]
    exact Nat.zero_le _

noncomputable section
local instance ratFuncRationalAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

/-- Local multiplicity bounds and the infinity certificate put every finite
cyclic orbit in the assembled rational window. The window need not be invariant. -/
theorem cyclicSpan_le_window_of_cover (es : List (Place × ℕ)) (p : ℚ[X])
    (lam a f : RatFunc ℚ) (Binf : ℕ)
    (hsupport : ∀ g ∈ cyclicSpan (RationalDifferential.differentialOperator ℚ lam a) f,
      SupportedBy p g)
    (hcover : ∀ r : ℚ[X], Irreducible r → r ∣ p →
      ∃ e ∈ es, Associated r e.1.polynomial)
    (hbound : FiniteDimensional ℚ
        (cyclicSpan (RationalDifferential.differentialOperator ℚ lam a) f) →
      ∀ g ∈ cyclicSpan (RationalDifferential.differentialOperator ℚ lam a) f,
        ∀ e ∈ es, multiplicity e.1.polynomial g.denom ≤ e.2)
    (hinf : RationalInfinityCertificate.Certificate lam a f Binf)
    (hfin : FiniteDimensional ℚ
      (cyclicSpan (RationalDifferential.differentialOperator ℚ lam a) f)) :
    cyclicSpan (RationalDifferential.differentialOperator ℚ lam a) f ≤
      RationalWindows.rationalWindow (denominator es) (degreeBound es + Binf + 1) := by
  let _ := hfin
  apply RationalBoundDecision.cyclicSpan_le_window_of_denom_degree_bounds
    _ _ _ (denominator_ne_zero es)
  · intro g hg
    exact denom_dvd_of_cover es p g (hsupport g hg) hcover (hbound hfin g hg)
  · intro g hg hg0
    have hb := hinf.degree_bound lam a f Binf g hg hg0
    rw [denominator_natDegree]
    omega

/-- The fully assembled number is a dimension bound conditional only on the
finiteness of the orbit, once the displayed finite certificates are supplied. -/
theorem finrank_le_of_cover (es : List (Place × ℕ)) (p : ℚ[X])
    (lam a f : RatFunc ℚ) (Binf : ℕ)
    (hsupport : ∀ g ∈ cyclicSpan (RationalDifferential.differentialOperator ℚ lam a) f,
      SupportedBy p g)
    (hcover : ∀ r : ℚ[X], Irreducible r → r ∣ p →
      ∃ e ∈ es, Associated r e.1.polynomial)
    (hbound : FiniteDimensional ℚ
        (cyclicSpan (RationalDifferential.differentialOperator ℚ lam a) f) →
      ∀ g ∈ cyclicSpan (RationalDifferential.differentialOperator ℚ lam a) f,
        ∀ e ∈ es, multiplicity e.1.polynomial g.denom ≤ e.2)
    (hinf : RationalInfinityCertificate.Certificate lam a f Binf)
    (hfin : FiniteDimensional ℚ
      (cyclicSpan (RationalDifferential.differentialOperator ℚ lam a) f)) :
    Module.finrank ℚ (cyclicSpan (RationalDifferential.differentialOperator ℚ lam a) f) ≤
      degreeBound es + Binf + 1 := by
  let _ := RationalWindows.rationalWindow_finiteDimensional
    (denominator es) (degreeBound es + Binf + 1)
  exact (Submodule.finrank_mono
    (cyclicSpan_le_window_of_cover es p lam a f Binf hsupport hcover hbound hinf hfin)).trans
    (RationalWindows.rationalWindow_finrank_le _ _)

end
end Closure.RationalListBound
