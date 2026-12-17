module

public import Closure.ExecutablePolynomialDivision
public import Closure.RationalResidueRootTest
public import Mathlib.RingTheory.Multiplicity

@[expose] public section

/-!
# Executable extraction of a prescribed monic polynomial factor

`strip q p` repeatedly divides by the prescribed polynomial `q`, with the
explicit fuel `p.natDegree + 1`.  For a monic divisor of positive degree this
fuel suffices: every nonzero exact quotient has strictly smaller degree.
The resulting exponent is exactly `multiplicity q p`; irreducibility is not
required for this extraction.  Zero input and invalid divisors are totalized
by returning `(0, p)`.  Every definition in this module is executable.
-/

namespace Closure.ExecutablePolynomialMultiplicity

open Polynomial
open Closure.RationalResidueRoot

/-- The admissibility check excludes zero, units, and nonmonic divisors. -/
def validDivisor (q : ℚ[X]) : Bool :=
  decide (q.leadingCoeff = 1 ∧ 0 < q.natDegree)

theorem validDivisor_iff (q : ℚ[X]) :
    validDivisor q = true ↔ q.Monic ∧ 0 < q.natDegree := by
  simp only [validDivisor, decide_eq_true_eq, Polynomial.Monic]

/-- A structurally recursive extraction loop.  Each successful step consumes
one unit of fuel, so the function terminates on all inputs. -/
def stripAux (q : ℚ[X]) : ℕ → ℚ[X] → ℕ × ℚ[X]
  | 0, p => (0, p)
  | fuel + 1, p =>
      if zeroTest p then (0, p)
      else if zeroTest (ExecutablePolynomial.modByMonic p q) then
        let result := stripAux q fuel (ExecutablePolynomial.divByMonic p q)
        (result.1 + 1, result.2)
      else (0, p)

/-- Extract the largest power of a given admissible divisor.  The bound on
the iteration count is computed from the supplied polynomial degree. -/
def strip (q p : ℚ[X]) : ℕ × ℚ[X] :=
  if validDivisor q then stripAux q (p.natDegree + 1) p else (0, p)

theorem strip_of_valid (q p : ℚ[X]) (hq : q.Monic) (hdeg : 0 < q.natDegree) :
    strip q p = stripAux q (p.natDegree + 1) p := by
  simp only [strip, (validDivisor_iff q).mpr ⟨hq, hdeg⟩, ite_true]

theorem strip_of_invalid (q p : ℚ[X]) (hvalid : validDivisor q = false) :
    strip q p = (0, p) := by
  simp only [strip, hvalid, Bool.false_eq_true, ite_false]

theorem stripAux_zero (q : ℚ[X]) (fuel : ℕ) : stripAux q fuel 0 = (0, 0) := by
  cases fuel with
  | zero => rfl
  | succ n => simp only [stripAux, (zeroTest_iff 0).mpr rfl, ite_true]

@[simp] theorem strip_zero (q : ℚ[X]) : strip q 0 = (0, 0) := by
  simp only [strip, stripAux_zero, ite_self]

@[simp] theorem strip_zero_left (p : ℚ[X]) : strip 0 p = (0, p) := by
  apply strip_of_invalid
  simp [validDivisor]

@[simp] theorem strip_one_left (p : ℚ[X]) : strip 1 p = (0, p) := by
  apply strip_of_invalid
  simp [validDivisor]

theorem strip_of_not_monic (q p : ℚ[X]) (hq : ¬q.Monic) : strip q p = (0, p) := by
  apply strip_of_invalid
  apply Bool.eq_false_iff.mpr
  intro hv
  exact hq ((validDivisor_iff q).mp hv).1

/-- A successful executable remainder test certifies the exact quotient. -/
theorem divide_step_factorization (q p : ℚ[X]) (hq : q.Monic)
    (hrem : zeroTest (ExecutablePolynomial.modByMonic p q) = true) :
    p = q * ExecutablePolynomial.divByMonic p q := by
  have hm : p %ₘ q = 0 := by
    rw [← ExecutablePolynomial.modByMonic_eq p q hq]
    exact (zeroTest_iff _).mp hrem
  rw [ExecutablePolynomial.divByMonic_eq p q hq]
  have h := Polynomial.modByMonic_add_div p q
  rw [hm, zero_add] at h
  exact h.symm

theorem quotient_ne_zero (q p : ℚ[X]) (hq : q.Monic) (hp : p ≠ 0)
    (hrem : zeroTest (ExecutablePolynomial.modByMonic p q) = true) :
    ExecutablePolynomial.divByMonic p q ≠ 0 := by
  intro hz
  have h := divide_step_factorization q p hq hrem
  rw [hz, mul_zero] at h
  exact hp h

/-- The strict decrease that makes the prescribed fuel sufficient. -/
theorem quotient_natDegree_lt (q p : ℚ[X]) (hq : q.Monic)
    (hdeg : 0 < q.natDegree) (hp : p ≠ 0)
    (hrem : zeroTest (ExecutablePolynomial.modByMonic p q) = true) :
    (ExecutablePolynomial.divByMonic p q).natDegree < p.natDegree := by
  have hdiv : q ∣ p := ⟨_, divide_step_factorization q p hq hrem⟩
  have hle := Polynomial.natDegree_le_of_dvd hdiv hp
  rw [ExecutablePolynomial.divByMonic_eq p q hq, Polynomial.natDegree_divByMonic p hq]
  omega

theorem stripAux_factorization (q p : ℚ[X]) (hq : q.Monic) (fuel : ℕ) :
    p = q ^ (stripAux q fuel p).1 * (stripAux q fuel p).2 := by
  induction fuel generalizing p with
  | zero => simp only [stripAux, pow_zero, one_mul]
  | succ fuel ih =>
      by_cases hp0 : zeroTest p = true
      · simp only [stripAux, hp0, ite_true, pow_zero, one_mul]
      · by_cases hrem : zeroTest (ExecutablePolynomial.modByMonic p q) = true
        · simp only [stripAux, hp0, hrem, ite_true]
          calc
            p = q * ExecutablePolynomial.divByMonic p q :=
              divide_step_factorization q p hq hrem
            _ = q * (q ^ (stripAux q fuel (ExecutablePolynomial.divByMonic p q)).1 *
                (stripAux q fuel (ExecutablePolynomial.divByMonic p q)).2) :=
              congrArg (fun v : ℚ[X] => q * v) (ih (ExecutablePolynomial.divByMonic p q))
            _ = q ^ ((stripAux q fuel (ExecutablePolynomial.divByMonic p q)).1 + 1) *
                (stripAux q fuel (ExecutablePolynomial.divByMonic p q)).2 := by
              rw [pow_succ']
              exact (mul_assoc _ _ _).symm
        · simp only [stripAux, hp0, hrem, Bool.false_eq_true, ite_false, pow_zero, one_mul]

/-- With enough fuel the returned cofactor is no longer divisible by `q`. -/
theorem stripAux_remainder_not_dvd (q p : ℚ[X]) (hq : q.Monic)
    (hdeg : 0 < q.natDegree) (hp : p ≠ 0) (fuel : ℕ) (hfuel : p.natDegree < fuel) :
    ¬ q ∣ (stripAux q fuel p).2 := by
  induction fuel generalizing p with
  | zero => omega
  | succ fuel ih =>
      have hp0 : ¬ zeroTest p = true := fun h => hp ((zeroTest_iff p).mp h)
      by_cases hrem : zeroTest (ExecutablePolynomial.modByMonic p q) = true
      · simp only [stripAux, hp0, hrem, ite_true]
        have hlt := quotient_natDegree_lt q p hq hdeg hp hrem
        exact ih _ (quotient_ne_zero q p hq hp hrem) (by omega)
      · simp only [stripAux, hp0, hrem]
        intro hdvd
        apply hrem
        apply (zeroTest_iff _).mpr
        rw [ExecutablePolynomial.modByMonic_eq p q hq]
        exact (Polynomial.modByMonic_eq_zero_iff_dvd hq).mpr hdvd

/-- The factorization identity is valid even for zero input and rejected divisors. -/
theorem strip_factorization (q p : ℚ[X]) :
    p = q ^ (strip q p).1 * (strip q p).2 := by
  by_cases hv : validDivisor q = true
  · have hq := ((validDivisor_iff q).mp hv).1
    simp only [strip, hv, ite_true]
    exact stripAux_factorization q p hq _
  · simp only [strip, hv, Bool.false_eq_true, ite_false, pow_zero, one_mul]

theorem strip_remainder_not_dvd (q p : ℚ[X]) (hq : q.Monic)
    (hdeg : 0 < q.natDegree) (hp : p ≠ 0) : ¬ q ∣ (strip q p).2 := by
  rw [strip_of_valid q p hq hdeg]
  exact stripAux_remainder_not_dvd q p hq hdeg hp _ (Nat.lt_succ_self _)

theorem strip_remainder_ne_zero (q p : ℚ[X]) (hp : p ≠ 0) :
    (strip q p).2 ≠ 0 := by
  intro hz
  have h := strip_factorization q p
  rw [hz, mul_zero] at h
  exact hp h

/-- The executable exponent agrees with Mathlib multiplicity, including the
zero input convention.  The divisor may be reducible. -/
theorem strip_multiplicity (q p : ℚ[X]) (hq : q.Monic) (hdeg : 0 < q.natDegree) :
    (strip q p).1 = multiplicity q p := by
  by_cases hp : p = 0
  · subst p
    simp only [strip_zero, multiplicity_zero_right]
  · symm
    apply multiplicity_eq_of_dvd_of_not_dvd
    · exact ⟨_, strip_factorization q p⟩
    · intro hdvd
      apply strip_remainder_not_dvd q p hq hdeg hp
      have h : q ^ ((strip q p).1 + 1) ∣ q ^ (strip q p).1 * (strip q p).2 := by
        simpa only [← strip_factorization q p] using hdvd
      rw [pow_succ] at h
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ hq.ne_zero)).mp h

/-- The number of extracted factors is at most the initial polynomial degree. -/
theorem strip_exponent_le_degree (q p : ℚ[X]) : (strip q p).1 ≤ p.natDegree := by
  by_cases hp : p = 0
  · subst p
    simp
  by_cases hv : validDivisor q = true
  · obtain ⟨hq, hdeg⟩ := (validDivisor_iff q).mp hv
    have hdiv : q ^ (strip q p).1 ∣ p := ⟨_, strip_factorization q p⟩
    have hle := Polynomial.natDegree_le_of_dvd hdiv hp
    rw [Polynomial.natDegree_pow] at hle
    exact (Nat.le_mul_of_pos_right _ hdeg).trans hle
  · simp only [strip, hv]
    exact Nat.zero_le _

end Closure.ExecutablePolynomialMultiplicity
