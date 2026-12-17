module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Finite arithmetic certificates for algebraic C1 resonance ratios

An integer root of a polynomial with nonzero constant coefficient divides
that coefficient. Consequently a finite interval check excludes every
nonpositive integral root. Minimal polynomials show that this finite format
is complete for algebraic ratios; the minimal polynomial is used only in
the existence proof, not by the executable checker.
-/
namespace Closure.PlanarC1AlgebraicArithmetic
open Polynomial
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option Elab.async false

def integerEvaluationSum (p : Polynomial ℤ) (x : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => integerEvaluationSum p x n + p.coeff n * x^n

def integerEvaluate (p : Polynomial ℤ) (x : ℤ) : ℤ :=
  integerEvaluationSum p x (p.natDegree+1)

theorem integerEvaluationSum_eq (p : Polynomial ℤ) (x : ℤ) (n : ℕ) :
    integerEvaluationSum p x n = ∑ i ∈ Finset.range n, p.coeff i * x^i := by
  induction n with
  | zero => simp [integerEvaluationSum]
  | succ n ih => simp [integerEvaluationSum,ih,Finset.sum_range_succ]

@[simp] theorem integerEvaluate_eq (p : Polynomial ℤ) (x : ℤ) :
    integerEvaluate p x = p.eval x := by
  rw [integerEvaluate,integerEvaluationSum_eq,Polynomial.eval_eq_sum_range]

def integerResonanceCheck (p : Polynomial ℤ) : Bool :=
  (List.range ((p.coeff 0).natAbs + 1)).all fun j =>
    decide (integerEvaluate p (-(j : ℤ)) ≠ 0)

theorem integerResonanceCheck_iff (p : Polynomial ℤ) :
    integerResonanceCheck p = true ↔ ∀ j : ℕ, p.eval (-(j : ℤ)) ≠ 0 := by
  constructor
  · intro h
    have hf : ∀ j : ℕ, j < (p.coeff 0).natAbs + 1 → p.eval (-(j : ℤ)) ≠ 0 := by
      simpa only [integerResonanceCheck, List.all_eq_true, List.mem_range,
        decide_eq_true_eq,integerEvaluate_eq] using h
    have hp : p.coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simpa using hf 0 (by omega)
    intro j hj
    have hd : -(j : ℤ) ∣ p.coeff 0 := Polynomial.IsRoot.dvd_coeff_zero hj
    have hb : j ≤ (p.coeff 0).natAbs := by
      simpa using Int.natAbs_le_of_dvd_ne_zero hd hp
    exact hf j (by omega) hj
  · intro h
    simpa only [integerResonanceCheck, List.all_eq_true, List.mem_range,
      decide_eq_true_eq,integerEvaluate_eq] using
        (fun j (_ : j < (p.coeff 0).natAbs + 1) => h j)

/-- A finite integer check is enough to exclude all complex resonances. -/
theorem nonresonant_of_annihilator (k l : ℂ) (hl : l ≠ 0)
    (p : Polynomial ℤ) (hp : Polynomial.aeval (k / l) p = 0)
    (hc : integerResonanceCheck p = true) :
    ∀ j : ℕ, k + (j : ℂ) * l ≠ 0 := by
  intro j hj
  have he : k / l = -(j : ℂ) := by
    apply (div_eq_iff hl).mpr
    linear_combination hj
  have hz : p.eval (-(j : ℤ)) = 0 := by
    apply Int.cast_injective (α := ℂ)
    change (Int.castRingHom ℂ) (p.eval (-(j : ℤ))) = (Int.castRingHom ℂ) 0
    rw [← Polynomial.eval₂_at_apply, map_zero]
    simpa only [Polynomial.aeval_def, he, algebraMap_int_eq, map_neg,
      map_natCast] using hp
  exact (integerResonanceCheck_iff p).mp hc j hz

/-- A minimal polynomial cannot have a rational root unless the element
itself is that rational number. -/
theorem minpoly_eval_ne_zero (r : ℂ) (hr : IsAlgebraic ℚ r)
    (q : ℚ) (hne : r ≠ (q : ℂ)) : (minpoly ℚ r).eval q ≠ 0 := by
  intro hq
  have hi := hr.isIntegral
  have he : minpoly ℚ r = minpoly ℚ q :=
    (minpoly.eq_iff_aeval_eq_zero (minpoly.irreducible hi) (minpoly.monic hi)).mpr
      (by simpa using hq)
  have hroot := minpoly.aeval ℚ r
  rw [he, minpoly.eq_X_sub_C'] at hroot
  exact hne (sub_eq_zero.mp (by simpa using hroot))

/-- Every algebraic number avoiding the forbidden integers has a finite
integer-polynomial certificate. No irreducibility check is required from
the user or from the executable verifier. -/
theorem exists_checked_annihilator (r : ℂ) (hr : IsAlgebraic ℚ r)
    (hn : ∀ j : ℕ, r ≠ -(j : ℂ)) :
    ∃ p : Polynomial ℤ, Polynomial.aeval r p = 0 ∧ integerResonanceCheck p = true := by
  classical
  let m := minpoly ℚ r
  let p := IsLocalization.integerNormalization (nonZeroDivisors ℤ) m
  obtain ⟨a,ha,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) m
  have he' : p.map (algebraMap ℤ ℚ) = m * Polynomial.C (algebraMap ℤ ℚ a) := by
    rw [he, ← Int.cast_smul_eq_zsmul ℚ, Polynomial.smul_eq_C_mul, mul_comm]
    congr 2
  refine ⟨p,?_,(integerResonanceCheck_iff p).mpr ?_⟩
  · have hz : Polynomial.aeval r (m * Polynomial.C (algebraMap ℤ ℚ a)) = 0 := by
      simp [m,minpoly.aeval]
    rw [← he'] at hz
    simpa only [Polynomial.aeval_map_algebraMap] using hz
  · intro j hj
    have hpq : p.eval₂ (algebraMap ℤ ℚ) (-(j : ℚ)) = 0 := by
      have hh := Polynomial.eval₂_at_apply (p := p) (algebraMap ℤ ℚ) (-(j : ℤ))
      simpa only [map_neg, map_natCast, hj, map_zero] using hh
    have hrq : m.eval (-(j : ℚ)) ≠ 0 :=
      minpoly_eval_ne_zero r hr (-(j : ℚ)) (by simpa using hn j)
    have han : algebraMap ℤ ℚ a ≠ 0 := by
      exact (map_ne_zero_iff (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp ha)
    have hprod : m.eval (-(j : ℚ)) * algebraMap ℤ ℚ a = 0 := by
      rw [← Polynomial.eval_C (a := algebraMap ℤ ℚ a) (x := -(j : ℚ)), ← Polynomial.eval_mul,
        ← he', Polynomial.eval_map]
      exact hpq
    exact mul_ne_zero hrq han hprod

theorem nonresonance_iff_finite_certificate (k l : ℂ) (hl : l ≠ 0)
    (hr : IsAlgebraic ℚ (k/l)) :
    (∀ j : ℕ, k + (j : ℂ) * l ≠ 0) ↔
      ∃ p : Polynomial ℤ, Polynomial.aeval (k/l) p = 0 ∧
        integerResonanceCheck p = true := by
  constructor
  · intro h
    apply exists_checked_annihilator _ hr
    intro j hj
    apply h j
    have he := (div_eq_iff hl).mp hj
    linear_combination he
  · rintro ⟨p,hp,hc⟩
    exact nonresonant_of_annihilator k l hl p hp hc

end Closure.PlanarC1AlgebraicArithmetic
