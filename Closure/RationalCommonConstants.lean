module

public import Closure.GenericParameters
public import Mathlib.RingTheory.Localization.NumDen
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

/-!
# Common constants of the two rational partial derivatives

This file works in the actual fraction field of the bivariate polynomial
ring. Reduced fractions and strict degree decrease under nonzero partial
derivatives show that both numerator and denominator are constant.
-/

namespace Closure.Generic

open MvPolynomial

noncomputable section

variable {k : Type*} [Field k]

/-- Every nonzero partial derivative strictly lowers total degree. -/
theorem totalDegree_pderiv_lt {σ : Type*} (p : MvPolynomial σ k) (i : σ)
    (h : pderiv i p ≠ 0) : (pderiv i p).totalDegree < p.totalDegree := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup (pderiv i p).support
    (MvPolynomial.support_nonempty.mpr h) (fun m => m.degree)
  have hcoef : p.coeff (m + Finsupp.single i 1) ≠ 0 := by
    have hd := MvPolynomial.mem_support_iff.mp hm
    rw [coeff_pderiv] at hd
    exact left_ne_zero_of_mul hd
  have hm' : m + Finsupp.single i 1 ∈ p.support :=
    MvPolynomial.mem_support_iff.mpr hcoef
  have hdeg := le_totalDegree hm'
  change (m + Finsupp.single i 1).degree ≤ p.totalDegree at hdeg
  rw [map_add, Finsupp.degree_single] at hdeg
  change (pderiv i p).totalDegree = m.degree at hmax
  omega

/-- If a polynomial divides its partial derivative, that derivative is zero. -/
theorem pderiv_eq_zero_of_dvd {σ : Type*} (p : MvPolynomial σ k) (i : σ)
    (h : p ∣ pderiv i p) : pderiv i p = 0 := by
  by_contra hn
  have hle := totalDegree_le_of_dvd_of_isDomain h hn
  have hlt := totalDegree_pderiv_lt p i hn
  omega

/-- In characteristic zero, a polynomial with zero gradient is constant. -/
theorem polynomial_eq_C_of_pderiv_eq_zero [CharZero k] {σ : Type*}
    (p : MvPolynomial σ k) (h : ∀ i : σ, pderiv i p = 0) :
    p = C (p.coeff 0) := by
  classical
  ext m
  by_cases hm : m = 0
  · subst m
    simp
  · have hi : ∃ i : σ, m i ≠ 0 := by
      by_contra hn
      apply hm
      ext i
      have hn' : ∀ j : σ, m j = 0 := by simpa only [not_exists, not_not] using hn
      exact hn' i
    obtain ⟨i, hi⟩ := hi
    have hm' : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
      Finsupp.sub_add_single_one_cancel hi
    have hd := congrArg (fun q : MvPolynomial σ k => q.coeff (m - Finsupp.single i 1)) (h i)
    rw [coeff_pderiv, hm'] at hd
    let r : ℕ := (m - Finsupp.single i 1 : σ →₀ ℕ) i
    have hi' : (r : k) + 1 ≠ 0 := by
      have hn : r + 1 ≠ 0 := Nat.succ_ne_zero r
      have hc : ((r + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr hn
      simpa only [Nat.cast_add, Nat.cast_one] using hc
    have hz : p.coeff m = 0 := (mul_eq_zero.mp hd).resolve_right hi'
    simp only [coeff_C, ite_eq_right (Ne.symm hm), hz]

/-- The common kernel of the two partial derivatives in k(x,y) is exactly k. -/
theorem rational_common_constants_iff [CharZero k] (u : ParamField k) :
    (∀ i : Fin 2, parameterPartial k i u = 0) ↔
      ∃ c : k, algebraMap k (ParamField k) c = u := by
  constructor
  · intro hu
    let A : ParamRing k := IsFractionRing.num (ParamRing k) u
    let B : ParamRing k := IsFractionRing.den (ParamRing k) u
    have hB : B ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den (ParamRing k) u).property
    have hred : IsRelPrime A B := IsFractionRing.num_den_reduced (ParamRing k) u
    have hrep : parameterEmbedding k A / parameterEmbedding k B = u :=
      IsFractionRing.mk'_num_den' (ParamRing k) u
    have hBe : parameterEmbedding k B ≠ 0 := by
      intro hz
      exact hB ((parameterEmbedding_injective k) (by simpa only [map_zero] using hz))
    have hmul : u * parameterEmbedding k B = parameterEmbedding k A := by
      rw [← hrep, div_mul_cancel₀ _ hBe]
    have hcross (i : Fin 2) : A * pderiv i B = B * pderiv i A := by
      have hd := congrArg (parameterPartial k i) hmul
      simp only [Derivation.leibniz, smul_eq_mul, hu i, parameterPartial_embedding,
        mul_zero, add_zero] at hd
      apply parameterEmbedding_injective k
      rw [map_mul, map_mul, ← hmul, ← hd]
      ring
    have hdB (i : Fin 2) : pderiv i B = 0 := by
      apply pderiv_eq_zero_of_dvd B i
      apply hred.symm.dvd_of_dvd_mul_left
      rw [hcross i]
      exact dvd_mul_right B (pderiv i A)
    have hdA (i : Fin 2) : pderiv i A = 0 := by
      have hh := hcross i
      rw [hdB i, mul_zero] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left hB
    have hAeq := polynomial_eq_C_of_pderiv_eq_zero A hdA
    have hBeq := polynomial_eq_C_of_pderiv_eq_zero B hdB
    refine ⟨A.coeff 0 / B.coeff 0, ?_⟩
    rw [hAeq, hBeq] at hrep
    have hC (c : k) : parameterEmbedding k (C c) = algebraMap k (ParamField k) c :=
      (parameterEmbedding k).commutes c
    rw [hC, hC] at hrep
    simpa only [map_div₀] using hrep
  · rintro ⟨c, rfl⟩ i
    simp

/-- Every rational function outside the ground field has a nonzero partial derivative. -/
theorem exists_parameterPartial_ne_zero_of_not_constant [CharZero k]
    (u : ParamField k) (hu : ¬ ∃ c : k, algebraMap k (ParamField k) c = u) :
    ∃ i : Fin 2, parameterPartial k i u ≠ 0 := by
  by_contra hn
  apply hu
  apply (rational_common_constants_iff u).mp
  simpa only [not_exists, not_not] using hn

end
end Closure.Generic
