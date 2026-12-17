module

public import Closure.PlaneSymbols
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Prod

@[expose] public section

/-!
# Nonvanishing of the monomial adjoint chain

The only algebraic input is the explicit rank-one recurrence.  The theorem
`Symbol.Witness.chain_ne_zero` is the nonvanishing assertion used by the local
symbol witness.  A separate geometric statement is needed to identify this
chain with leading terms of polynomial vector-field commutators.
-/

namespace Closure.Plane

section RankOne

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A scalar operator with a rank-one correction. -/
def rankOneStep (ell : V →ₗ[K] K) (U : V) (a : K) (v : V) : V :=
  a • v - ell v • U

/-- The two scalar factors governing injectivity of the rank-one step. -/
theorem rankOneStep_ne_zero (ell : V →ₗ[K] K) (U v : V) (a : K)
    (ha : a ≠ 0) (hb : a - ell U ≠ 0) (hv : v ≠ 0) :
    rankOneStep ell U a v ≠ 0 := by
  intro h
  have he : (a - ell U) * ell v = 0 := by
    have ht := congrArg ell h
    simp only [rankOneStep, map_sub, map_smul, map_zero, smul_eq_mul] at ht
    linear_combination ht
  have hell : ell v = 0 := (mul_eq_zero.mp he).resolve_left hb
  have hz : a • v = 0 := by simpa [rankOneStep, hell] using h
  apply hv
  have hcancel := congrArg (fun w : V => a⁻¹ • w) hz
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul, smul_zero] using hcancel

/-- The coefficient recurrence for an iterated monomial bracket. -/
def adjointChain (ell : V →ₗ[K] K) (U V₀ : V) (kappa : K) : ℕ → V
  | 0 => V₀
  | n + 1 => rankOneStep ell U (kappa + (n : K) * ell U)
      (adjointChain ell U V₀ kappa n)

@[simp] theorem adjointChain_zero (ell : V →ₗ[K] K) (U V₀ : V) (kappa : K) :
    adjointChain ell U V₀ kappa 0 = V₀ := rfl

@[simp] theorem adjointChain_succ (ell : V →ₗ[K] K) (U V₀ : V)
    (kappa : K) (n : ℕ) :
    adjointChain ell U V₀ kappa (n+1) =
      rankOneStep ell U (kappa + (n : K) * ell U)
        (adjointChain ell U V₀ kappa n) := rfl

/-- Once the first bracket is nonzero, nonresonance prevents all later zeros. -/
theorem adjointChain_succ_ne_zero (ell : V →ₗ[K] K) (U V₀ : V) (kappa : K)
    (hfirst : adjointChain ell U V₀ kappa 1 ≠ 0)
    (hnonres : ∀ j : ℕ, kappa + (j : K) * ell U ≠ 0) :
    ∀ n : ℕ, adjointChain ell U V₀ kappa (n+1) ≠ 0 := by
  intro n
  induction n with
  | zero => exact hfirst
  | succ n ih =>
      rw [adjointChain_succ]
      apply rankOneStep_ne_zero ell U _ _ (hnonres (n+1)) _ ih
      have heq : kappa + ((n+1 : ℕ) : K) * ell U - ell U =
          kappa + (n : K) * ell U := by
        push_cast
        ring
      rw [heq]
      exact hnonres n

end RankOne

noncomputable section
namespace Symbol

/-- Dot product with the exponent of `A`. -/
def exponentPairing (A : Symbol) : (ℂ × ℂ) →ₗ[ℂ] ℂ where
  toFun v := (A.w : ℂ) * v.1 + ((A.mu : ℂ) - (A.w : ℂ)) * v.2
  map_add' v w := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' c v := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

def direction (A : Symbol) : ℂ × ℂ := (A.uy, A.uz)

@[simp] theorem pairing_direction (A B : Symbol) :
    exponentPairing A (direction B) = kappa B A := by
  simp only [exponentPairing, LinearMap.coe_mk, AddHom.coe_mk, direction, kappa]
  ring

/-- The exact sequence of coefficients for `ad_A^n B` at symbol level. -/
def chain (A B : Symbol) : ℕ → ℂ × ℂ :=
  adjointChain (exponentPairing A) (direction A) (direction B) (kappa A B)

@[simp] theorem chain_zero (A B : Symbol) : chain A B 0 = direction B := rfl

theorem chain_succ (A B : Symbol) (n : ℕ) :
    chain A B (n+1) =
      (kappa A B + (n : ℂ) * lambda A) • chain A B n -
        exponentPairing A (chain A B n) • direction A := by
  simp only [chain, adjointChain_succ, rankOneStep, pairing_direction, lambda]

theorem chain_one (A B : Symbol) : chain A B 1 = bracketVector A B := by
  rw [chain_succ, chain_zero, pairing_direction]
  ext <;> simp [direction, bracketVector, smul_eq_mul]

/-- A genuine symbol witness produces a nonzero coefficient at every iterate. -/
theorem Witness.chain_ne_zero {A B : Symbol} (h : Witness A B) (n : ℕ) :
    chain A B (n+1) ≠ 0 := by
  apply adjointChain_succ_ne_zero
  · change chain A B 1 ≠ 0
    rw [chain_one]
    exact mt (bracketZero_iff A B).mpr h.1
  · intro j
    simpa only [pairing_direction, lambda] using h.2 j

end Symbol
end
end Closure.Plane
