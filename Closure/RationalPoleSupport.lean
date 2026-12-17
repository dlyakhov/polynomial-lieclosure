module

public import Closure.RationalDifferentialOperator

@[expose] public section

/-!
# No new finite poles under a rational first-order differential operator

`SupportedBy P f` says that the normalized denominator of `f` divides some
natural power of the polynomial `P`.  This is a statement about pole support,
not a uniform bound on the orders of the poles.  The proof uses the explicit
quotient rule for the actual derivative on `RatFunc k`.
-/

namespace Closure.RationalPoleSupport

noncomputable section

open Polynomial Closure.RationalDifferential

variable {k : Type*} [Field k]

/-- All finite poles of `f` are among the zeros of `P`, with no uniform
bound imposed on their orders. -/
def SupportedBy (P : k[X]) (f : RatFunc k) : Prop :=
  ∃ n : ℕ, f.denom ∣ P ^ n

/-- Differentiation can at most square the existing denominator. -/
theorem derivative_denom_dvd (f : RatFunc k) :
    (derivative k f).denom ∣ f.denom ^ 2 := by
  rw [derivative_num_denom]
  exact RatFunc.denom_div_dvd _ _

/-- A denominator bound for a single application of the operator. -/
theorem differentialOperator_denom_dvd (lam a f : RatFunc k) :
    (differentialOperator k lam a f).denom ∣
      (lam.denom * f.denom ^ 2) * (a.denom * f.denom) := by
  rw [differentialOperator_apply]
  exact (RatFunc.denom_add_dvd _ _).trans
    (mul_dvd_mul
      ((RatFunc.denom_mul_dvd _ _).trans
        (mul_dvd_mul_left _ (derivative_denom_dvd f)))
      (RatFunc.denom_mul_dvd _ _))

theorem supportedBy_of_denom_dvd {P : k[X]} {f : RatFunc k}
    (h : f.denom ∣ P) : SupportedBy P f := by
  exact ⟨1, by simpa only [pow_one] using h⟩

theorem SupportedBy.mono {P Q : k[X]} {f : RatFunc k}
    (hf : SupportedBy P f) (hPQ : P ∣ Q) : SupportedBy Q f := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨n, hn.trans (pow_dvd_pow_of_dvd hPQ n)⟩

@[simp] theorem supportedBy_zero (P : k[X]) : SupportedBy P (0 : RatFunc k) := by
  exact ⟨0, by simp⟩

@[simp] theorem supportedBy_one (P : k[X]) : SupportedBy P (1 : RatFunc k) := by
  exact ⟨0, by simp⟩

@[simp] theorem supportedBy_C (P : k[X]) (c : k) : SupportedBy P (RatFunc.C c) := by
  exact ⟨0, by simp⟩

theorem SupportedBy.add {P : k[X]} {f g : RatFunc k}
    (hf : SupportedBy P f) (hg : SupportedBy P g) : SupportedBy P (f + g) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  refine ⟨m + n, ?_⟩
  rw [pow_add]
  exact (RatFunc.denom_add_dvd f g).trans (mul_dvd_mul hm hn)

theorem SupportedBy.mul {P : k[X]} {f g : RatFunc k}
    (hf : SupportedBy P f) (hg : SupportedBy P g) : SupportedBy P (f * g) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  refine ⟨m + n, ?_⟩
  rw [pow_add]
  exact (RatFunc.denom_mul_dvd f g).trans (mul_dvd_mul hm hn)

theorem SupportedBy.smul {P : k[X]} {f : RatFunc k}
    (hf : SupportedBy P f) (c : k) : SupportedBy P (c • f) := by
  simpa only [Algebra.smul_def, RatFunc.algebraMap_eq_C] using
    (supportedBy_C P c).mul hf

theorem SupportedBy.derivative {P : k[X]} {f : RatFunc k}
    (hf : SupportedBy P f) : SupportedBy P (derivative k f) := by
  obtain ⟨n, hn⟩ := hf
  refine ⟨n * 2, ?_⟩
  rw [pow_mul]
  exact (derivative_denom_dvd f).trans (pow_dvd_pow_of_dvd hn 2)

theorem SupportedBy.differentialOperator {P : k[X]} {lam a f : RatFunc k}
    (hlam : SupportedBy P lam) (ha : SupportedBy P a) (hf : SupportedBy P f) :
    SupportedBy P (differentialOperator k lam a f) := by
  rw [differentialOperator_apply]
  exact (hlam.mul hf.derivative).add (ha.mul hf)

/-- Rational functions with this pole support form a vector subspace.
This space is generally infinite-dimensional. -/
def supportedSubmodule (P : k[X]) : Submodule k (RatFunc k) where
  carrier := {f | SupportedBy P f}
  zero_mem' := supportedBy_zero P
  add_mem' := fun hf hg => hf.add hg
  smul_mem' := fun c _ hf => hf.smul c

@[simp] theorem mem_supportedSubmodule (P : k[X]) (f : RatFunc k) :
    f ∈ supportedSubmodule P ↔ SupportedBy P f := Iff.rfl

/-- The power formulation implies the usual statement about irreducible
factors of the denominator. -/
theorem SupportedBy.irreducible_dvd {P q : k[X]} {f : RatFunc k}
    (hf : SupportedBy P f) (hq : Irreducible q) (hdiv : q ∣ f.denom) : q ∣ P := by
  obtain ⟨n, hn⟩ := hf
  exact hq.prime.dvd_of_dvd_pow (hdiv.trans hn)

/-- The same finite pole support contains every operator iterate. -/
theorem supportedBy_power {P : k[X]} {lam a g : RatFunc k}
    (hlam : SupportedBy P lam) (ha : SupportedBy P a) (hg : SupportedBy P g)
    (n : ℕ) : SupportedBy P (((differentialOperator k lam a) ^ n) g) := by
  induction n with
  | zero => simpa only [pow_zero, Module.End.one_apply] using hg
  | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hlam.differentialOperator ha ih

/-- A polynomial whose irreducible factors contain all possible finite poles. -/
def inputDenominator (lam a g : RatFunc k) : k[X] :=
  lam.denom * a.denom * g.denom

theorem inputDenominator_ne_zero (lam a g : RatFunc k) :
    inputDenominator lam a g ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero lam.denom_ne_zero a.denom_ne_zero) g.denom_ne_zero

theorem supportedBy_input_lam (lam a g : RatFunc k) :
    SupportedBy (inputDenominator lam a g) lam := by
  apply supportedBy_of_denom_dvd
  exact (dvd_mul_right lam.denom a.denom).trans (dvd_mul_right _ g.denom)

theorem supportedBy_input_a (lam a g : RatFunc k) :
    SupportedBy (inputDenominator lam a g) a := by
  apply supportedBy_of_denom_dvd
  exact (dvd_mul_left a.denom lam.denom).trans (dvd_mul_right _ g.denom)

theorem supportedBy_input_g (lam a g : RatFunc k) :
    SupportedBy (inputDenominator lam a g) g := by
  apply supportedBy_of_denom_dvd
  exact dvd_mul_left g.denom _

/-- Concrete no-new-finite-poles statement for arbitrary rational inputs. -/
theorem power_supportedBy_input (lam a g : RatFunc k) (n : ℕ) :
    SupportedBy (inputDenominator lam a g)
      (((differentialOperator k lam a) ^ n) g) :=
  supportedBy_power (supportedBy_input_lam lam a g)
    (supportedBy_input_a lam a g) (supportedBy_input_g lam a g) n

/-- Every irreducible factor of an iterate's denominator already occurs
in the denominator of one of the three inputs. -/
theorem irreducible_dvd_power_denom (lam a g : RatFunc k) (n : ℕ)
    {q : k[X]} (hq : Irreducible q)
    (hdiv : q ∣ (((differentialOperator k lam a) ^ n) g).denom) :
    q ∣ lam.denom ∨ q ∣ a.denom ∨ q ∣ g.denom := by
  have h := (power_supportedBy_input lam a g n).irreducible_dvd hq hdiv
  change q ∣ (lam.denom * a.denom) * g.denom at h
  rcases hq.prime.dvd_or_dvd h with hleft | hg
  · rcases hq.prime.dvd_or_dvd hleft with hlam | ha
    · exact Or.inl hlam
    · exact Or.inr (Or.inl ha)
  · exact Or.inr (Or.inr hg)

end
end Closure.RationalPoleSupport
