module

public import Closure.PlanePolynomialSymbols
public import Closure.PlaneReflectDerivative
public import Mathlib.Algebra.Polynomial.Reverse

@[expose] public section

/-!
# The second projective chart

Reflection implements the interchange of the two homogeneous coordinates.
Its tangency order at zero is the multiplicity of the original tangency form
at infinity.
-/

namespace Closure.Plane

open Polynomial

noncomputable section

/-- Raising the homogeneous degree by one multiplies the reflection by `X`. -/
theorem reflect_raise (p : Polynomial ℂ) (N : ℕ) (hp : p.natDegree ≤ N) :
    reflect (N + 1) p = X * reflect N p := by
  have h := reflect_mul p (1 : Polynomial ℂ) hp
    (show (1 : Polynomial ℂ).natDegree ≤ 1 by simp)
  simpa [reflect_one, mul_comm] using h

/-- Reflection turns multiplication by `X` into a one-step degree shift. -/
theorem reflect_X_mul (p : Polynomial ℂ) (N : ℕ) (hp : p.natDegree ≤ N) :
    reflect (N + 1) (X * p) = reflect N p := by
  have h := reflect_mul (X : Polynomial ℂ) p
    (show (X : Polynomial ℂ).natDegree ≤ 1 by simp) hp
  simpa [Nat.add_comm, reflect_one_X] using h

theorem natTrailingDegree_reflect (p : Polynomial ℂ) (N : ℕ)
    (hp : p.natDegree ≤ N) (hp0 : p ≠ 0) :
    (reflect N p).natTrailingDegree = N - p.natDegree := by
  have hcoeff : (reflect N p).coeff (N - p.natDegree) ≠ 0 := by
    rw [coeff_reflect, revAt_le (Nat.sub_le N p.natDegree), Nat.sub_sub_self hp]
    simpa only [coeff_natDegree] using (leadingCoeff_ne_zero.mpr hp0)
  apply le_antisymm (natTrailingDegree_le_of_ne_zero hcoeff)
  by_contra hn
  have hi : (reflect N p).natTrailingDegree < N - p.natDegree :=
    Nat.lt_of_not_ge hn
  have hiN : (reflect N p).natTrailingDegree ≤ N := by omega
  have hindex : p.natDegree < N - (reflect N p).natTrailingDegree := by omega
  have hz : (reflect N p).coeff (reflect N p).natTrailingDegree = 0 := by
    rw [coeff_reflect, revAt_le hiN]
    exact coeff_eq_zero_of_natDegree_lt hindex
  exact (coeff_natTrailingDegree_ne_zero.mpr ((reflect_eq_zero_iff).not.mpr hp0)) hz

/-- Reflecting a product one degree above the sum inserts one factor X. -/
theorem reflect_mul_raise (p q : Polynomial ℂ) (N M : ℕ)
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ M) :
    reflect (N + M + 1) (p * q) = X * (reflect N p * reflect M q) := by
  rw [reflect_raise (p*q) (N+M) (natDegree_mul_le.trans (Nat.add_le_add hp hq)),
    reflect_mul p q hp hq]

namespace ChartField

/-- Interchange y and z in a homogeneous field. -/
def swap (F : ChartField) : ChartField where
  mu := F.mu
  mu_pos := F.mu_pos
  p := reflect (F.mu + 1) F.q
  q := reflect (F.mu + 1) F.p
  ne_zero := by
    rcases F.ne_zero with hp | hq
    · exact Or.inr (reflect_eq_zero_iff.not.mpr hp)
    · exact Or.inl (reflect_eq_zero_iff.not.mpr hq)

@[simp] theorem swap_mu (F : ChartField) : F.swap.mu = F.mu := rfl
@[simp] theorem swap_p (F : ChartField) : F.swap.p = reflect (F.mu+1) F.q := rfl
@[simp] theorem swap_q (F : ChartField) : F.swap.q = reflect (F.mu+1) F.p := rfl

@[simp] theorem swap_swap_p (F : ChartField) : F.swap.swap.p = F.p := by
  simp [swap]

@[simp] theorem swap_swap_q (F : ChartField) : F.swap.swap.q = F.q := by
  simp [swap]

theorem swap_degree_bound (F : ChartField)
    (hp : F.p.natDegree ≤ F.mu + 1) (hq : F.q.natDegree ≤ F.mu + 1) :
    F.swap.p.natDegree ≤ F.mu + 1 ∧ F.swap.q.natDegree ≤ F.mu + 1 := by
  constructor
  · exact natDegree_reflect_le.trans (max_le le_rfl hq)
  · exact natDegree_reflect_le.trans (max_le le_rfl hp)

theorem tangency_degree_bound (F : ChartField)
    (hp : F.p.natDegree ≤ F.mu + 1) (hq : F.q.natDegree ≤ F.mu + 1) :
    F.tangency.natDegree ≤ F.mu + 2 := by
  apply (natDegree_sub_le F.p F.second).trans
  apply max_le
  · omega
  · have hmul : (X * F.q).natDegree ≤ (X : Polynomial ℂ).natDegree + F.q.natDegree := natDegree_mul_le
    simp only [natDegree_X] at hmul
    change (X * F.q).natDegree ≤ _
    omega

theorem swap_tangency (F : ChartField)
    (hp : F.p.natDegree ≤ F.mu + 1) (hq : F.q.natDegree ≤ F.mu + 1) :
    F.swap.tangency = - reflect (F.mu + 2) F.tangency := by
  have hp' := reflect_raise F.p (F.mu+1) hp
  have hq' := reflect_X_mul F.q (F.mu+1) hq
  simp only [tangency, second, swap_p, swap_q, reflect_sub]
  rw [show F.mu + 2 = (F.mu+1)+1 by omega, hp', hq']
  ring

theorem swap_tangency_ne_zero (F : ChartField)
    (hp : F.p.natDegree ≤ F.mu + 1) (hq : F.q.natDegree ≤ F.mu + 1)
    (h0 : F.tangency ≠ 0) : F.swap.tangency ≠ 0 := by
  rw [swap_tangency F hp hq, neg_ne_zero]
  exact reflect_eq_zero_iff.not.mpr h0

/-- Multiplicity in the swapped chart is precisely the missing degree at infinity. -/
theorem swap_tangency_rootMultiplicity (F : ChartField)
    (hp : F.p.natDegree ≤ F.mu + 1) (hq : F.q.natDegree ≤ F.mu + 1)
    (h0 : F.tangency ≠ 0) :
    F.swap.tangency.rootMultiplicity 0 = F.mu + 2 - F.tangency.natDegree := by
  rw [rootMultiplicity_eq_natTrailingDegree', swap_tangency F hp hq,
    natTrailingDegree_neg]
  exact natTrailingDegree_reflect F.tangency (F.mu+2)
    (F.tangency_degree_bound hp hq) h0

/-- Reflection of the first bracket component equals the second swapped component. -/
theorem reflect_bracketP (F G : ChartField)
    (hp : F.p.natDegree ≤ F.mu+1) (hq : F.q.natDegree ≤ F.mu+1)
    (hr : G.p.natDegree ≤ G.mu+1) (hs : G.q.natDegree ≤ G.mu+1) :
    reflect (F.mu+G.mu+3) (bracketP F G) = X^2 * bracketQ F.swap G.swap := by
  have hdp : F.p.derivative.natDegree ≤ F.mu+1 :=
    (natDegree_derivative_le F.p).trans ((Nat.sub_le _ _).trans hp)
  have hdr : G.p.derivative.natDegree ≤ G.mu+1 :=
    (natDegree_derivative_le G.p).trans ((Nat.sub_le _ _).trans hr)
  have h1 : reflect (F.mu+G.mu+3) (F.tangency * G.p.derivative) =
      reflect (F.mu+2) F.tangency * reflect (G.mu+1) G.p.derivative := by
    simpa only [show (F.mu+2)+(G.mu+1)=F.mu+G.mu+3 by omega] using
      reflect_mul F.tangency G.p.derivative (F.tangency_degree_bound hp hq) hdr
  have h2 : reflect (F.mu+G.mu+3) (G.tangency * F.p.derivative) =
      reflect (G.mu+2) G.tangency * reflect (F.mu+1) F.p.derivative := by
    simpa only [show (G.mu+2)+(F.mu+1)=F.mu+G.mu+3 by omega] using
      reflect_mul G.tangency F.p.derivative (G.tangency_degree_bound hr hs) hdp
  have h3 : reflect (F.mu+G.mu+3) (F.q * G.p) =
      X * (reflect (F.mu+1) F.q * reflect (G.mu+1) G.p) := by
    simpa only [show (F.mu+1)+(G.mu+1)+1=F.mu+G.mu+3 by omega] using
      reflect_mul_raise F.q G.p (F.mu+1) (G.mu+1) hq hr
  have h4 : reflect (F.mu+G.mu+3) (G.q * F.p) =
      X * (reflect (G.mu+1) G.q * reflect (F.mu+1) F.p) := by
    simpa only [show (G.mu+1)+(F.mu+1)+1=F.mu+G.mu+3 by omega] using
      reflect_mul_raise G.q F.p (G.mu+1) (F.mu+1) hs hp
  have htF : reflect (F.mu+2) F.tangency = - F.swap.tangency := by
    rw [F.swap_tangency hp hq, neg_neg]
  have htG : reflect (G.mu+2) G.tangency = - G.swap.tangency := by
    rw [G.swap_tangency hr hs, neg_neg]
  have hdF := reflect_derivative_transform F.p (F.mu+1) hp
  have hdG := reflect_derivative_transform G.p (G.mu+1) hr
  change reflect (F.mu+G.mu+3)
    (F.tangency * G.p.derivative - G.tangency * F.p.derivative +
      C ((G.mu : ℂ)+1) * (F.q * G.p) - C ((F.mu : ℂ)+1) * (G.q * F.p)) = _
  rw [reflect_sub, reflect_add, reflect_sub, reflect_C_mul, reflect_C_mul,
    h1, h2, h3, h4, htF, htG]
  simp only [bracketQ, tangency, second, swap_p, swap_q, swap_mu,
    Nat.cast_add, Nat.cast_one, map_add, map_sub, map_one] at *
  linear_combination
    -(reflect (F.mu+1) F.q - X * reflect (F.mu+1) F.p) * hdG +
      (reflect (G.mu+1) G.q - X * reflect (G.mu+1) G.p) * hdF

/-- Reflection of the second bracket component equals the first swapped component. -/
theorem reflect_bracketQ (F G : ChartField)
    (hp : F.p.natDegree ≤ F.mu+1) (hq : F.q.natDegree ≤ F.mu+1)
    (hr : G.p.natDegree ≤ G.mu+1) (hs : G.q.natDegree ≤ G.mu+1) :
    reflect (F.mu+G.mu+3) (bracketQ F G) = X^2 * bracketP F.swap G.swap := by
  have hdq : F.q.derivative.natDegree ≤ F.mu+1 :=
    (natDegree_derivative_le F.q).trans ((Nat.sub_le _ _).trans hq)
  have hds : G.q.derivative.natDegree ≤ G.mu+1 :=
    (natDegree_derivative_le G.q).trans ((Nat.sub_le _ _).trans hs)
  have h1 : reflect (F.mu+G.mu+3) (F.tangency * G.q.derivative) =
      reflect (F.mu+2) F.tangency * reflect (G.mu+1) G.q.derivative := by
    simpa only [show (F.mu+2)+(G.mu+1)=F.mu+G.mu+3 by omega] using
      reflect_mul F.tangency G.q.derivative (F.tangency_degree_bound hp hq) hds
  have h2 : reflect (F.mu+G.mu+3) (G.tangency * F.q.derivative) =
      reflect (G.mu+2) G.tangency * reflect (F.mu+1) F.q.derivative := by
    simpa only [show (G.mu+2)+(F.mu+1)=F.mu+G.mu+3 by omega] using
      reflect_mul G.tangency F.q.derivative (G.tangency_degree_bound hr hs) hdq
  have h3 : reflect (F.mu+G.mu+3) (F.q * G.q) =
      X * (reflect (F.mu+1) F.q * reflect (G.mu+1) G.q) := by
    simpa only [show (F.mu+1)+(G.mu+1)+1=F.mu+G.mu+3 by omega] using
      reflect_mul_raise F.q G.q (F.mu+1) (G.mu+1) hq hs
  have htF : reflect (F.mu+2) F.tangency = - F.swap.tangency := by
    rw [F.swap_tangency hp hq, neg_neg]
  have htG : reflect (G.mu+2) G.tangency = - G.swap.tangency := by
    rw [G.swap_tangency hr hs, neg_neg]
  have hdF := reflect_derivative_transform F.q (F.mu+1) hq
  have hdG := reflect_derivative_transform G.q (G.mu+1) hs
  change reflect (F.mu+G.mu+3)
    (F.tangency * G.q.derivative - G.tangency * F.q.derivative +
      C ((G.mu : ℂ)-(F.mu : ℂ)) * (F.q * G.q)) = _
  rw [reflect_add, reflect_sub, reflect_C_mul, h1, h2, h3, htF, htG]
  simp only [bracketP, tangency, second, swap_p, swap_q, swap_mu,
    Nat.cast_add, Nat.cast_one, map_add, map_sub, map_one] at *
  linear_combination
    -(reflect (F.mu+1) F.q - X * reflect (F.mu+1) F.p) * hdG +
      (reflect (G.mu+1) G.q - X * reflect (G.mu+1) G.p) * hdF

/-- Swap commutes with the actual polynomial chart bracket. -/
theorem swap_bracket (F G Z : ChartField)
    (hp : F.p.natDegree ≤ F.mu+1) (hq : F.q.natDegree ≤ F.mu+1)
    (hr : G.p.natDegree ≤ G.mu+1) (hs : G.q.natDegree ≤ G.mu+1)
    (hzp : Z.p.natDegree ≤ Z.mu+1) (hzq : Z.q.natDegree ≤ Z.mu+1)
    (hmu : Z.mu = F.mu+G.mu)
    (hP : Z.p = bracketP F G) (hQ : Z.q = bracketQ F G) :
    Z.swap.p = bracketP F.swap G.swap ∧
      Z.swap.q = bracketQ F.swap G.swap := by
  have refl_raise_two (p : Polynomial ℂ) (N : ℕ) (h : p.natDegree ≤ N) :
      reflect (N+2) p = X^2 * reflect N p := by
    rw [show N+2=(N+1)+1 by omega,
      reflect_raise p (N+1) (by omega), reflect_raise p N h]
    ring
  have hp' := reflect_bracketP F G hp hq hr hs
  have hq' := reflect_bracketQ F G hp hq hr hs
  rw [← hP] at hp'
  rw [← hQ] at hq'
  have hN : F.mu+G.mu+3 = (Z.mu+1)+2 := by omega
  rw [hN, refl_raise_two Z.p (Z.mu+1) hzp] at hp'
  rw [hN, refl_raise_two Z.q (Z.mu+1) hzq] at hq'
  exact ⟨mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero : (X : Polynomial ℂ) ≠ 0)) hq',
    mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero : (X : Polynomial ℂ) ≠ 0)) hp'⟩

end ChartField
end
end Closure.Plane
