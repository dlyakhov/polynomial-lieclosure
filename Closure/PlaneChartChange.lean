module

public import Closure.PlanePolynomialSymbols
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section

/-!
# Moving a finite tangency line to the chart origin

The coordinate change y' = y - a*z, z'=z induces t'=t-a.
Its action on both polynomial coefficients and their bracket is proved
directly. This identifies local tangency orders with root multiplicities.
-/

namespace Closure.Plane

open Polynomial

noncomputable section

namespace ChartField

/-- The pushforward under y' = y - a*z in the chart t=y/z. -/
def translate (F : ChartField) (a : ℂ) : ChartField where
  mu := F.mu
  mu_pos := F.mu_pos
  p := (F.p - C a * F.q).comp (X + C a)
  q := F.q.comp (X + C a)
  ne_zero := by
    by_contra hn
    push Not at hn
    have hq : F.q = 0 := comp_X_add_C_eq_zero_iff.mp hn.2
    have hp : F.p = 0 := by
      have hp' := comp_X_add_C_eq_zero_iff.mp hn.1
      simpa [hq] using hp'
    exact F.ne_zero.elim (fun h => h hp) (fun h => h hq)

@[simp] theorem translate_mu (F : ChartField) (a : ℂ) :
    (F.translate a).mu = F.mu := rfl

theorem translate_tangency (F : ChartField) (a : ℂ) :
    (F.translate a).tangency = F.tangency.comp (X + C a) := by
  simp only [translate, tangency, second, sub_comp, mul_comp, C_comp, X_comp]
  ring

/-- Root multiplicity at the chosen point is the new origin multiplicity. -/
theorem translate_tangency_multiplicity (F : ChartField) (a : ℂ) :
    (F.translate a).tangency.rootMultiplicity 0 = F.tangency.rootMultiplicity a := by
  rw [translate_tangency]
  exact (rootMultiplicity_eq_rootMultiplicity (p := F.tangency) (t := a)).symm

theorem translate_bracketP (F G : ChartField) (a : ℂ) :
    bracketP (F.translate a) (G.translate a) =
      (bracketP F G - C a * bracketQ F G).comp (X + C a) := by
  simp only [translate, bracketP, bracketQ, second, sub_comp, add_comp,
    mul_comp, C_comp, X_comp, one_comp, derivative_mul,
    derivative_comp, derivative_X, derivative_C,
    zero_mul, zero_add, one_mul, add_zero, map_add, map_sub, map_one]
  ring

theorem translate_bracketQ (F G : ChartField) (a : ℂ) :
    bracketQ (F.translate a) (G.translate a) =
      (bracketQ F G).comp (X + C a) := by
  simp only [translate, bracketQ, second, sub_comp, add_comp,
    mul_comp, C_comp, X_comp,
    derivative_comp, derivative_add, derivative_X, derivative_C,
    one_mul, add_zero]
  ring

theorem translated_bracket (F G Z : ChartField) (a : ℂ)
    (hp : Z.p = bracketP F G) (hq : Z.q = bracketQ F G) :
    (Z.translate a).p = bracketP (F.translate a) (G.translate a) ∧
      (Z.translate a).q = bracketQ (F.translate a) (G.translate a) := by
  constructor
  · rw [translate_bracketP]
    change (Z.p - C a * Z.q).comp _ = _
    rw [hp, hq]
  · rw [translate_bracketQ]
    change Z.q.comp _ = _
    rw [hq]

theorem translate_tangency_nonradial_multiplicity (F : ChartField) (a : ℂ)
    (h : Symbol.Nonradial (F.translate a).symbol) :
    (F.tangency.rootMultiplicity a : ℤ) = (F.translate a).symbol.w + 1 := by
  rw [← translate_tangency_multiplicity]
  exact (F.translate a).tangency_multiplicity h

end ChartField
end
end Closure.Plane
