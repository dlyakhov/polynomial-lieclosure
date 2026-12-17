module

public import Closure.PlaneTaylor
public import Closure.PlaneTranslation

@[expose] public section

/-!
# Taylor orders at an arbitrary affine point

The order and lowest part are computed after the actual substitution `x ↦ x+p`.
The lowest homogeneous part is a vector field in the displacement coordinates.
-/

namespace Closure.Plane

noncomputable section

def orderAt (p : Fin 2 → ℂ) (D : PlaneDerivation) : ℕ :=
  leadingOrder (pointTranslate p D)

def lowestPartAt (p : Fin 2 → ℂ) (D : PlaneDerivation) : PlaneDerivation :=
  leadingPart (pointTranslate p D)

def HasLeadingAt (p : Fin 2 → ℂ) (D : PlaneDerivation)
    (d : ℕ) (H : PlaneDerivation) : Prop :=
  HasLeading (pointTranslate p D) d H

theorem hasLeadingAt_order (p : Fin 2 → ℂ) {D : PlaneDerivation} (hD : D ≠ 0) :
    HasLeadingAt p D (orderAt p D) (lowestPartAt p D) := by
  apply hasLeading_order
  intro hz
  apply hD
  apply (pointTranslate p).injective
  change translatedDerivation p D = translatedDerivation p 0
  change translatedDerivation p D = 0 at hz
  rw [hz]
  apply Derivation.ext
  intro f
  simp

theorem HasLeadingAt.ne_zero {p : Fin 2 → ℂ} {D H : PlaneDerivation} {d : ℕ}
    (h : HasLeadingAt p D d H) : D ≠ 0 := by
  intro hz
  have := HasLeading.ne_zero h
  apply this
  rw [hz, map_zero]

theorem HasLeadingAt.order_eq {p : Fin 2 → ℂ} {D H : PlaneDerivation} {d : ℕ}
    (h : HasLeadingAt p D d H) : orderAt p D = d :=
  HasLeading.order_eq h

theorem HasLeadingAt.homogeneous {p : Fin 2 → ℂ} {D H : PlaneDerivation} {d : ℕ}
    (h : HasLeadingAt p D d H) (i : Fin 2) :
    (H (MvPolynomial.X i)).IsHomogeneous d :=
  HasLeading.homogeneous h i

theorem leading_bracket_at {p : Fin 2 → ℂ} {D E A B : PlaneDerivation} {a b : ℕ}
    (hD : HasLeadingAt p D a A) (hE : HasLeadingAt p E b B)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hbr : ⁅A, B⁆ ≠ 0) :
    HasLeadingAt p ⁅D, E⁆ (a + b - 1) ⁅A, B⁆ := by
  unfold HasLeadingAt
  rw [(pointTranslate p).map_lie]
  exact leading_bracket hD hE ha hb hbr

end
end Closure.Plane
