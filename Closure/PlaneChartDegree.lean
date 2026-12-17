module

public import Closure.PlanePolynomialSymbols
public import Closure.PlaneComplexDichotomy

@[expose] public section

namespace Closure.Plane

open Polynomial

noncomputable section

namespace ChartField

/-- Exactly the degree conditions that make the chart represent a homogeneous
polynomial vector field of degree `mu + 1`. -/
def PolynomialChart (F : ChartField) : Prop :=
  F.p.natDegree ≤ F.mu + 1 ∧ F.q.natDegree ≤ F.mu + 1

theorem tangency_degree_le (F : ChartField) (h : F.PolynomialChart) :
    F.tangency.natDegree ≤ F.mu + 2 := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact h.1.trans (by omega)
  · change (X * F.q).natDegree ≤ F.mu + 2
    apply natDegree_mul_le.trans
    rw [natDegree_X]
    have := h.2
    omega

theorem weighted_complement_degree (p : Polynomial ℂ) (m : ℕ)
    (hp : p.natDegree ≤ m + 1) :
    (C ((m : ℂ) + 1) * p - eulerDerivative p).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_sub, coeff_C_mul, coeff_eulerDerivative]
  by_cases heq : n = m + 1
  · subst n
    push_cast
    ring
  · have hnp : p.natDegree < n := by omega
    rw [coeff_eq_zero_of_natDegree_lt hnp]
    ring

theorem derivative_degree (p : Polynomial ℂ) (m : ℕ)
    (hp : p.natDegree ≤ m + 1) : p.derivative.natDegree ≤ m := by
  have h := natDegree_derivative_le p
  omega

theorem bracket_degree (F G : ChartField)
    (hF : F.PolynomialChart) (hG : G.PolynomialChart) :
    (bracketP F G).natDegree ≤ F.mu + G.mu + 1 ∧
      (bracketQ F G).natDegree ≤ F.mu + G.mu + 1 := by
  have main : ∀ p q r s : Polynomial ℂ,
      p.natDegree ≤ F.mu + 1 → q.natDegree ≤ F.mu + 1 →
      r.natDegree ≤ G.mu + 1 → s.natDegree ≤ G.mu + 1 →
      (p * s.derivative - r * q.derivative +
        F.q * (C ((G.mu : ℂ) + 1) * s - eulerDerivative s) -
        G.q * (C ((F.mu : ℂ) + 1) * q - eulerDerivative q)).natDegree ≤
          F.mu + G.mu + 1 := by
    intro p q r s hp hq hr hs
    have hps : (p * s.derivative).natDegree ≤ F.mu + G.mu + 1 :=
      natDegree_mul_le.trans (by have := derivative_degree s G.mu hs; omega)
    have hrq : (r * q.derivative).natDegree ≤ F.mu + G.mu + 1 :=
      natDegree_mul_le.trans (by have := derivative_degree q F.mu hq; omega)
    have hqs : (F.q * (C ((G.mu : ℂ) + 1) * s - eulerDerivative s)).natDegree ≤
        F.mu + G.mu + 1 :=
      natDegree_mul_le.trans (by
        have := weighted_complement_degree s G.mu hs
        have := hF.2
        omega)
    have hsq : (G.q * (C ((F.mu : ℂ) + 1) * q - eulerDerivative q)).natDegree ≤
        F.mu + G.mu + 1 :=
      natDegree_mul_le.trans (by
        have := weighted_complement_degree q F.mu hq
        have := hG.2
        omega)
    exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le
        ((natDegree_sub_le _ _).trans (max_le hps hrq)) hqs)) hsq)
  constructor
  · have heq : bracketP F G = F.p * G.p.derivative - G.p * F.p.derivative +
        F.q * (C ((G.mu : ℂ) + 1) * G.p - eulerDerivative G.p) -
        G.q * (C ((F.mu : ℂ) + 1) * F.p - eulerDerivative F.p) := by
      simp only [bracketP, second, eulerDerivative]
      ring
    rw [heq]
    exact main F.p F.p G.p G.p hF.1 hF.1 hG.1 hG.1
  · have heq : bracketQ F G = F.p * G.q.derivative - G.p * F.q.derivative +
        F.q * (C ((G.mu : ℂ) + 1) * G.q - eulerDerivative G.q) -
        G.q * (C ((F.mu : ℂ) + 1) * F.q - eulerDerivative F.q) := by
      simp only [bracketQ, second, eulerDerivative, map_sub, map_add]
      ring
    rw [heq]
    exact main F.p F.q G.p G.q hF.1 hF.2 hG.1 hG.2

theorem symbol_bracketData (F G Z : ChartField)
    (hm : Z.mu = F.mu + G.mu)
    (hp : Z.p = bracketP F G) (hq : Z.q = bracketQ F G) :
    Symbol.BracketData F.symbol G.symbol Z.symbol := by
  obtain ⟨hz, hn⟩ := bracket_symbol_laws F G Z hp hq
  exact ⟨hm, hz, fun h => (hn h).1⟩

end ChartField

end
end Closure.Plane
