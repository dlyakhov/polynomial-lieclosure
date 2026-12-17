module

public import Closure.GenericMovingJet

@[expose] public section

/-!
# Scaling a rational direction

Changing a nonzero representative of a rational line does not change the
normalizer of that line.  The coefficient of proportionality acquires the
logarithmic derivative of the scaling factor.
-/

namespace Closure.Generic

noncomputable section

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

theorem coefficientBracket_smul_right (δ : Fin 2 → Derivation R K K)
    (U T : Fin 2 → K) (c : K) :
    coefficientBracket δ U (c • T) =
      (∑ i : Fin 2, U i * δ i c) • T + c • coefficientBracket δ U T := by
  funext j
  simp only [coefficientBracket, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, Fin.sum_univ_two, Derivation.leibniz]
  ring

theorem coefficientBracket_normalizes_smul (δ : Fin 2 → Derivation R K K)
    (U T : Fin 2 → K) (c : K) (hc : c ≠ 0)
    (h : ∃ a : K, coefficientBracket δ U T = a • T) :
    ∃ a : K, coefficientBracket δ U (c • T) = a • (c • T) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a + (∑ i : Fin 2, U i * δ i c) / c, ?_⟩
  rw [coefficientBracket_smul_right, ha]
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [← mul_assoc, add_mul, div_mul_cancel₀ _ hc]
  ring

end
end Closure.Generic
