module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! # Normalized kernel vectors for a singular bordered matrix -/

namespace Closure.Wronskian

noncomputable section

open Matrix

variable {F : Type*} [Field F]

/-- A singular matrix with an invertible leading block has a kernel vector
whose final coordinate is one. -/
theorem normalized_kernel_last {n : ℕ}
    (M : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (hsmall : (M.submatrix Fin.castSucc Fin.castSucc).det ≠ 0)
    (hdet : M.det = 0) :
    ∃ c : Fin (n+1) → F, c (Fin.last n) = 1 ∧ M *ᵥ c = 0 := by
  obtain ⟨b,hb,hMb⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hlast : b (Fin.last n) ≠ 0 := by
    intro hzero
    have hker : M.submatrix Fin.castSucc Fin.castSucc *ᵥ
        (fun j => b (Fin.castSucc j)) = 0 := by
      ext i
      have hi := congrFun hMb (Fin.castSucc i)
      simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
        hzero, mul_zero, add_zero, Pi.zero_apply, Matrix.submatrix_apply] using hi
    have hbsmall := Matrix.eq_zero_of_mulVec_eq_zero hsmall hker
    apply hb
    funext j
    exact Fin.lastCases hzero (fun j => congrFun hbsmall j) j
  refine ⟨(b (Fin.last n))⁻¹ • b, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hlast]
  · rw [Matrix.mulVec_smul, hMb, smul_zero]

end
end Closure.Wronskian
