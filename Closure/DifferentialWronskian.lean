module

public import Closure.TangentConstants
public import Closure.DifferentialWronskianKernel

@[expose] public section

/-!
# The differential Wronskian criterion

The determinant of the first n derivative rows detects independence of n
elements over the actual field of constants of a derivation. The proof uses
only field algebra and differentiation of a normalized kernel relation.
-/

namespace Closure.Wronskian

noncomputable section

open Matrix Closure.Tangent

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

def wronskianMatrix (δ : Derivation k F F) {n : ℕ} (f : Fin n → F) :
    Matrix (Fin n) (Fin n) F := fun i j => (δ^[i.val]) (f j)

def wronskian (δ : Derivation k F F) {n : ℕ} (f : Fin n → F) : F :=
  (wronskianMatrix δ f).det

@[simp] theorem wronskianMatrix_apply (δ : Derivation k F F) {n : ℕ}
    (f : Fin n → F) (i j : Fin n) :
    wronskianMatrix δ f i j = (δ^[i.val]) (f j) := rfl

/-- Derivative jets are linear over the actual constants field. -/
def jetLinearMap (δ : Derivation k F F) (n : ℕ) :
    F →ₗ[constantsField δ] (Fin n → F) :=
  LinearMap.pi (fun i => (derivationOverConstants δ).toLinearMap ^ i.val)

@[simp] theorem jetLinearMap_apply (δ : Derivation k F F) (n : ℕ)
    (f : F) (i : Fin n) : jetLinearMap δ n f i = (δ^[i.val]) f := by
  exact Module.End.pow_apply (derivationOverConstants δ).toLinearMap i.val f

/-- Differentiation of two consecutive relations removes the derivative
of the family and leaves a relation between the coefficient derivatives. -/
theorem derivative_relation (δ : Derivation k F F) {ι : Type*} [Fintype ι]
    (f c : ι → F) (m : ℕ)
    (h0 : ∑ j, c j * (δ^[m]) (f j) = 0)
    (h1 : ∑ j, c j * (δ^[m+1]) (f j) = 0) :
    ∑ j, δ (c j) * (δ^[m]) (f j) = 0 := by
  have hprod : δ (∑ j, c j * (δ^[m]) (f j)) =
      (∑ j, δ (c j) * (δ^[m]) (f j)) +
        ∑ j, c j * (δ^[m+1]) (f j) := by
    rw [map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Derivation.leibniz]
    simp only [smul_eq_mul, Function.iterate_succ_apply']
    ring
  have h := congrArg δ h0
  rw [hprod, map_zero, h1, add_zero] at h
  exact h

theorem wronskian_ne_zero_of_linearIndependent (δ : Derivation k F F) :
    ∀ {n : ℕ} (f : Fin n → F), LinearIndependent (constantsField δ) f →
      wronskian δ f ≠ 0 := by
  intro n
  induction n with
  | zero =>
      intro f hf
      simp [wronskian]
  | succ n ih =>
      intro f hf hzero
      have hprefix : LinearIndependent (constantsField δ)
          (fun j : Fin n => f (Fin.castSucc j)) :=
        hf.comp Fin.castSucc (Fin.castSucc_injective n)
      have hsmall : ((wronskianMatrix δ f).submatrix Fin.castSucc Fin.castSucc).det ≠ 0 :=
        ih (fun j : Fin n => f (Fin.castSucc j)) hprefix
      obtain ⟨c,hclast,hMc⟩ := normalized_kernel_last (wronskianMatrix δ f) hsmall hzero
      have hrow (i : Fin (n+1)) : ∑ j, c j * (δ^[i.val]) (f j) = 0 := by
        have h := congrFun hMc i
        simpa only [Matrix.mulVec, dotProduct, wronskianMatrix_apply,
          Pi.zero_apply, mul_comm] using h
      have hdeltaLast : δ (c (Fin.last n)) = 0 := by
        rw [hclast]
        exact δ.map_one_eq_zero
      have hdeltaSmall : (wronskianMatrix δ f).submatrix Fin.castSucc Fin.castSucc *ᵥ
          (fun j : Fin n => δ (c (Fin.castSucc j))) = 0 := by
        ext i
        have h := derivative_relation δ f c i.val (hrow (Fin.castSucc i)) (hrow i.succ)
        rw [Fin.sum_univ_castSucc] at h
        simpa only [hdeltaLast, zero_mul, add_zero, Matrix.mulVec, dotProduct,
          Matrix.submatrix_apply, wronskianMatrix_apply, Fin.val_castSucc,
          Pi.zero_apply, mul_comm] using h
      have hdeltaPrefix := Matrix.eq_zero_of_mulVec_eq_zero hsmall hdeltaSmall
      have hdelta (j : Fin (n+1)) : δ (c j) = 0 :=
        Fin.lastCases hdeltaLast (fun j => congrFun hdeltaPrefix j) j
      let a : Fin (n+1) → constantsField δ := fun j => ⟨c j,hdelta j⟩
      have ha : ∑ j, a j • f j = 0 := by
        change ∑ j, c j * f j = 0
        exact hrow 0
      have ha0 := (Fintype.linearIndependent_iff.mp hf) a ha (Fin.last n)
      have hc0 : c (Fin.last n) = 0 := congrArg (fun a : constantsField δ => (a : F)) ha0
      exact one_ne_zero (hclast.symm.trans hc0)

theorem linearIndependent_of_wronskian_ne_zero (δ : Derivation k F F)
    {n : ℕ} (f : Fin n → F) (hw : wronskian δ f ≠ 0) :
    LinearIndependent (constantsField δ) f := by
  have hcols : LinearIndependent F (wronskianMatrix δ f).col :=
    Matrix.mulVec_injective_iff.mp (Matrix.mulVec_injective_of_det_ne_zero hw)
  have hcolsK := hcols.restrict_scalars' (constantsField δ)
  apply LinearIndependent.of_comp (jetLinearMap δ n)
  have heq : (jetLinearMap δ n) ∘ f = (wronskianMatrix δ f).col := by
    funext j i
    exact jetLinearMap_apply δ n (f j) i
  rw [heq]
  exact hcolsK

/-- The full differential Wronskian criterion over the actual constants field.
No characteristic-zero hypothesis is needed for this field-theoretic statement. -/
theorem wronskian_ne_zero_iff_linearIndependent (δ : Derivation k F F)
    {n : ℕ} (f : Fin n → F) :
    wronskian δ f ≠ 0 ↔ LinearIndependent (constantsField δ) f :=
  ⟨linearIndependent_of_wronskian_ne_zero δ f,
    wronskian_ne_zero_of_linearIndependent δ f⟩

theorem wronskian_eq_zero_iff_not_linearIndependent (δ : Derivation k F F)
    {n : ℕ} (f : Fin n → F) :
    wronskian δ f = 0 ↔ ¬ LinearIndependent (constantsField δ) f := by
  simpa only [not_not] using not_congr (wronskian_ne_zero_iff_linearIndependent δ f)

end
end Closure.Wronskian
