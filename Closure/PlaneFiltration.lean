module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Independence from increasing leading orders

A sequence whose first nonzero coefficients occur at strictly increasing
orders is linearly independent.  The formulation below permits vector-valued
coefficient extraction, so it applies directly to homogeneous vector-field
jets as well as to ordinary scalar polynomials.
-/

namespace Closure.Plane

section Filtration

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

/-- A triangular system of nonzero leading coefficients certifies independence. -/
theorem linearIndependent_of_triangular_extractors
    (v : ℕ → V) (extract : ℕ → V →ₗ[K] W)
    (hdiag : ∀ n : ℕ, extract n (v n) ≠ 0)
    (hupper : ∀ n m : ℕ, n < m → extract n (v m) = 0) :
    LinearIndependent K v := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c hsum i hi
  by_contra hci
  let t := s.filter (fun j => c j ≠ 0)
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  let n := t.min' ht
  have hnmem : n ∈ t := Finset.min'_mem t ht
  have hns : n ∈ s := (Finset.mem_filter.mp hnmem).1
  have hcn : c n ≠ 0 := (Finset.mem_filter.mp hnmem).2
  have hsum' : ∑ j ∈ s, c j • extract n (v j) = 0 := by
    simpa only [map_sum, map_smul, map_zero] using congrArg (extract n) hsum
  have hsingle : ∑ j ∈ s, c j • extract n (v j) = c n • extract n (v n) := by
    apply Finset.sum_eq_single n
    · intro j hj hjn
      by_cases hcj : c j = 0
      · simp [hcj]
      · have hjt : j ∈ t := Finset.mem_filter.mpr ⟨hj, hcj⟩
        have hle : n ≤ j := Finset.min'_le t j hjt
        have hlt : n < j := by omega
        rw [hupper n j hlt, smul_zero]
    · intro hn
      exact (hn hns).elim
  rw [hsingle] at hsum'
  have hcancel := congrArg (fun w : W => (c n)⁻¹ • w) hsum'
  have hz : extract n (v n) = 0 := by
    simpa only [smul_smul, inv_mul_cancel₀ hcn, one_smul, smul_zero] using hcancel
  exact hdiag n hz

/-- A triangular infinite sequence cannot lie in a finite-dimensional space. -/
theorem not_finiteDimensional_of_triangular_extractors
    (v : ℕ → V) (extract : ℕ → V →ₗ[K] W)
    (hdiag : ∀ n : ℕ, extract n (v n) ≠ 0)
    (hupper : ∀ n m : ℕ, n < m → extract n (v m) = 0) :
    ¬ FiniteDimensional K V := by
  intro hfinite
  letI : FiniteDimensional K V := hfinite
  have hli := linearIndependent_of_triangular_extractors v extract hdiag hupper
  have hcard := hli.lt_aleph0_of_finiteDimensional
  simpa using hcard

end Filtration
end Closure.Plane
