module

public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Centralizer lines and the Killing form

If every nonzero element has a one-dimensional centralizer, every abelian
ideal has dimension at most one. For a nonzero member of such an ideal,
the adjoint operator has both kernel and image of dimension at most one.
Thus an algebra of dimension at least three has no nonzero abelian ideals.
Cartan's criterion yields a nondegenerate Killing form in characteristic zero.
-/

namespace Closure.RankThree

noncomputable section

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Every element commuting with a nonzero x is a scalar multiple of x. -/
def CentralizerLines : Prop :=
  ∀ x : L, x ≠ 0 → ∀ y : L, ⁅x,y⁆ = 0 → ∃ c : K, y = c • x

theorem abelianIdeal_eq_bot_of_centralizerLines [FiniteDimensional K L]
    (hdim : 3 ≤ Module.finrank K L) (hcent : CentralizerLines (K := K) (L := L))
    (I : LieIdeal K L) [IsLieAbelian I] : I = ⊥ := by
  rw [LieSubmodule.eq_bot_iff]
  intro e heI
  by_contra he
  have hIspan : I.toSubmodule ≤ Submodule.span K ({e} : Set L) := by
    intro y hy
    have hz : ⁅e,y⁆ = 0 :=
      congrArg (fun z : I => (z : L))
        (trivial_lie_zero I I (⟨e,heI⟩ : I) (⟨y,hy⟩ : I))
    obtain ⟨c,hc⟩ := hcent e he y hz
    exact Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩
  let T : L →ₗ[K] L := LieAlgebra.ad K L e
  have hker : LinearMap.ker T ≤ Submodule.span K ({e} : Set L) := by
    intro y hy
    obtain ⟨c,hc⟩ := hcent e he y hy
    exact Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩
  have hrange : LinearMap.range T ≤ I.toSubmodule := by
    rintro _ ⟨y,rfl⟩
    exact lie_mem_left K L I e y heI
  have hk := Submodule.finrank_mono hker
  have hr := Submodule.finrank_mono (hrange.trans hIspan)
  rw [finrank_span_singleton he] at hk hr
  have hsum := T.finrank_range_add_finrank_ker
  omega

/-- Centralizer lines in dimension at least three exclude the entire solvable radical. -/
theorem hasTrivialRadical_of_centralizerLines [FiniteDimensional K L]
    (hdim : 3 ≤ Module.finrank K L) (hcent : CentralizerLines (K := K) (L := L)) :
    LieAlgebra.HasTrivialRadical K L := by
  apply (LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals K L).mpr
  intro I hI
  let := hI
  exact abelianIdeal_eq_bot_of_centralizerLines hdim hcent I

/-- The structural input needed for descent by the Killing form. -/
theorem killingForm_nondegenerate_of_centralizerLines [CharZero K]
    [FiniteDimensional K L] (hdim : 3 ≤ Module.finrank K L)
    (hcent : CentralizerLines (K := K) (L := L)) :
    (killingForm K L).Nondegenerate := by
  let : LieAlgebra.HasTrivialRadical K L :=
    hasTrivialRadical_of_centralizerLines hdim hcent
  exact LieAlgebra.IsKilling.killingForm_nondegenerate K L

end
end Closure.RankThree
