module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Tactic

@[expose] public section

/-!
# Closure under one linear operator

The orbit closure of a subspace is the linear span of every nonnegative
power of the operator applied to that subspace. No local finiteness,
finite-dimensionality, or algorithmic oracle is assumed here.
-/

namespace Closure.SingleOperator

noncomputable section

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- The least subspace containing `W` and stable under `T`. -/
def orbitClosure (T : Module.End k M) (W : Submodule k M) : Submodule k M :=
  Submodule.span k {z | ∃ n : ℕ, ∃ w ∈ W, z = (T ^ n) w}

/-- Stability means that applying the operator preserves membership. -/
def Stable (T : Module.End k M) (W : Submodule k M) : Prop :=
  ∀ w ∈ W, T w ∈ W

theorem pow_mem_orbitClosure (T : Module.End k M) (W : Submodule k M)
    (n : ℕ) {w : M} (hw : w ∈ W) : (T ^ n) w ∈ orbitClosure T W :=
  Submodule.subset_span ⟨n, w, hw, rfl⟩

theorem le_orbitClosure (T : Module.End k M) (W : Submodule k M) :
    W ≤ orbitClosure T W := by
  intro w hw
  simpa using pow_mem_orbitClosure T W 0 hw

theorem orbitClosure_mono (T : Module.End k M) {U W : Submodule k M}
    (hUW : U ≤ W) : orbitClosure T U ≤ orbitClosure T W := by
  apply Submodule.span_le.mpr
  rintro z ⟨n,w,hw,rfl⟩
  exact pow_mem_orbitClosure T W n (hUW hw)

theorem pow_mem_of_stable (T : Module.End k M) (W : Submodule k M)
    (hW : Stable T W) (n : ℕ) {w : M} (hw : w ∈ W) : (T ^ n) w ∈ W := by
  induction n with
  | zero => simpa using hw
  | succ n ih => simpa only [pow_succ', Module.End.mul_apply] using hW _ ih

theorem orbitClosure_stable (T : Module.End k M) (W : Submodule k M) :
    Stable T (orbitClosure T W) := by
  have hle : orbitClosure T W ≤ (orbitClosure T W).comap T := by
    apply Submodule.span_le.mpr
    rintro z ⟨n,w,hw,rfl⟩
    change T ((T ^ n) w) ∈ orbitClosure T W
    simpa only [pow_succ', Module.End.mul_apply] using
      pow_mem_orbitClosure T W (n+1) hw
  intro w hw
  exact hle hw

theorem orbitClosure_le_of_stable (T : Module.End k M) (W U : Submodule k M)
    (hWU : W ≤ U) (hU : Stable T U) : orbitClosure T W ≤ U := by
  apply Submodule.span_le.mpr
  rintro z ⟨n,w,hw,rfl⟩
  exact pow_mem_of_stable T U hU n (hWU hw)

theorem orbitClosure_eq_of_stable (T : Module.End k M) (W : Submodule k M)
    (hW : Stable T W) : orbitClosure T W = W :=
  le_antisymm (orbitClosure_le_of_stable T W W le_rfl hW) (le_orbitClosure T W)

@[simp] theorem orbitClosure_idem (T : Module.End k M) (W : Submodule k M) :
    orbitClosure T (orbitClosure T W) = orbitClosure T W :=
  orbitClosure_eq_of_stable T _ (orbitClosure_stable T W)

theorem orbitClosure_eq_iff_stable (T : Module.End k M) (W : Submodule k M) :
    orbitClosure T W = W ↔ Stable T W := by
  constructor
  · intro h
    rw [← h]
    exact orbitClosure_stable T W
  · exact orbitClosure_eq_of_stable T W

/-- It suffices to test the powers of a spanning set, not every vector
in its linear span. No stability hypothesis about the target is needed. -/
theorem orbitClosure_span_le_iff (T : Module.End k M) (R : Set M)
    (U : Submodule k M) :
    orbitClosure T (Submodule.span k R) ≤ U ↔
      ∀ r ∈ R, ∀ n : ℕ, (T ^ n) r ∈ U := by
  constructor
  · intro h r hr n
    exact h (pow_mem_orbitClosure T _ n (Submodule.subset_span hr))
  · intro h
    apply Submodule.span_le.mpr
    rintro z ⟨n,w,hw,rfl⟩
    have hspan : Submodule.span k R ≤ U.comap (T ^ n) := by
      apply Submodule.span_le.mpr
      intro r hr
      exact h r hr n
    exact hspan hw

/-- Orbit closure commutes with replacing a seed set by its linear span. -/
theorem orbitClosure_span (T : Module.End k M) (R : Set M) :
    orbitClosure T (Submodule.span k R) =
      Submodule.span k {z | ∃ n : ℕ, ∃ r ∈ R, z = (T ^ n) r} := by
  apply le_antisymm
  · apply (orbitClosure_span_le_iff T R _).mpr
    intro r hr n
    exact Submodule.subset_span ⟨n,r,hr,rfl⟩
  · apply Submodule.span_le.mpr
    rintro z ⟨n,r,hr,rfl⟩
    exact pow_mem_orbitClosure T _ n (Submodule.subset_span hr)

theorem stable_sup (T : Module.End k M) (U W : Submodule k M)
    (hU : Stable T U) (hW : Stable T W) : Stable T (U ⊔ W) := by
  intro z hz
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add]
  exact (U ⊔ W).add_mem ((le_sup_left : U ≤ U ⊔ W) (hU u hu))
    ((le_sup_right : W ≤ U ⊔ W) (hW w hw))

@[simp] theorem orbitClosure_sup (T : Module.End k M) (U W : Submodule k M) :
    orbitClosure T (U ⊔ W) = orbitClosure T U ⊔ orbitClosure T W := by
  apply le_antisymm
  · apply orbitClosure_le_of_stable T (U ⊔ W)
    · exact sup_le (le_trans (le_orbitClosure T U) le_sup_left)
        (le_trans (le_orbitClosure T W) le_sup_right)
    · exact stable_sup T _ _ (orbitClosure_stable T U) (orbitClosure_stable T W)
  · exact sup_le (orbitClosure_mono T le_sup_left) (orbitClosure_mono T le_sup_right)

@[simp] theorem orbitClosure_bot (T : Module.End k M) :
    orbitClosure T (⊥ : Submodule k M) = ⊥ := by
  apply orbitClosure_eq_of_stable
  intro w hw
  have hw0 : w = 0 := hw
  simp [hw0]

end
end Closure.SingleOperator
