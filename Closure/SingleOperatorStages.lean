module

public import Closure.SingleOperatorClosure

@[expose] public section

/-!
# Finite stages of a single-operator orbit closure

One equality of consecutive stages proves exact stabilization. For a
finite-dimensional seed space, finite-dimensionality of the entire orbit
closure is equivalent to existence of such an equality. This theorem is
a positive stopping criterion, not a uniformly terminating negative test.
-/

namespace Closure.SingleOperator

noncomputable section

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- Stage `n` contains powers through `n`; the initial stage is `W`. -/
def orbitStage (T : Module.End k M) (W : Submodule k M) : ℕ → Submodule k M
  | 0 => W
  | n+1 => orbitStage T W n ⊔ (orbitStage T W n).map T

@[simp] theorem orbitStage_zero (T : Module.End k M) (W : Submodule k M) :
    orbitStage T W 0 = W := rfl

theorem orbitStage_succ (T : Module.End k M) (W : Submodule k M) (n : ℕ) :
    orbitStage T W (n+1) = orbitStage T W n ⊔ (orbitStage T W n).map T := rfl

theorem orbitStage_le_succ (T : Module.End k M) (W : Submodule k M) (n : ℕ) :
    orbitStage T W n ≤ orbitStage T W (n+1) := le_sup_left

theorem orbitStage_monotone (T : Module.End k M) (W : Submodule k M) :
    Monotone (orbitStage T W) :=
  monotone_nat_of_le_succ (orbitStage_le_succ T W)

theorem le_orbitStage (T : Module.End k M) (W : Submodule k M) (n : ℕ) :
    W ≤ orbitStage T W n :=
  orbitStage_monotone T W (Nat.zero_le n)

theorem orbitStage_le_orbitClosure (T : Module.End k M) (W : Submodule k M)
    (n : ℕ) : orbitStage T W n ≤ orbitClosure T W := by
  induction n with
  | zero => exact le_orbitClosure T W
  | succ n ih =>
      refine sup_le ih ?_
      rintro z ⟨w,hw,rfl⟩
      exact orbitClosure_stable T W w (ih hw)

theorem pow_mem_orbitStage (T : Module.End k M) (W : Submodule k M)
    (n : ℕ) {w : M} (hw : w ∈ W) : (T ^ n) w ∈ orbitStage T W n := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
      have hmem : T ((T ^ n) w) ∈ (orbitStage T W n).map T := ⟨_,ih,rfl⟩
      simpa only [pow_succ', Module.End.mul_apply] using
        (show (orbitStage T W n).map T ≤ orbitStage T W (n+1) from le_sup_right) hmem

/-- Every stage is finite dimensional when the seed space is. -/
theorem orbitStage_finiteDimensional (T : Module.End k M) (W : Submodule k M)
    [FiniteDimensional k W] (n : ℕ) : FiniteDimensional k (orbitStage T W n) := by
  induction n with
  | zero =>
      change FiniteDimensional k W
      infer_instance
  | succ n ih =>
      let _ : FiniteDimensional k (orbitStage T W n) := ih
      change FiniteDimensional k ↥(orbitStage T W n ⊔ (orbitStage T W n).map T)
      infer_instance

theorem orbitStage_stable_of_eq_succ (T : Module.End k M) (W : Submodule k M)
    (n : ℕ) (hstop : orbitStage T W n = orbitStage T W (n+1)) :
    Stable T (orbitStage T W n) := by
  intro w hw
  have hmem : T w ∈ (orbitStage T W n).map T := ⟨w,hw,rfl⟩
  have hs : T w ∈ orbitStage T W (n+1) :=
    (show (orbitStage T W n).map T ≤ orbitStage T W (n+1) from le_sup_right) hmem
  rwa [← hstop] at hs

/-- One stationary step identifies the entire orbit closure exactly. -/
theorem orbitClosure_eq_orbitStage_of_eq_succ (T : Module.End k M)
    (W : Submodule k M) (n : ℕ)
    (hstop : orbitStage T W n = orbitStage T W (n+1)) :
    orbitClosure T W = orbitStage T W n := by
  apply le_antisymm
  · exact orbitClosure_le_of_stable T W _ (le_orbitStage T W n)
      (orbitStage_stable_of_eq_succ T W n hstop)
  · exact orbitStage_le_orbitClosure T W n

theorem orbitStage_eq_of_eq_succ (T : Module.End k M) (W : Submodule k M)
    {n m : ℕ} (hnm : n ≤ m)
    (hstop : orbitStage T W n = orbitStage T W (n+1)) :
    orbitStage T W m = orbitStage T W n := by
  apply le_antisymm
  · rw [← orbitClosure_eq_orbitStage_of_eq_succ T W n hstop]
    exact orbitStage_le_orbitClosure T W m
  · exact orbitStage_monotone T W hnm

/-- A finite-dimensional orbit closure necessarily has a stationary stage.
The seed space need not be assumed finite dimensional separately. -/
theorem exists_orbitStage_eq_succ_of_finiteDimensional (T : Module.End k M)
    (W : Submodule k M) [FiniteDimensional k (orbitClosure T W)] :
    ∃ n : ℕ, orbitStage T W n = orbitStage T W (n+1) := by
  classical
  by_contra h
  have hne : ∀ n : ℕ, orbitStage T W n ≠ orbitStage T W (n+1) := by
    simpa only [not_exists] using h
  have hstrict : StrictMono (fun n => Module.finrank k (orbitStage T W n)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    let _ : FiniteDimensional k (orbitStage T W (n+1)) :=
      Submodule.finiteDimensional_of_le (orbitStage_le_orbitClosure T W (n+1))
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (orbitStage_le_succ T W n) (hne n))
  let N := Module.finrank k (orbitClosure T W)
  have hlower : N+1 ≤ Module.finrank k (orbitStage T W (N+1)) := hstrict.id_le (N+1)
  have hupper : Module.finrank k (orbitStage T W (N+1)) ≤ N :=
    Submodule.finrank_mono (orbitStage_le_orbitClosure T W (N+1))
  omega

/-- If the full orbit closure is finite dimensional, stabilization occurs
no later than its dimension. The bound is conditional on that dimension;
it does not supply an a priori bound from the input. -/
theorem orbitStage_finrank_eq_orbitClosure (T : Module.End k M)
    (W : Submodule k M) [FiniteDimensional k (orbitClosure T W)] :
    orbitStage T W (Module.finrank k (orbitClosure T W)) = orbitClosure T W := by
  classical
  let hex := exists_orbitStage_eq_succ_of_finiteDimensional T W
  let m := Nat.find hex
  have hm : orbitStage T W m = orbitStage T W (m+1) := Nat.find_spec hex
  have hbefore : ∀ n < m, orbitStage T W n ≠ orbitStage T W (n+1) := by
    intro n hn
    exact Nat.find_min hex hn
  have hlower : ∀ n : ℕ, n ≤ m → n ≤ Module.finrank k (orbitStage T W n) := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
        intro hn
        have hprev := ih (by omega)
        let _ : FiniteDimensional k (orbitStage T W (n+1)) :=
          Submodule.finiteDimensional_of_le (orbitStage_le_orbitClosure T W (n+1))
        have hstrict := Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne (orbitStage_le_succ T W n) (hbefore n (by omega)))
        omega
  have hbound : m ≤ Module.finrank k (orbitClosure T W) :=
    le_trans (hlower m le_rfl)
      (Submodule.finrank_mono (orbitStage_le_orbitClosure T W m))
  exact (orbitStage_eq_of_eq_succ T W hbound hm).trans
    (orbitClosure_eq_orbitStage_of_eq_succ T W m hm).symm

/-- A positive finite-stage certificate is equivalent to finite-dimensional
orbit closure when the initial subspace is finite dimensional. -/
theorem orbitClosure_finiteDimensional_iff_stabilizes (T : Module.End k M)
    (W : Submodule k M) [FiniteDimensional k W] :
    FiniteDimensional k (orbitClosure T W) ↔
      ∃ n : ℕ, orbitStage T W n = orbitStage T W (n+1) := by
  constructor
  · intro h
    let _ : FiniteDimensional k (orbitClosure T W) := h
    exact exists_orbitStage_eq_succ_of_finiteDimensional T W
  · rintro ⟨n,hstop⟩
    rw [orbitClosure_eq_orbitStage_of_eq_succ T W n hstop]
    exact orbitStage_finiteDimensional T W n

/-- Failure of stabilization at every stage proves infinitude, without
assuming anything about the dimension of the initial subspace. -/
theorem orbitClosure_not_finiteDimensional_of_ne_succ (T : Module.End k M)
    (W : Submodule k M)
    (hne : ∀ n : ℕ, orbitStage T W n ≠ orbitStage T W (n+1)) :
    ¬ FiniteDimensional k (orbitClosure T W) := by
  intro h
  let _ : FiniteDimensional k (orbitClosure T W) := h
  obtain ⟨n,hn⟩ := exists_orbitStage_eq_succ_of_finiteDimensional T W
  exact hne n hn

end
end Closure.SingleOperator
