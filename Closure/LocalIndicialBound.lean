module

public import Closure.SingleOperatorClosure
public import Closure.CyclicOperatorClosures
public import Mathlib.Data.Set.Finite.Lemmas

@[expose] public section

/-!
# Minimum order and an indicial root in a finite invariant space

Only elementary order properties are packaged here. The value assigned to
zero is irrelevant. A concrete rational or Laurent-series application must
prove these properties and the principal-order drop formula separately.
-/

namespace Closure.LocalIndicial

noncomputable section

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- An integer order on nonzero vectors, invariant under nonzero scalars
and nondecreasing under addition in the usual minimum sense. -/
structure IntegerOrder (k M : Type*) [Field k] [AddCommGroup M] [Module k M] where
  ord : M → ℤ
  smul_eq : ∀ (c : k) (f : M), c ≠ 0 → f ≠ 0 → ord (c • f) = ord f
  add_ge : ∀ (f g : M), f ≠ 0 → g ≠ 0 → f + g ≠ 0 →
    min (ord f) (ord g) ≤ ord (f + g)

namespace IntegerOrder

variable (v : IntegerOrder k M)

/-- The vectors of order at least `s`, together with zero. -/
def atLeast (s : ℤ) : Submodule k M where
  carrier := {f | f = 0 ∨ s ≤ v.ord f}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro f g hf hg
    by_cases hf0 : f = 0
    · simpa only [hf0,zero_add] using hg
    by_cases hg0 : g = 0
    · simpa only [hg0,add_zero] using hf
    by_cases hsum : f + g = 0
    · exact Or.inl hsum
    exact Or.inr ((le_min (hf.resolve_left hf0) (hg.resolve_left hg0)).trans
      (v.add_ge f g hf0 hg0 hsum))
  smul_mem' := by
    intro c f hf
    by_cases hc : c = 0
    · exact Or.inl (by simp only [hc,zero_smul])
    by_cases hf0 : f = 0
    · exact Or.inl (by simp only [hf0,smul_zero])
    exact Or.inr (by rw [v.smul_eq c f hc hf0]; exact hf.resolve_left hf0)

@[simp] theorem mem_atLeast (s : ℤ) (f : M) :
    f ∈ v.atLeast s ↔ f = 0 ∨ s ≤ v.ord f := Iff.rfl

theorem atLeast_antitone : Antitone v.atLeast := by
  intro s t hst f hf
  rcases hf with hf | hf
  · exact Or.inl hf
  · exact Or.inr (hst.trans hf)

/-- The regular case: nonzero images cannot have smaller order. -/
def Nondecreasing (T : Module.End k M) : Prop :=
  ∀ f : M, f ≠ 0 → T f ≠ 0 → v.ord f ≤ v.ord (T f)

theorem atLeast_stable_of_nondecreasing (T : Module.End k M)
    (hT : v.Nondecreasing T) (s : ℤ) :
    Closure.SingleOperator.Stable T (v.atLeast s) := by
  intro f hf
  by_cases hf0 : f = 0
  · exact Or.inl (by simp only [hf0,map_zero])
  by_cases hTf : T f = 0
  · exact Or.inl hTf
  exact Or.inr ((hf.resolve_left hf0).trans (hT f hf0 hTf))

/-- Regular local behavior preserves every initial lower bound, without
any finite-dimensionality assumption. -/
theorem orbitClosure_le_atLeast_of_nondecreasing (T : Module.End k M)
    (hT : v.Nondecreasing T) (W : Submodule k M) (s : ℤ)
    (hW : W ≤ v.atLeast s) :
    Closure.SingleOperator.orbitClosure T W ≤ v.atLeast s :=
  Closure.SingleOperator.orbitClosure_le_of_stable T W _ hW
    (v.atLeast_stable_of_nondecreasing T hT s)

theorem cyclicSpan_le_atLeast_of_nondecreasing (T : Module.End k M)
    (hT : v.Nondecreasing T) (f : M) :
    Closure.CyclicOperators.cyclicSpan T f ≤ v.atLeast (v.ord f) := by
  apply v.orbitClosure_le_atLeast_of_nondecreasing T hT
  apply Submodule.span_le.mpr
  intro g hg
  have hg' : g = f := Set.mem_singleton_iff.mp hg
  change g = 0 ∨ v.ord f ≤ v.ord g
  exact Or.inr (by rw [hg'])

/-- A finite-dimensional nonzero space has an attained minimum order.
Finite generators suffice; a choice of basis is not required. -/
theorem exists_minimum (W : Submodule k M) [FiniteDimensional k W]
    (hW : W ≠ ⊥) :
    ∃ f ∈ W, f ≠ 0 ∧ ∀ g ∈ W, g ≠ 0 → v.ord f ≤ v.ord g := by
  classical
  have hfg : W.FG := (Submodule.fg_iff_finiteDimensional W).mpr inferInstance
  obtain ⟨R,hR,hspan⟩ := Submodule.fg_def.mp hfg
  let S : Set M := {f | f ∈ R ∧ f ≠ 0}
  have hSfinite : S.Finite := hR.subset (fun _ h => h.1)
  have hSnonempty : S.Nonempty := by
    by_contra hn
    have hWbot : W ≤ ⊥ := by
      rw [← hspan]
      apply Submodule.span_le.mpr
      intro f hf
      change f = 0
      by_contra hf0
      exact hn ⟨f,hf,hf0⟩
    exact hW (le_bot_iff.mp hWbot)
  obtain ⟨f,hf,hmin⟩ := Set.exists_min_image S v.ord hSfinite hSnonempty
  have hle : W ≤ v.atLeast (v.ord f) := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    intro g hg
    by_cases hg0 : g = 0
    · exact Or.inl hg0
    · exact Or.inr (hmin g ⟨hg,hg0⟩)
  refine ⟨f,?_,hf.2,?_⟩
  · rw [← hspan]
    exact Submodule.subset_span hf.1
  · intro g hg hg0
    exact (hle hg).resolve_left hg0

variable {R : Type*} [Zero R]

/-- Away from the roots of the indicial expression, the operator lowers
the order by the fixed amount `r` and does not annihilate the vector. -/
def StrictDrop (T : Module.End k M) (L : ℤ → R) (r : ℤ) : Prop :=
  ∀ f : M, f ≠ 0 → L (v.ord f) ≠ 0 →
    T f ≠ 0 ∧ v.ord (T f) = v.ord f - r

/-- A minimum in a stable space must be an indicial root. -/
theorem minimum_is_root (T : Module.End k M) (L : ℤ → R) (r : ℤ)
    (hr : 0 < r) (hdrop : v.StrictDrop T L r)
    (W : Submodule k M) (hstable : Closure.SingleOperator.Stable T W)
    (f : M) (hf : f ∈ W) (hf0 : f ≠ 0)
    (hmin : ∀ g ∈ W, g ≠ 0 → v.ord f ≤ v.ord g) :
    L (v.ord f) = 0 := by
  by_contra hL
  obtain ⟨hTf,hord⟩ := hdrop f hf0 hL
  have h := hmin (T f) (hstable f hf) hTf
  rw [hord] at h
  omega

theorem exists_minimum_root (T : Module.End k M) (L : ℤ → R) (r : ℤ)
    (hr : 0 < r) (hdrop : v.StrictDrop T L r)
    (W : Submodule k M) [FiniteDimensional k W]
    (hW : W ≠ ⊥) (hstable : Closure.SingleOperator.Stable T W) :
    ∃ f ∈ W, f ≠ 0 ∧ L (v.ord f) = 0 ∧
      ∀ g ∈ W, g ≠ 0 → v.ord f ≤ v.ord g := by
  obtain ⟨f,hf,hf0,hmin⟩ := v.exists_minimum W hW
  exact ⟨f,hf,hf0,v.minimum_is_root T L r hr hdrop W hstable f hf hf0 hmin,hmin⟩

/-- A unique possible integer root bounds the order of every nonzero vector
in every finite-dimensional invariant space. -/
theorem invariant_le_atLeast_of_unique_root
    (T : Module.End k M) (L : ℤ → R) (r s₀ : ℤ)
    (hr : 0 < r) (hdrop : v.StrictDrop T L r)
    (hroot : ∀ s : ℤ, L s = 0 → s = s₀)
    (W : Submodule k M) [FiniteDimensional k W]
    (hstable : Closure.SingleOperator.Stable T W) : W ≤ v.atLeast s₀ := by
  by_cases hW : W = ⊥
  · rw [hW]
    exact bot_le
  obtain ⟨f,hf,hf0,hLf,hmin⟩ := v.exists_minimum_root T L r hr hdrop W hW hstable
  have hord : v.ord f = s₀ := hroot _ hLf
  intro g hg
  by_cases hg0 : g = 0
  · exact Or.inl hg0
  · exact Or.inr (by rw [← hord]; exact hmin g hg hg0)

/-- If the indicial expression has no integer root, a finite-dimensional
invariant subspace can only be zero. -/
theorem invariant_eq_bot_of_no_root
    (T : Module.End k M) (L : ℤ → R) (r : ℤ)
    (hr : 0 < r) (hdrop : v.StrictDrop T L r)
    (hroot : ∀ s : ℤ, L s ≠ 0)
    (W : Submodule k M) [FiniteDimensional k W]
    (hstable : Closure.SingleOperator.Stable T W) : W = ⊥ := by
  by_contra hW
  obtain ⟨f,_,_,hLf,_⟩ := v.exists_minimum_root T L r hr hdrop W hW hstable
  exact hroot _ hLf

/-- Conditional local bound for the orbit of any seed subspace. -/
theorem orbitClosure_le_atLeast_of_unique_root
    (T : Module.End k M) (L : ℤ → R) (r s₀ : ℤ)
    (hr : 0 < r) (hdrop : v.StrictDrop T L r)
    (hroot : ∀ s : ℤ, L s = 0 → s = s₀)
    (W : Submodule k M) [FiniteDimensional k (Closure.SingleOperator.orbitClosure T W)] :
    Closure.SingleOperator.orbitClosure T W ≤ v.atLeast s₀ :=
  v.invariant_le_atLeast_of_unique_root T L r s₀ hr hdrop hroot _
    (Closure.SingleOperator.orbitClosure_stable T W)

theorem cyclicSpan_le_atLeast_of_unique_root
    (T : Module.End k M) (L : ℤ → R) (r s₀ : ℤ)
    (hr : 0 < r) (hdrop : v.StrictDrop T L r)
    (hroot : ∀ s : ℤ, L s = 0 → s = s₀)
    (f : M) [FiniteDimensional k (Closure.CyclicOperators.cyclicSpan T f)] :
    Closure.CyclicOperators.cyclicSpan T f ≤ v.atLeast s₀ := by
  let _ : FiniteDimensional k
      (Closure.SingleOperator.orbitClosure T (Submodule.span k ({f} : Set M))) :=
    ‹FiniteDimensional k (Closure.CyclicOperators.cyclicSpan T f)›
  exact v.orbitClosure_le_atLeast_of_unique_root T L r s₀ hr hdrop hroot _

/-- A nonzero seed has an infinite cyclic orbit when there is no integer root. -/
theorem cyclicSpan_not_finiteDimensional_of_no_root
    (T : Module.End k M) (L : ℤ → R) (r : ℤ)
    (hr : 0 < r) (hdrop : v.StrictDrop T L r)
    (hroot : ∀ s : ℤ, L s ≠ 0) (f : M) (hf : f ≠ 0) :
    ¬ FiniteDimensional k (Closure.CyclicOperators.cyclicSpan T f) := by
  intro hfin
  let _ : FiniteDimensional k (Closure.CyclicOperators.cyclicSpan T f) := hfin
  have heq := v.invariant_eq_bot_of_no_root T L r hr hdrop hroot
    (Closure.CyclicOperators.cyclicSpan T f) (Closure.CyclicOperators.cyclicSpan_stable T f)
  have hmem := Closure.CyclicOperators.mem_cyclicSpan T f
  rw [heq] at hmem
  exact hf hmem

end IntegerOrder
end
end Closure.LocalIndicial
