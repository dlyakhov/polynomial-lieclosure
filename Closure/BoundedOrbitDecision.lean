module

public import Closure.SingleOperatorStages
public import Closure.CyclicOrbitRelations

@[expose] public section

/-!
# A finite orbit test from an independently proved dimension bound

The bound in this module is conditional only on finiteness of the orbit.
Once such a bound has been obtained from the input, a single prescribed
finite-stage equality decides finite-dimensionality. In applications the
conditional bound must be proved separately; it is not a termination axiom.
-/

namespace Closure.BoundedOrbit

noncomputable section

open Closure.SingleOperator Closure.CyclicOperators

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- A stage from one seed is the span of its first finitely many powers. -/
theorem orbitStage_eq_span_power_prefix (T : Module.End k M) (v : M) (N : ℕ) :
    orbitStage T (Submodule.span k ({v} : Set M)) N =
      Submodule.span k {z | ∃ n : ℕ, n ≤ N ∧ z = (T ^ n) v} := by
  apply le_antisymm
  · induction N with
    | zero =>
        apply Submodule.span_le.mpr
        intro z hz
        have hz' : z = v := Set.mem_singleton_iff.mp hz
        exact Submodule.subset_span ⟨0,le_rfl,by simp only [hz',pow_zero,Module.End.one_apply]⟩
    | succ N ih =>
        change orbitStage T (Submodule.span k ({v} : Set M)) N ⊔
          (orbitStage T (Submodule.span k ({v} : Set M)) N).map T ≤ _
        refine sup_le (ih.trans ?_) ?_
        · apply Submodule.span_mono
          rintro z ⟨n,hn,hz⟩
          exact ⟨n,le_trans hn (Nat.le_succ N),hz⟩
        · rintro z ⟨w,hw,rfl⟩
          have hle : Submodule.span k {z | ∃ n : ℕ, n ≤ N ∧ z = (T ^ n) v} ≤
              (Submodule.span k {z | ∃ n : ℕ, n ≤ N+1 ∧ z = (T ^ n) v}).comap T := by
            apply Submodule.span_le.mpr
            rintro z ⟨n,hn,rfl⟩
            change T ((T ^ n) v) ∈ Submodule.span k _
            exact Submodule.subset_span ⟨n+1,Nat.succ_le_succ hn,
              by rw [pow_succ',Module.End.mul_apply]⟩
          exact hle (ih hw)
  · apply Submodule.span_le.mpr
    rintro z ⟨n,hn,rfl⟩
    exact (orbitStage_monotone T _ hn)
      (pow_mem_orbitStage T _ n (Submodule.subset_span (Set.mem_singleton v)))

theorem orbitStage_eq_span_fin_powers (T : Module.End k M) (v : M) (N : ℕ) :
    orbitStage T (Submodule.span k ({v} : Set M)) N =
      Submodule.span k (Set.range (fun i : Fin (N+1) => (T ^ (i : ℕ)) v)) := by
  rw [orbitStage_eq_span_power_prefix]
  congr 1
  ext z
  constructor
  · rintro ⟨n,hn,rfl⟩
    exact ⟨⟨n,Nat.lt_succ_iff.mpr hn⟩,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,Nat.lt_succ_iff.mp i.isLt,rfl⟩

/-- One finite vector-membership test is enough to certify a cyclic stage. -/
theorem orbitStage_eq_succ_iff_next_power_mem (T : Module.End k M) (v : M) (N : ℕ) :
    orbitStage T (Submodule.span k ({v} : Set M)) N =
        orbitStage T (Submodule.span k ({v} : Set M)) (N+1) ↔
      (T ^ (N+1)) v ∈ orbitStage T (Submodule.span k ({v} : Set M)) N := by
  constructor
  · intro h
    rw [h]
    exact pow_mem_orbitStage T _ (N+1) (Submodule.subset_span (Set.mem_singleton v))
  · intro hnext
    have hstable : Stable T (orbitStage T (Submodule.span k ({v} : Set M)) N) := by
      have hle : orbitStage T (Submodule.span k ({v} : Set M)) N ≤
          (orbitStage T (Submodule.span k ({v} : Set M)) N).comap T := by
        conv_lhs => rw [orbitStage_eq_span_power_prefix]
        apply Submodule.span_le.mpr
        rintro z ⟨n,hn,rfl⟩
        change T ((T ^ n) v) ∈ orbitStage T (Submodule.span k ({v} : Set M)) N
        by_cases heq : n = N
        · subst n
          simpa only [pow_succ',Module.End.mul_apply] using hnext
        · have hn' : n+1 ≤ N := by omega
          have hp := (orbitStage_monotone T (Submodule.span k ({v} : Set M)) hn')
            (pow_mem_orbitStage T _ (n+1) (Submodule.subset_span (Set.mem_singleton v)))
          simpa only [pow_succ',Module.End.mul_apply] using hp
      intro z hz
      exact hle hz
    apply le_antisymm (orbitStage_le_succ T _ N)
    refine sup_le le_rfl ?_
    rintro z ⟨w,hw,rfl⟩
    exact hstable w hw

/-- Every stage at or beyond the dimension of a finite orbit closure is exact. -/
theorem orbitStage_eq_orbitClosure_of_finrank_le
    (T : Module.End k M) (W : Submodule k M)
    [FiniteDimensional k (orbitClosure T W)] (N : ℕ)
    (hN : Module.finrank k (orbitClosure T W) ≤ N) :
    orbitStage T W N = orbitClosure T W := by
  apply le_antisymm (orbitStage_le_orbitClosure T W N)
  rw [← orbitStage_finrank_eq_orbitClosure T W]
  exact orbitStage_monotone T W hN

/-- An input-dependent upper bound on every finite answer turns the positive
stabilization condition into a test at one fixed natural-number stage. -/
theorem finiteDimensional_iff_stage_eq_of_dimension_bound
    (T : Module.End k M) (W : Submodule k M) [FiniteDimensional k W]
    (N : ℕ)
    (hbound : FiniteDimensional k (orbitClosure T W) →
      Module.finrank k (orbitClosure T W) ≤ N) :
    FiniteDimensional k (orbitClosure T W) ↔
      orbitStage T W N = orbitStage T W (N+1) := by
  constructor
  · intro hfin
    let _ : FiniteDimensional k (orbitClosure T W) := hfin
    exact (orbitStage_eq_orbitClosure_of_finrank_le T W N (hbound hfin)).trans
      (orbitStage_eq_orbitClosure_of_finrank_le T W (N+1)
        (le_trans (hbound hfin) (Nat.le_succ N))).symm
  · intro hstop
    exact (orbitClosure_finiteDimensional_iff_stabilizes T W).mpr ⟨N,hstop⟩

/-- A finite-dimensional containing space for every finite answer provides
the required dimension bound. Its invariance is not assumed. -/
theorem finiteDimensional_iff_stage_eq_of_subspace_bound
    (T : Module.End k M) (W B : Submodule k M)
    [FiniteDimensional k W] [FiniteDimensional k B]
    (hbound : FiniteDimensional k (orbitClosure T W) → orbitClosure T W ≤ B) :
    FiniteDimensional k (orbitClosure T W) ↔
      orbitStage T W (Module.finrank k B) =
        orbitStage T W (Module.finrank k B+1) :=
  finiteDimensional_iff_stage_eq_of_dimension_bound T W (Module.finrank k B)
    (fun hfin => Submodule.finrank_mono (hbound hfin))

/-- The fixed-stage failure is a finite negative test once the dimension
bound has been proved independently. -/
theorem not_finiteDimensional_iff_stage_ne_of_dimension_bound
    (T : Module.End k M) (W : Submodule k M) [FiniteDimensional k W]
    (N : ℕ)
    (hbound : FiniteDimensional k (orbitClosure T W) →
      Module.finrank k (orbitClosure T W) ≤ N) :
    ¬ FiniteDimensional k (orbitClosure T W) ↔
      orbitStage T W N ≠ orbitStage T W (N+1) :=
  not_congr (finiteDimensional_iff_stage_eq_of_dimension_bound T W N hbound)

/-- Single-vector specialization with a prescribed upper bound. -/
theorem cyclicSpan_finiteDimensional_iff_stage_eq_of_dimension_bound
    (T : Module.End k M) (v : M) (N : ℕ)
    (hbound : FiniteDimensional k (cyclicSpan T v) →
      Module.finrank k (cyclicSpan T v) ≤ N) :
    FiniteDimensional k (cyclicSpan T v) ↔
      orbitStage T (Submodule.span k ({v} : Set M)) N =
        orbitStage T (Submodule.span k ({v} : Set M)) (N+1) :=
  finiteDimensional_iff_stage_eq_of_dimension_bound T _ N hbound

theorem cyclicSpan_finiteDimensional_iff_stage_eq_of_subspace_bound
    (T : Module.End k M) (v : M) (B : Submodule k M) [FiniteDimensional k B]
    (hbound : FiniteDimensional k (cyclicSpan T v) → cyclicSpan T v ≤ B) :
    FiniteDimensional k (cyclicSpan T v) ↔
      orbitStage T (Submodule.span k ({v} : Set M)) (Module.finrank k B) =
        orbitStage T (Submodule.span k ({v} : Set M)) (Module.finrank k B+1) :=
  finiteDimensional_iff_stage_eq_of_subspace_bound T _ B hbound

/-- Failure of the fixed finite test proves independence of the entire
infinite sequence of powers. -/
theorem cyclicOrbit_linearIndependent_iff_stage_ne_of_dimension_bound
    (T : Module.End k M) (v : M) (N : ℕ)
    (hbound : FiniteDimensional k (cyclicSpan T v) →
      Module.finrank k (cyclicSpan T v) ≤ N) :
    LinearIndependent k (fun n : ℕ => (T ^ n) v) ↔
      orbitStage T (Submodule.span k ({v} : Set M)) N ≠
        orbitStage T (Submodule.span k ({v} : Set M)) (N+1) := by
  rw [← cyclicSpan_not_finiteDimensional_iff_linearIndependent]
  exact not_congr (cyclicSpan_finiteDimensional_iff_stage_eq_of_dimension_bound T v N hbound)

/-- Existence of an annihilator is equivalent to the same fixed finite test. -/
theorem exists_annihilating_polynomial_iff_stage_eq_of_dimension_bound
    (T : Module.End k M) (v : M) (N : ℕ)
    (hbound : FiniteDimensional k (cyclicSpan T v) →
      Module.finrank k (cyclicSpan T v) ≤ N) :
    (∃ p : Polynomial k, p ≠ 0 ∧ Polynomial.aeval T p v = 0) ↔
      orbitStage T (Submodule.span k ({v} : Set M)) N =
        orbitStage T (Submodule.span k ({v} : Set M)) (N+1) :=
  (cyclicSpan_finiteDimensional_iff_exists_annihilating_polynomial T v).symm.trans
    (cyclicSpan_finiteDimensional_iff_stage_eq_of_dimension_bound T v N hbound)

/-- Explicit finite-vector form: only the powers with indices at most `N+1`
are involved. The scalar linear-algebra implementation is independent. -/
theorem cyclicSpan_finiteDimensional_iff_next_power_mem_of_dimension_bound
    (T : Module.End k M) (v : M) (N : ℕ)
    (hbound : FiniteDimensional k (cyclicSpan T v) →
      Module.finrank k (cyclicSpan T v) ≤ N) :
    FiniteDimensional k (cyclicSpan T v) ↔
      (T ^ (N+1)) v ∈
        Submodule.span k (Set.range (fun i : Fin (N+1) => (T ^ (i : ℕ)) v)) := by
  rw [cyclicSpan_finiteDimensional_iff_stage_eq_of_dimension_bound T v N hbound,
    orbitStage_eq_succ_iff_next_power_mem,orbitStage_eq_span_fin_powers]

theorem cyclicOrbit_linearIndependent_iff_next_power_not_mem_of_dimension_bound
    (T : Module.End k M) (v : M) (N : ℕ)
    (hbound : FiniteDimensional k (cyclicSpan T v) →
      Module.finrank k (cyclicSpan T v) ≤ N) :
    LinearIndependent k (fun n : ℕ => (T ^ n) v) ↔
      (T ^ (N+1)) v ∉
        Submodule.span k (Set.range (fun i : Fin (N+1) => (T ^ (i : ℕ)) v)) := by
  rw [← cyclicSpan_not_finiteDimensional_iff_linearIndependent]
  exact not_congr
    (cyclicSpan_finiteDimensional_iff_next_power_mem_of_dimension_bound T v N hbound)

/-- Optimal finite dependence test: a dimension bound `N` requires only the
`N+1` vectors with indices `0,…,N`, including the case `N = 0`. -/
theorem cyclicSpan_finiteDimensional_iff_prefix_dependent_of_dimension_bound
    (T : Module.End k M) (v : M) (N : ℕ)
    (hbound : FiniteDimensional k (cyclicSpan T v) →
      Module.finrank k (cyclicSpan T v) ≤ N) :
    FiniteDimensional k (cyclicSpan T v) ↔
      ¬ LinearIndependent k (fun i : Fin (N+1) => (T ^ (i : ℕ)) v) := by
  constructor
  · intro hfin hli
    let _ : FiniteDimensional k (cyclicSpan T v) := hfin
    have hli' : LinearIndependent k (fun i : Fin (N+1) =>
        (⟨(T ^ (i : ℕ)) v,pow_mem_cyclicSpan T v (i : ℕ)⟩ : cyclicSpan T v)) :=
      LinearIndependent.of_comp (cyclicSpan T v).subtype hli
    have hcard : N+1 ≤ Module.finrank k (cyclicSpan T v) := by
      simpa only [Fintype.card_fin] using hli'.fintype_card_le_finrank
    have hb := hbound hfin
    omega
  · intro hdep
    by_contra hfin
    have hli := (cyclicSpan_not_finiteDimensional_iff_linearIndependent T v).mp hfin
    exact hdep (hli.comp (fun i : Fin (N+1) => (i : ℕ)) Fin.val_injective)

/-- Independence of the first `N+1` powers is equivalent to independence
of all powers, provided every finite cyclic space has dimension at most `N`. -/
theorem cyclicOrbit_linearIndependent_iff_prefix_independent_of_dimension_bound
    (T : Module.End k M) (v : M) (N : ℕ)
    (hbound : FiniteDimensional k (cyclicSpan T v) →
      Module.finrank k (cyclicSpan T v) ≤ N) :
    LinearIndependent k (fun n : ℕ => (T ^ n) v) ↔
      LinearIndependent k (fun i : Fin (N+1) => (T ^ (i : ℕ)) v) := by
  rw [← cyclicSpan_not_finiteDimensional_iff_linearIndependent,
    cyclicSpan_finiteDimensional_iff_prefix_dependent_of_dimension_bound T v N hbound,
    not_not]

/-- The same optimal finite test detects the existence of a nonzero
annihilating polynomial; no search over all polynomial degrees is needed. -/
theorem exists_annihilating_polynomial_iff_prefix_dependent_of_dimension_bound
    (T : Module.End k M) (v : M) (N : ℕ)
    (hbound : FiniteDimensional k (cyclicSpan T v) →
      Module.finrank k (cyclicSpan T v) ≤ N) :
    (∃ p : Polynomial k, p ≠ 0 ∧ Polynomial.aeval T p v = 0) ↔
      ¬ LinearIndependent k (fun i : Fin (N+1) => (T ^ (i : ℕ)) v) :=
  (cyclicSpan_finiteDimensional_iff_exists_annihilating_polynomial T v).symm.trans
    (cyclicSpan_finiteDimensional_iff_prefix_dependent_of_dimension_bound T v N hbound)

end
end Closure.BoundedOrbit
