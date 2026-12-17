module

public import Closure.GenericJets

@[expose] public section

/-!
# The coefficient-rank test for a common generic direction

The coefficient space includes all coefficients of all fields in the selected
jet subspace.  A nonzero subspace of scalar-polynomial multiples of one
constant vector has exactly that one-dimensional coefficient space.
-/

namespace Closure.Generic

noncomputable section

open MvPolynomial

variable {K : Type*} [Field K]

def coefficientVector (D : PolyDer K) (m : Fin 2 →₀ ℕ) : Fin 2 → K :=
  fun i => (D (X i)).coeff m

def coefficientSpace (W : Submodule K (PolyDer K)) : Submodule K (Fin 2 → K) :=
  Submodule.span K {v | ∃ D ∈ W, ∃ m : Fin 2 →₀ ℕ, v = coefficientVector D m}

theorem coefficientVector_mem (W : Submodule K (PolyDer K))
    {D : PolyDer K} (hD : D ∈ W) (m : Fin 2 →₀ ℕ) :
    coefficientVector D m ∈ coefficientSpace W :=
  Submodule.subset_span ⟨D, hD, m, rfl⟩

theorem coefficientVector_of_multiple {D : PolyDer K} {q : Poly K} {T : Fin 2 → K}
    (hD : ∀ i : Fin 2, D (X i) = q * C (T i)) (m : Fin 2 →₀ ℕ) :
    coefficientVector D m = q.coeff m • T := by
  funext i
  change (D (X i)).coeff m = q.coeff m * T i
  rw [hD i, mul_comm, MvPolynomial.coeff_C_mul]
  ring

/-- All coefficient vectors span precisely the common constant direction. -/
theorem coefficientSpace_eq_line (W : Submodule K (PolyDer K)) (hW : W ≠ ⊥)
    (T : Fin 2 → K) (_hT : T ≠ 0)
    (hdir : ∀ D ∈ W, ∃ q : Poly K, ∀ i : Fin 2, D (X i) = q * C (T i)) :
    coefficientSpace W = Submodule.span K {T} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨D, hD, m, rfl⟩
    obtain ⟨q, hq⟩ := hdir D hD
    rw [coefficientVector_of_multiple hq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton T))
  · apply Submodule.span_le.mpr
    intro v hv
    have hvT : v = T := Set.mem_singleton_iff.mp hv
    subst v
    obtain ⟨D, hDW, hD0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    obtain ⟨q, hq⟩ := hdir D hDW
    have hq0 : q ≠ 0 := by
      intro hz
      apply hD0
      apply MvPolynomial.derivation_ext
      intro i
      simp [hq i, hz]
    obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hq0
    have hmem := coefficientVector_mem W hDW m
    rw [coefficientVector_of_multiple hq] at hmem
    have hh := (coefficientSpace W).smul_mem (q.coeff m)⁻¹ hmem
    simpa [smul_smul, hm] using hh

theorem coefficientSpace_finrank_eq_one (W : Submodule K (PolyDer K)) (hW : W ≠ ⊥)
    (T : Fin 2 → K) (hT : T ≠ 0)
    (hdir : ∀ D ∈ W, ∃ q : Poly K, ∀ i : Fin 2, D (X i) = q * C (T i)) :
    Module.finrank K (coefficientSpace W) = 1 := by
  rw [coefficientSpace_eq_line W hW T hT hdir]
  exact finrank_span_singleton hT

/-- A concrete jet image of an arbitrary linear subspace. -/
def subspaceJetPiece (W : Submodule K (PolyDer K)) (d : ℕ) : Submodule K (PolyDer K) :=
  (W ⊓ vanishingSubmodule d).map (component d)

theorem mem_subspaceJetPiece (W : Submodule K (PolyDer K)) (d : ℕ) (H : PolyDer K) :
    H ∈ subspaceJetPiece W d ↔
      ∃ D : PolyDer K, D ∈ W ∧ VanishesBelow D d ∧ component d D = H := by
  simp only [subspaceJetPiece, Submodule.mem_map, Submodule.mem_inf, mem_vanishingSubmodule]
  tauto

theorem subspaceJetPiece_le_jetPiece (W : Submodule K (PolyDer K))
    (A : LieSubalgebra K (PolyDer K)) (hWA : W ≤ A.toSubmodule) (d : ℕ) :
    subspaceJetPiece W d ≤ jetPiece A d := by
  intro H hH
  obtain ⟨D, hD, hbelow, hhead⟩ := (mem_subspaceJetPiece W d H).mp hH
  exact (mem_jetPiece A d H).mpr ⟨D, hWA hD, hbelow, hhead⟩

theorem exists_nonzero_high_subspaceJetPiece (W : Submodule K (PolyDer K))
    (hW : 7 ≤ Module.finrank K W) :
    ∃ d : ℕ, 2 ≤ d ∧ subspaceJetPiece W d ≠ ⊥ := by
  obtain ⟨d, hd, D, hD, hbelow, hhead⟩ := exists_order_ge_two_of_seven_le_finrank W hW
  refine ⟨d, hd, ?_⟩
  intro hz
  have hmem : component d D ∈ subspaceJetPiece W d :=
    (mem_subspaceJetPiece W d _).mpr ⟨D, hD, hbelow, rfl⟩
  rw [hz, Submodule.mem_bot] at hmem
  exact hhead hmem

/-- There is a first nonzero jet image of order at least two. -/
theorem exists_first_high_subspaceJetPiece (W : Submodule K (PolyDer K))
    (hW : 7 ≤ Module.finrank K W) :
    ∃ d : ℕ, 2 ≤ d ∧ subspaceJetPiece W d ≠ ⊥ ∧
      ∀ e : ℕ, 2 ≤ e → e < d → subspaceJetPiece W e = ⊥ := by
  classical
  let hex := exists_nonzero_high_subspaceJetPiece W hW
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro e he hed
  by_contra hne
  exact (Nat.not_le_of_gt hed) (Nat.find_min' hex ⟨he, hne⟩)

/-- The exact first high jet used by the generic-direction test has
coefficient rank one and recovers the full common direction. -/
theorem generic_direction_test (W : Submodule K (PolyDer K))
    (A : LieSubalgebra K (PolyDer K)) (hWA : W ≤ A.toSubmodule)
    (hW : 7 ≤ Module.finrank K W) (T : Fin 2 → K) (hT : T ≠ 0)
    (hdir : ∀ d : ℕ, 2 ≤ d → ∀ H ∈ jetPiece A d,
      ∃ q : Poly K, ∀ i : Fin 2, H (X i) = q * C (T i)) :
    ∃ d : ℕ, 2 ≤ d ∧ subspaceJetPiece W d ≠ ⊥ ∧
      (∀ e : ℕ, 2 ≤ e → e < d → subspaceJetPiece W e = ⊥) ∧
      coefficientSpace (subspaceJetPiece W d) = Submodule.span K {T} ∧
      Module.finrank K (coefficientSpace (subspaceJetPiece W d)) = 1 := by
  obtain ⟨d, hd, hne, hfirst⟩ := exists_first_high_subspaceJetPiece W hW
  have hall : ∀ D ∈ subspaceJetPiece W d, ∃ q : Poly K,
      ∀ i : Fin 2, D (X i) = q * C (T i) := by
    intro D hD
    exact hdir d hd D (subspaceJetPiece_le_jetPiece W A hWA d hD)
  exact ⟨d, hd, hne, hfirst, coefficientSpace_eq_line _ hne T hT hall,
    coefficientSpace_finrank_eq_one _ hne T hT hall⟩

/-- The largest coefficient degree in a recorded finite polynomial basis. -/
def basisDegreeBound {ι : Type*} [Fintype ι] {W : Submodule K (PolyDer K)}
    (B : Module.Basis ι K W) : ℕ := by
  classical
  exact Finset.univ.sup (fun j =>
    max (((B j : W) : PolyDer K) (X 0)).totalDegree
      (((B j : W) : PolyDer K) (X 1)).totalDegree)

theorem basisDegreeBound_spec {ι : Type*} [Fintype ι] {W : Submodule K (PolyDer K)}
    (B : Module.Basis ι K W) (j : ι) (i : Fin 2) :
    (((B j : W) : PolyDer K) (X i)).totalDegree ≤ basisDegreeBound B := by
  classical
  have hj : max (((B j : W) : PolyDer K) (X 0)).totalDegree
      (((B j : W) : PolyDer K) (X 1)).totalDegree ≤ basisDegreeBound B := by
    unfold basisDegreeBound
    exact Finset.le_sup (f := fun j : ι =>
      max (((B j : W) : PolyDer K) (X 0)).totalDegree
        (((B j : W) : PolyDer K) (X 1)).totalDegree) (Finset.mem_univ j)
  fin_cases i
  · exact (Nat.le_max_left _ _).trans hj
  · exact (Nat.le_max_right _ _).trans hj

theorem subspaceJetPiece_eq_bot_above_basisDegreeBound {ι : Type*} [Fintype ι]
    {W : Submodule K (PolyDer K)} (B : Module.Basis ι K W)
    {d : ℕ} (hd : basisDegreeBound B < d) : subspaceJetPiece W d = ⊥ := by
  have hmap : (component d).comp W.subtype = 0 := by
    apply B.ext
    intro j
    apply MvPolynomial.derivation_ext
    intro i
    change component d ((B j : W) : PolyDer K) (X i) = 0
    rw [component_X]
    exact MvPolynomial.homogeneousComponent_eq_zero d _
      ((basisDegreeBound_spec B j i).trans_lt hd)
  apply le_antisymm _ bot_le
  intro H hH
  obtain ⟨D, hD, hbelow, rfl⟩ := (mem_subspaceJetPiece W d H).mp hH
  rw [Submodule.mem_bot]
  exact LinearMap.congr_fun hmap ⟨D, hD⟩

/-- The first high jet is reached no later than the maximum degree in the
given basis. This is a finite stopping bound for the jet-kernel search. -/
theorem generic_direction_test_bounded {ι : Type*} [Fintype ι]
    (W : Submodule K (PolyDer K)) (B : Module.Basis ι K W)
    (A : LieSubalgebra K (PolyDer K)) (hWA : W ≤ A.toSubmodule)
    (hW : 7 ≤ Module.finrank K W) (T : Fin 2 → K) (hT : T ≠ 0)
    (hdir : ∀ d : ℕ, 2 ≤ d → ∀ H ∈ jetPiece A d,
      ∃ q : Poly K, ∀ i : Fin 2, H (X i) = q * C (T i)) :
    ∃ d : ℕ, 2 ≤ d ∧ d ≤ basisDegreeBound B ∧ subspaceJetPiece W d ≠ ⊥ ∧
      (∀ e : ℕ, 2 ≤ e → e < d → subspaceJetPiece W e = ⊥) ∧
      coefficientSpace (subspaceJetPiece W d) = Submodule.span K {T} ∧
      Module.finrank K (coefficientSpace (subspaceJetPiece W d)) = 1 := by
  obtain ⟨d, hd, hne, hfirst, hspace, hrank⟩ := generic_direction_test W A hWA hW T hT hdir
  have hbound : d ≤ basisDegreeBound B := by
    by_contra hbad
    exact hne (subspaceJetPiece_eq_bot_above_basisDegreeBound B (by omega))
  exact ⟨d, hd, hbound, hne, hfirst, hspace, hrank⟩

end
end Closure.Generic
