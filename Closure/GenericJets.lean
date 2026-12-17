module

public import Closure.GenericTaylor
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# Finite jets of polynomial derivations in two variables

The jet stores exactly the coefficients of monomials of total degree at most
`N`, for both components. Its dimension is `(N + 1) * (N + 2)`.
-/

namespace Closure.Generic

noncomputable section

variable {K : Type*} [Field K]

open scoped BigOperators

/-- Exponents of the degree-`d` monomial indexed by `u ≤ d`. -/
def jetExponent (d u : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 u + Finsupp.single 1 (d - u)

@[simp] theorem jetExponent_zero (d u : ℕ) : jetExponent d u 0 = u := by
  simp [jetExponent]

@[simp] theorem jetExponent_one (d u : ℕ) : jetExponent d u 1 = d - u := by
  simp [jetExponent]

theorem planeExponent_degree (m : Fin 2 →₀ ℕ) : m.degree = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem jetExponent_degree {d u : ℕ} (hu : u ≤ d) :
    (jetExponent d u).degree = d := by
  rw [planeExponent_degree, jetExponent_zero, jetExponent_one]
  omega

theorem jetExponent_reconstruct (m : Fin 2 →₀ ℕ) :
    jetExponent m.degree (m 0) = m := by
  ext i
  fin_cases i
  · simp
  · simp [planeExponent_degree]

/-- One coefficient for each component and monomial of total degree at most `N`. -/
abbrev JetIndex (N : ℕ) := Fin 2 × (Σ d : Fin (N + 1), Fin (d.val + 1))

/-- The actual finite jet map on polynomial derivations. -/
def planeJet (N : ℕ) : PolyDer K →ₗ[K] (JetIndex N → K) where
  toFun D j := (D (MvPolynomial.X j.1)).coeff (jetExponent j.2.1.val j.2.2.val)
  map_add' D E := by
    ext j
    simp only [Derivation.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Pi.add_apply]
  map_smul' c D := by
    ext j
    simp only [Derivation.smul_apply, MvPolynomial.coeff_smul,
      RingHom.id_apply, Pi.smul_apply, smul_eq_mul]

theorem planeJet_eq_zero_iff (N : ℕ) (D : PolyDer K) :
    planeJet N D = 0 ↔
      ∀ (i : Fin 2) (m : Fin 2 →₀ ℕ), m.degree ≤ N →
        (D (MvPolynomial.X i)).coeff m = 0 := by
  constructor
  · intro h i m hm
    have h0 : m 0 < m.degree + 1 := by rw [planeExponent_degree]; omega
    have hx := congrFun h (i, ⟨⟨m.degree, by omega⟩, ⟨m 0, h0⟩⟩)
    simpa only [planeJet, LinearMap.coe_mk, AddHom.coe_mk,
      jetExponent_reconstruct, Pi.zero_apply] using hx
  · intro h
    ext j
    change (D (MvPolynomial.X j.1)).coeff (jetExponent j.2.1.val j.2.2.val) = 0
    apply h
    rw [jetExponent_degree (by omega)]
    exact Nat.le_of_lt_succ j.2.1.isLt

private theorem two_sum_succ (n : ℕ) :
    2 * (∑ d ∈ Finset.range (n + 1), (d + 1)) = (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring

theorem card_jetIndex (N : ℕ) : Fintype.card (JetIndex N) = (N + 1) * (N + 2) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun d => d + 1)]
  exact two_sum_succ N

theorem finrank_jetSpace (N : ℕ) :
    Module.finrank K (JetIndex N → K) = (N + 1) * (N + 2) := by
  rw [Module.finrank_fintype_fun_eq_card, card_jetIndex]

/-- A subspace detected by its `N`-jet is finite-dimensional. -/
theorem finiteDimensional_of_jet_detects (N : ℕ) (A : Submodule K (PolyDer K))
    (h : ∀ D ∈ A, planeJet N D = 0 → D = 0) :
    FiniteDimensional K A := by
  let f : A →ₗ[K] (JetIndex N → K) := (planeJet N).comp A.subtype
  have hf : Function.Injective f := by
    intro D E hDE
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply h (D.val - E.val) (A.sub_mem D.property E.property)
    ext j
    have hj := congrFun hDE j
    change (D.val (MvPolynomial.X j.1)).coeff (jetExponent j.2.1.val j.2.2.val) =
      (E.val (MvPolynomial.X j.1)).coeff (jetExponent j.2.1.val j.2.2.val) at hj
    change ((D.val - E.val) (MvPolynomial.X j.1)).coeff
      (jetExponent j.2.1.val j.2.2.val) = 0
    simp only [Derivation.sub_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hj, sub_self]
  exact FiniteDimensional.of_injective (K := K) f hf

/-- Injective jets give the exact two-dimensional polynomial jet dimension bound. -/
theorem finrank_le_of_jet_detects (N : ℕ) (A : Submodule K (PolyDer K))
    (h : ∀ D ∈ A, planeJet N D = 0 → D = 0) :
    Module.finrank K A ≤ (N + 1) * (N + 2) := by
  let f : A →ₗ[K] (JetIndex N → K) := (planeJet N).comp A.subtype
  have hf : Function.Injective f := by
    intro D E hDE
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply h (D.val - E.val) (A.sub_mem D.property E.property)
    ext j
    have hj := congrFun hDE j
    change (D.val (MvPolynomial.X j.1)).coeff (jetExponent j.2.1.val j.2.2.val) =
      (E.val (MvPolynomial.X j.1)).coeff (jetExponent j.2.1.val j.2.2.val) at hj
    change ((D.val - E.val) (MvPolynomial.X j.1)).coeff
      (jetExponent j.2.1.val j.2.2.val) = 0
    simp only [Derivation.sub_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hj, sub_self]
  have hd := LinearMap.finrank_le_finrank_of_injective (R := K) hf
  rwa [finrank_jetSpace] at hd

theorem planeJet_zero_iff_components (N : ℕ) (D : PolyDer K) :
    planeJet N D = 0 ↔ ∀ n ≤ N, component n D = 0 := by
  rw [planeJet_eq_zero_iff]
  constructor
  · intro h n hn
    apply MvPolynomial.derivation_ext
    intro i
    change component n D (MvPolynomial.X i) = 0
    rw [component_X]
    apply MvPolynomial.ext
    intro m
    simp only [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply]
    by_cases hm : m.degree = n
    · simp only [hm, ↓reduceIte]
      exact h i m (hm ▸ hn)
    · simp only [hm, ↓reduceIte]
  · intro h i m hm
    have he := congrArg (fun E : PolyDer K => (E (MvPolynomial.X i)).coeff m)
      (h m.degree hm)
    simpa [MvPolynomial.coeff_homogeneousComponent] using he

theorem exists_first_component {D : PolyDer K} (hD : D ≠ 0) :
    ∃ n : ℕ, VanishesBelow D n ∧ component n D ≠ 0 := by
  classical
  have hex : ∃ n, component n D ≠ 0 := by
    by_contra h
    push Not at h
    exact hD (component_separated D h)
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  intro n hn
  by_contra hcomp
  exact (Nat.not_le_of_gt hn) (Nat.find_min' hex hcomp)

/-- A nonzero vector in the kernel of the finite jet has a genuine later
homogeneous component, with a lift in the original Lie subalgebra. -/
theorem exists_high_jetPiece_of_jet_kernel (A : LieSubalgebra K (PolyDer K))
    (N : ℕ) {D : PolyDer K} (hDA : D ∈ A) (hD : D ≠ 0) (hjet : planeJet N D = 0) :
    ∃ d : ℕ, N < d ∧ ∃ H : PolyDer K, H ∈ jetPiece A d ∧ H ≠ 0 := by
  obtain ⟨d, hd, hne⟩ := exists_first_component hD
  have hgt : N < d := by
    by_contra hn
    exact hne ((planeJet_zero_iff_components N D).mp hjet d (by omega))
  exact ⟨d, hgt, component d D,
    (mem_jetPiece A d _).mpr ⟨D, hDA, hd, rfl⟩, hne⟩

/-- Infinite-dimensional polynomial Lie algebras have nonzero Taylor pieces
at arbitrarily high orders. -/
theorem exists_high_jetPiece_of_not_finiteDimensional
    (A : LieSubalgebra K (PolyDer K)) (hA : ¬ FiniteDimensional K A) (N : ℕ) :
    ∃ d : ℕ, N < d ∧ ∃ H : PolyDer K, H ∈ jetPiece A d ∧ H ≠ 0 := by
  classical
  have hex : ∃ D : PolyDer K, D ∈ A ∧ planeJet N D = 0 ∧ D ≠ 0 := by
    by_contra h
    push Not at h
    apply hA
    exact finiteDimensional_of_jet_detects N A.toSubmodule h
  obtain ⟨D, hDA, hjet, hD⟩ := hex
  exact exists_high_jetPiece_of_jet_kernel A N hDA hD hjet

/-- A dimension larger than the finite-jet target gives a nonzero higher
Taylor piece. In particular, dimension at least seven and N=1 suffice. -/
theorem exists_high_jetPiece_of_finrank_lt
    (A : LieSubalgebra K (PolyDer K)) (N : ℕ)
    (hA : (N+1)*(N+2) < Module.finrank K A) :
    ∃ d : ℕ, N < d ∧ ∃ H : PolyDer K, H ∈ jetPiece A d ∧ H ≠ 0 := by
  classical
  have hex : ∃ D : PolyDer K, D ∈ A ∧ planeJet N D = 0 ∧ D ≠ 0 := by
    by_contra h
    push Not at h
    have hle := finrank_le_of_jet_detects N A.toSubmodule h
    exact (Nat.not_le_of_gt hA) hle
  obtain ⟨D, hDA, hjet, hD⟩ := hex
  exact exists_high_jetPiece_of_jet_kernel A N hDA hD hjet

theorem finiteDimensional_jetPiece (A : LieSubalgebra K (PolyDer K)) (d : ℕ) :
    FiniteDimensional K (jetPiece A d) := by
  apply finiteDimensional_of_jet_detects d (jetPiece A d)
  intro D hD hjet
  have he := (planeJet_zero_iff_components d D).mp hjet d le_rfl
  rwa [component_eq_self (jetPiece_homogeneous A hD)] at he

/-- The finite generic-direction test may start from any linear subspace;
closure under the Lie bracket is not required for this dimension argument. -/
theorem exists_high_leading_of_finrank_lt (W : Submodule K (PolyDer K)) (N : ℕ)
    (hW : (N+1)*(N+2) < Module.finrank K W) :
    ∃ d : ℕ, N < d ∧ ∃ D : PolyDer K,
      D ∈ W ∧ VanishesBelow D d ∧ component d D ≠ 0 := by
  classical
  have hex : ∃ D : PolyDer K, D ∈ W ∧ planeJet N D = 0 ∧ D ≠ 0 := by
    by_contra h
    push Not at h
    exact (Nat.not_le_of_gt hW) (finrank_le_of_jet_detects N W h)
  obtain ⟨D, hDW, hjet, hD⟩ := hex
  obtain ⟨d, hd, hne⟩ := exists_first_component hD
  refine ⟨d, ?_, D, hDW, hd, hne⟩
  by_contra hn
  exact hne ((planeJet_zero_iff_components N D).mp hjet d (by omega))

theorem exists_order_ge_two_of_seven_le_finrank (W : Submodule K (PolyDer K))
    (hW : 7 ≤ Module.finrank K W) :
    ∃ d : ℕ, 2 ≤ d ∧ ∃ D : PolyDer K,
      D ∈ W ∧ VanishesBelow D d ∧ component d D ≠ 0 := by
  obtain ⟨d, hd, D, hD, hbelow, hne⟩ :=
    exists_high_leading_of_finrank_lt W 1 (by omega)
  exact ⟨d, by omega, D, hD, hbelow, hne⟩

end
end Closure.Generic
