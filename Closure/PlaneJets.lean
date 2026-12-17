module

public import Closure.PlaneHomogenization
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# Finite jets of polynomial derivations in two variables

The jet stores exactly the coefficients of monomials of total degree at most
`N`, for both components. Its dimension is `(N + 1) * (N + 2)`.
-/

namespace Closure.Plane

noncomputable section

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
def planeJet (N : ℕ) : PlaneDerivation →ₗ[ℂ] (JetIndex N → ℂ) where
  toFun D j := (D (MvPolynomial.X j.1)).coeff (jetExponent j.2.1.val j.2.2.val)
  map_add' D E := by
    ext j
    simp only [Derivation.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Pi.add_apply]
  map_smul' c D := by
    ext j
    simp only [Derivation.smul_apply, MvPolynomial.coeff_smul,
      RingHom.id_apply, Pi.smul_apply, smul_eq_mul]

theorem planeJet_eq_zero_iff (N : ℕ) (D : PlaneDerivation) :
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
    Module.finrank ℂ (JetIndex N → ℂ) = (N + 1) * (N + 2) := by
  rw [Module.finrank_fintype_fun_eq_card, card_jetIndex]

/-- A subspace detected by its `N`-jet is finite-dimensional. -/
theorem finiteDimensional_of_jet_detects (N : ℕ) (A : Submodule ℂ PlaneDerivation)
    (h : ∀ D ∈ A, planeJet N D = 0 → D = 0) :
    FiniteDimensional ℂ A := by
  let f : A →ₗ[ℂ] (JetIndex N → ℂ) := (planeJet N).comp A.subtype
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
  exact FiniteDimensional.of_injective (K := ℂ) f hf

/-- Injective jets give the exact two-dimensional polynomial jet dimension bound. -/
theorem finrank_le_of_jet_detects (N : ℕ) (A : Submodule ℂ PlaneDerivation)
    (h : ∀ D ∈ A, planeJet N D = 0 → D = 0) :
    Module.finrank ℂ A ≤ (N + 1) * (N + 2) := by
  let f : A →ₗ[ℂ] (JetIndex N → ℂ) := (planeJet N).comp A.subtype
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
  have hd := LinearMap.finrank_le_finrank_of_injective (R := ℂ) hf
  rwa [finrank_jetSpace] at hd

end
end Closure.Plane
