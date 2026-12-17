module

public import Closure.PlaneTaylor
public import Closure.PlaneJets

@[expose] public section

/-!
# Jets and the order bound

For an actual polynomial vector field, the finite jet vanishes exactly when
all homogeneous components up to that order vanish. A uniform order bound
therefore gives an injective jet map and its exact dimension estimate.
-/

namespace Closure.Plane

noncomputable section

/-- The finite jet kernel is exactly the initial segment of the Taylor filtration. -/
theorem planeJet_zero_iff_components (N : ℕ) (D : PlaneDerivation) :
    planeJet N D = 0 ↔ ∀ n ≤ N, taylorComponent n D = 0 := by
  rw [planeJet_eq_zero_iff]
  constructor
  · intro h n hn
    apply MvPolynomial.derivation_ext
    intro i
    change taylorComponent n D (MvPolynomial.X i) = 0
    rw [taylorComponent_X]
    apply MvPolynomial.ext
    intro m
    simp only [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply]
    by_cases hm : m.degree = n
    · simp only [hm, ↓reduceIte]
      exact h i m (hm ▸ hn)
    · simp only [hm, ↓reduceIte]
  · intro h i m hm
    have he := congrArg (fun E : PlaneDerivation => (E (MvPolynomial.X i)).coeff m)
      (h m.degree hm)
    simpa [MvPolynomial.coeff_homogeneousComponent] using he

/-- A jet detects a subspace exactly when every nonzero element has bounded order. -/
theorem jet_detects_iff_order_bound (N : ℕ) (A : Submodule ℂ PlaneDerivation) :
    (∀ D ∈ A, planeJet N D = 0 → D = 0) ↔
      ∀ D ∈ A, D ≠ 0 → leadingOrder D ≤ N := by
  constructor
  · intro h D hD hz
    by_contra hgt
    have hlead := hasLeading_order hz
    apply hz
    apply h D hD
    apply (planeJet_zero_iff_components N D).mpr
    intro n hn
    exact hlead.1 n (by omega)
  · intro h D hD hjet
    by_contra hz
    have hlead := hasLeading_order hz
    have hn := h D hD hz
    have he := (planeJet_zero_iff_components N D).mp hjet (leadingOrder D) hn
    exact hlead.2.2 (hlead.2.1.symm.trans he)

/-- Version of jet detection using an explicit leading homogeneous part. -/
theorem jet_detects_iff_leading_bound (N : ℕ) (A : Submodule ℂ PlaneDerivation) :
    (∀ D ∈ A, planeJet N D = 0 → D = 0) ↔
      ∀ D ∈ A, ∀ d H, HasLeading D d H → d ≤ N := by
  rw [jet_detects_iff_order_bound]
  constructor
  · intro h D hD d H hlead
    have hd := h D hD hlead.ne_zero
    rwa [hlead.order_eq] at hd
  · intro h D hD hz
    exact h D hD (leadingOrder D) (leadingPart D) (hasLeading_order hz)

/-- Uniformly bounded orders imply finite dimension for an arbitrary subspace. -/
theorem finiteDimensional_of_order_bound (N : ℕ) (A : Submodule ℂ PlaneDerivation)
    (h : ∀ D ∈ A, D ≠ 0 → leadingOrder D ≤ N) :
    FiniteDimensional ℂ A :=
  finiteDimensional_of_jet_detects N A ((jet_detects_iff_order_bound N A).mpr h)

/-- The number of jet coefficients is the dimension bound for bounded order. -/
theorem finrank_le_of_order_bound (N : ℕ) (A : Submodule ℂ PlaneDerivation)
    (h : ∀ D ∈ A, D ≠ 0 → leadingOrder D ≤ N) :
    Module.finrank ℂ A ≤ (N + 1) * (N + 2) :=
  finrank_le_of_jet_detects N A ((jet_detects_iff_order_bound N A).mpr h)

/-- Explicit-leading-part version used when transporting the local dichotomy. -/
theorem finiteDimensional_of_leading_bound (N : ℕ) (A : Submodule ℂ PlaneDerivation)
    (h : ∀ D ∈ A, ∀ d H, HasLeading D d H → d ≤ N) :
    FiniteDimensional ℂ A :=
  finiteDimensional_of_jet_detects N A ((jet_detects_iff_leading_bound N A).mpr h)

theorem finrank_le_of_leading_bound (N : ℕ) (A : Submodule ℂ PlaneDerivation)
    (h : ∀ D ∈ A, ∀ d H, HasLeading D d H → d ≤ N) :
    Module.finrank ℂ A ≤ (N + 1) * (N + 2) :=
  finrank_le_of_jet_detects N A ((jet_detects_iff_leading_bound N A).mpr h)

end
end Closure.Plane
