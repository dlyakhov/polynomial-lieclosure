module

public import Closure.PlaneTaylorAt
public import Closure.PlaneTaylorJets
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-!
# Jet dimension bounds at an arbitrary point

Affine translation transfers the injective finite jet argument to the
original polynomial Lie subalgebra, without any homogeneity assumptions.
-/

namespace Closure.Plane

noncomputable section

/-- A uniform local order bound is the same bound on the translated algebra. -/
theorem translatedAlgebra_order_bound (p : Fin 2 → ℂ)
    (A : LieSubalgebra ℂ PlaneDerivation) (N : ℕ)
    (h : ∀ D ∈ A, D ≠ 0 → orderAt p D ≤ N) :
    ∀ E ∈ translatedAlgebra p A, E ≠ 0 → leadingOrder E ≤ N := by
  intro E hE hne
  change E ∈ A.map (pointTranslate p).toLieHom at hE
  rcases (LieSubalgebra.mem_map _ _ _).mp hE with ⟨D, hD, hDE⟩
  subst E
  apply h D hD
  intro hz
  apply hne
  simp [hz]

/-- At any point, bounded orders force finite-dimensionality. -/
theorem finiteDimensional_of_order_bound_at (p : Fin 2 → ℂ)
    (A : LieSubalgebra ℂ PlaneDerivation) (N : ℕ)
    (h : ∀ D ∈ A, D ≠ 0 → orderAt p D ≤ N) :
    FiniteDimensional ℂ A := by
  apply (translatedAlgebra_finiteDimensional_iff p A).mp
  exact finiteDimensional_of_order_bound N (translatedAlgebra p A).toSubmodule
    (translatedAlgebra_order_bound p A N h)

/-- The exact dimension of two-variable vector-field `N`-jets. -/
theorem finrank_le_of_order_bound_at (p : Fin 2 → ℂ)
    (A : LieSubalgebra ℂ PlaneDerivation) (N : ℕ)
    (h : ∀ D ∈ A, D ≠ 0 → orderAt p D ≤ N) :
    Module.finrank ℂ A ≤ (N + 1) * (N + 2) := by
  have hd := finrank_le_of_order_bound N (translatedAlgebra p A).toSubmodule
    (translatedAlgebra_order_bound p A N h)
  change Module.finrank ℂ (translatedAlgebra p A) ≤ (N + 1) * (N + 2) at hd
  rwa [translatedAlgebra_finrank] at hd

/-- Explicit leading parts give the same finite-dimensionality assertion. -/
theorem finiteDimensional_of_leading_bound_at (p : Fin 2 → ℂ)
    (A : LieSubalgebra ℂ PlaneDerivation) (N : ℕ)
    (h : ∀ D ∈ A, ∀ d H, HasLeadingAt p D d H → d ≤ N) :
    FiniteDimensional ℂ A := by
  apply finiteDimensional_of_order_bound_at p A N
  intro D hD hne
  exact h D hD (orderAt p D) (lowestPartAt p D) (hasLeadingAt_order p hne)

theorem finrank_le_of_leading_bound_at (p : Fin 2 → ℂ)
    (A : LieSubalgebra ℂ PlaneDerivation) (N : ℕ)
    (h : ∀ D ∈ A, ∀ d H, HasLeadingAt p D d H → d ≤ N) :
    Module.finrank ℂ A ≤ (N + 1) * (N + 2) := by
  apply finrank_le_of_order_bound_at p A N
  intro D hD hne
  exact h D hD (orderAt p D) (lowestPartAt p D) (hasLeadingAt_order p hne)

/-- Conversion of a rational weight bound to the integer Taylor-jet cutoff. -/
theorem rational_order_bound_iff (B : ℚ) (hB : 0 ≤ B) (d : ℕ) :
    (d : ℚ) ≤ B + 1 ↔ d ≤ Nat.floor B + 1 := by
  rw [← Nat.le_floor_iff (by linarith : (0 : ℚ) ≤ B + 1), Nat.floor_add_one hB]

/-- Rational weight bound form of finite-dimensionality. -/
theorem finiteDimensional_of_rational_order_bound_at (p : Fin 2 → ℂ)
    (A : LieSubalgebra ℂ PlaneDerivation) (B : ℚ) (hB : 0 ≤ B)
    (h : ∀ D ∈ A, D ≠ 0 → (orderAt p D : ℚ) ≤ B + 1) :
    FiniteDimensional ℂ A := by
  apply finiteDimensional_of_order_bound_at p A (Nat.floor B + 1)
  intro D hD hne
  exact (rational_order_bound_iff B hB _).mp (h D hD hne)

/-- The local rational weight bound gives the article's stated jet estimate. -/
theorem finrank_le_of_rational_order_bound_at (p : Fin 2 → ℂ)
    (A : LieSubalgebra ℂ PlaneDerivation) (B : ℚ) (hB : 0 ≤ B)
    (h : ∀ D ∈ A, D ≠ 0 → (orderAt p D : ℚ) ≤ B + 1) :
    Module.finrank ℂ A ≤ (Nat.floor B + 2) * (Nat.floor B + 3) := by
  have hd := finrank_le_of_order_bound_at p A (Nat.floor B + 1) (by
    intro D hD hne
    exact (rational_order_bound_iff B hB _).mp (h D hD hne))
  simpa only [Nat.add_assoc] using hd

end
end Closure.Plane
