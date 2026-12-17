module

public import Closure.GenericJets
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-!
# Finite-dimensional spaces have bounded Taylor orders

A finite basis supplies a common upper bound on all polynomial coefficient
degrees.  This also bounds the order of every nonzero element.
-/

namespace Closure.Generic

noncomputable section

variable {K : Type*} [Field K]

/-- In a finite-dimensional space of polynomial fields, all sufficiently high
homogeneous components vanish uniformly. -/
theorem finiteDimensional_components_bounded
    (A : Submodule K (PolyDer K)) [FiniteDimensional K A] :
    ∃ N : ℕ, ∀ D : PolyDer K, D ∈ A →
      ∀ n : ℕ, N < n → component n D = 0 := by
  classical
  let : Module.Free K A := Module.Free.of_divisionRing K A
  let B := Module.finBasis K A
  let deg := fun j : Fin (Module.finrank K A) =>
    max (((B j : A) : PolyDer K) (MvPolynomial.X 0)).totalDegree
      (((B j : A) : PolyDer K) (MvPolynomial.X 1)).totalDegree
  let N := Finset.univ.sup deg
  refine ⟨N, ?_⟩
  intro D hD n hn
  have he : (component n).comp A.subtype = 0 := by
    apply B.ext
    intro j
    have hj : deg j ≤ N := Finset.le_sup (Finset.mem_univ j)
    have hj0 : (((B j : A) : PolyDer K) (MvPolynomial.X 0)).totalDegree < n :=
      lt_of_le_of_lt ((Nat.le_max_left _ _).trans hj) hn
    have hj1 : (((B j : A) : PolyDer K) (MvPolynomial.X 1)).totalDegree < n :=
      lt_of_le_of_lt ((Nat.le_max_right _ _).trans hj) hn
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i
    · change component n ((B j : A) : PolyDer K) (MvPolynomial.X 0) = 0
      rw [component_X]
      exact MvPolynomial.homogeneousComponent_eq_zero n _ hj0
    · change component n ((B j : A) : PolyDer K) (MvPolynomial.X 1) = 0
      rw [component_X]
      exact MvPolynomial.homogeneousComponent_eq_zero n _ hj1
  exact LinearMap.congr_fun he ⟨D, hD⟩

/-- A uniform upper bound on coefficient degrees makes the finite jet
injective, hence gives a finite-dimensional subspace. -/
theorem finiteDimensional_of_components_bounded
    (W : Submodule K (PolyDer K)) (N : ℕ)
    (hW : ∀ D : PolyDer K, D ∈ W → ∀ n : ℕ, N < n → component n D = 0) :
    FiniteDimensional K W := by
  apply finiteDimensional_of_jet_detects N W
  intro D hD hjet
  apply component_separated
  intro n
  by_cases hn : n ≤ N
  · exact (planeJet_zero_iff_components N D).mp hjet n hn
  · exact hW D hD n (by omega)

theorem finiteDimensional_iff_components_bounded
    (W : Submodule K (PolyDer K)) :
    FiniteDimensional K W ↔
      ∃ N : ℕ, ∀ D : PolyDer K, D ∈ W →
        ∀ n : ℕ, N < n → component n D = 0 := by
  constructor
  · intro h
    let : FiniteDimensional K W := h
    exact finiteDimensional_components_bounded W
  · rintro ⟨N, hN⟩
    exact finiteDimensional_of_components_bounded W N hN

end
end Closure.Generic
