module

public import Closure.GenericFiniteOrders

@[expose] public section

/-!
# Scalar extension of polynomial Lie algebras

The extended algebra is the span of the coefficientwise images.  Lie closure
and preservation of infinite dimension are derived directly from the actual
coefficients, without assuming tensor-product properties.
-/

namespace Closure.Generic

noncomputable section

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

def changeCoefficients (D : PolyDer k) : PolyDer K :=
  MvPolynomial.mkDerivation K
    (fun i => MvPolynomial.map (algebraMap k K) (D (MvPolynomial.X i)))

@[simp] theorem changeCoefficients_X (D : PolyDer k) (i : Fin 2) :
    changeCoefficients (K := K) D (MvPolynomial.X i) =
      MvPolynomial.map (algebraMap k K) (D (MvPolynomial.X i)) := by
  simp [changeCoefficients]

@[simp] theorem changeCoefficients_zero :
    changeCoefficients (k := k) (K := K) 0 = 0 := by
  apply MvPolynomial.derivation_ext
  intro i
  simp

theorem changeCoefficients_add (D E : PolyDer k) :
    changeCoefficients (K := K) (D+E) = changeCoefficients D + changeCoefficients E := by
  apply MvPolynomial.derivation_ext
  intro i
  simp

theorem changeCoefficients_smul (a : k) (D : PolyDer k) :
    changeCoefficients (K := K) (a • D) = algebraMap k K a • changeCoefficients D := by
  apply MvPolynomial.derivation_ext
  intro i
  simp [Derivation.smul_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq]

theorem changeCoefficients_apply_map (D : PolyDer k) (p : Poly k) :
    changeCoefficients (K := K) D (MvPolynomial.map (algebraMap k K) p) =
      MvPolynomial.map (algebraMap k K) (D p) := by
  rw [derivation_apply_two, derivation_apply_two D p]
  simp only [changeCoefficients_X, MvPolynomial.pderiv_map, map_add, map_mul]

theorem changeCoefficients_lie (D E : PolyDer k) :
    changeCoefficients (K := K) ⁅D,E⁆ =
      ⁅changeCoefficients (K := K) D, changeCoefficients (K := K) E⁆ := by
  apply MvPolynomial.derivation_ext
  intro i
  rw [changeCoefficients_X, Derivation.commutator_apply, map_sub,
    Derivation.commutator_apply, changeCoefficients_X, changeCoefficients_X,
    changeCoefficients_apply_map, changeCoefficients_apply_map]

theorem map_homogeneousComponent (p : Poly k) (n : ℕ) :
    MvPolynomial.map (algebraMap k K) (MvPolynomial.homogeneousComponent n p) =
      MvPolynomial.homogeneousComponent n (MvPolynomial.map (algebraMap k K) p) := by
  classical
  apply MvPolynomial.ext
  intro m
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_homogeneousComponent]
  split_ifs <;> simp

theorem changeCoefficients_component (D : PolyDer k) (n : ℕ) :
    changeCoefficients (K := K) (component n D) = component n (changeCoefficients D) := by
  apply MvPolynomial.derivation_ext
  intro i
  rw [changeCoefficients_X, component_X, component_X, changeCoefficients_X,
    map_homogeneousComponent]

theorem changeCoefficients_injective :
    Function.Injective (changeCoefficients (k := k) (K := K)) := by
  intro D E he
  apply MvPolynomial.derivation_ext
  intro i
  have h := congrArg (fun H : PolyDer K => H (MvPolynomial.X i)) he
  simp only [changeCoefficients_X] at h
  exact MvPolynomial.map_injective (algebraMap k K) (algebraMap k K).injective h

def baseAlgebra (A : LieSubalgebra k (PolyDer k)) : LieSubalgebra K (PolyDer K) where
  __ := Submodule.span K (changeCoefficients (K := K) '' (A : Set (PolyDer k)))
  lie_mem' {D E} hD hE := by
    apply Submodule.span_induction₂ (s := changeCoefficients (K := K) '' (A : Set (PolyDer k)))
      (t := changeCoefficients (K := K) '' (A : Set (PolyDer k)))
      (p := fun X Y _ _ => ⁅X,Y⁆ ∈ Submodule.span K
        (changeCoefficients (K := K) '' (A : Set (PolyDer k))))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hD hE
    · rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
      rw [← changeCoefficients_lie]
      exact Submodule.subset_span ⟨⁅X,Y⁆, A.lie_mem hX hY, rfl⟩
    · intro Y hY
      have hz : ⁅(0 : PolyDer K),Y⁆ = 0 := by
        apply Derivation.ext
        intro p
        simp [Derivation.commutator_apply]
      rw [hz]
      exact Submodule.zero_mem _
    · intro X hX
      have hz : ⁅X,(0 : PolyDer K)⁆ = 0 := by
        apply Derivation.ext
        intro p
        simp [Derivation.commutator_apply]
      rw [hz]
      exact Submodule.zero_mem _
    · intro X Y Z hX hY hZ hXZ hYZ
      have he : ⁅X+Y,Z⁆ = ⁅X,Z⁆ + ⁅Y,Z⁆ := by
        apply Derivation.ext
        intro p
        simp [Derivation.commutator_apply]
        ring
      rw [he]
      exact Submodule.add_mem _ hXZ hYZ
    · intro X Y Z hX hY hZ hXY hXZ
      have he : ⁅X,Y+Z⁆ = ⁅X,Y⁆ + ⁅X,Z⁆ := by
        apply Derivation.ext
        intro p
        simp [Derivation.commutator_apply]
        ring
      rw [he]
      exact Submodule.add_mem _ hXY hXZ
    · intro a X Y hX hY hXY
      have he : ⁅a • X,Y⁆ = a • ⁅X,Y⁆ := by
        apply Derivation.ext
        intro p
        simp [Derivation.commutator_apply, Derivation.smul_apply, smul_sub]
      rw [he]
      exact Submodule.smul_mem _ a hXY
    · intro a X Y hX hY hXY
      have he : ⁅X,a • Y⁆ = a • ⁅X,Y⁆ := by
        apply Derivation.ext
        intro p
        simp [Derivation.commutator_apply, Derivation.smul_apply, smul_sub]
      rw [he]
      exact Submodule.smul_mem _ a hXY

theorem changeCoefficients_mem_baseAlgebra (A : LieSubalgebra k (PolyDer k))
    {D : PolyDer k} (hD : D ∈ A) : changeCoefficients (K := K) D ∈ baseAlgebra A :=
  Submodule.subset_span ⟨D, hD, rfl⟩

theorem finiteDimensional_of_baseAlgebra (A : LieSubalgebra k (PolyDer k))
    (hA : FiniteDimensional K (baseAlgebra (K := K) A)) : FiniteDimensional k A := by
  let : FiniteDimensional K (baseAlgebra (K := K) A) := hA
  obtain ⟨N, hN⟩ := finiteDimensional_components_bounded
    (baseAlgebra (K := K) A).toSubmodule
  apply finiteDimensional_of_components_bounded A.toSubmodule N
  intro D hD n hn
  apply changeCoefficients_injective (K := K)
  rw [changeCoefficients_component, changeCoefficients_zero]
  exact hN _ (changeCoefficients_mem_baseAlgebra A hD) n hn

theorem baseAlgebra_not_finiteDimensional (A : LieSubalgebra k (PolyDer k))
    (hA : ¬ FiniteDimensional k A) : ¬ FiniteDimensional K (baseAlgebra (K := K) A) :=
  fun h => hA (finiteDimensional_of_baseAlgebra A h)

end
end Closure.Generic
