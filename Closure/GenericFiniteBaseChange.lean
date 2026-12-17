module

public import Closure.GenericBaseChange
public import Closure.GenericTranslation
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

@[expose] public section

/-!
# Dimension under scalar extension and translation

A finite polynomial coefficient jet detects a finite-dimensional subspace.
Base change of the finite coefficient matrix preserves linear independence,
so the full coefficientwise extension has exactly the original dimension.
-/

namespace Closure.Generic

noncomputable section

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The scalar extension of an arbitrary subspace of polynomial fields. -/
def baseSubspace (W : Submodule k (PolyDer k)) : Submodule K (PolyDer K) :=
  Submodule.span K (changeCoefficients (K := K) '' (W : Set (PolyDer k)))

theorem changeCoefficients_mem_baseSubspace (W : Submodule k (PolyDer k))
    {D : PolyDer k} (hD : D ∈ W) : changeCoefficients (K := K) D ∈ baseSubspace W :=
  Submodule.subset_span ⟨D, hD, rfl⟩

theorem baseSubspace_le_baseAlgebra (W : Submodule k (PolyDer k))
    (A : LieSubalgebra k (PolyDer k)) (hWA : W ≤ A.toSubmodule) :
    baseSubspace (K := K) W ≤ (baseAlgebra A).toSubmodule := by
  apply Submodule.span_le.mpr
  rintro _ ⟨D, hD, rfl⟩
  exact changeCoefficients_mem_baseAlgebra A (hWA hD)

theorem baseSubspace_eq_span_basis {ι : Type*}
    (W : Submodule k (PolyDer k)) (B : Module.Basis ι k W) :
    baseSubspace (K := K) W = Submodule.span K
      (Set.range (fun j => changeCoefficients (K := K) ((B j : W) : PolyDer k))) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨D, hD, rfl⟩
    have hall : ∀ v : W, changeCoefficients (K := K) (v : PolyDer k) ∈
        Submodule.span K
          (Set.range (fun j => changeCoefficients (K := K) ((B j : W) : PolyDer k))) := by
      intro v
      apply Submodule.span_induction (p := fun (v : W) _ =>
        changeCoefficients (K := K) (v : PolyDer k) ∈ Submodule.span K
          (Set.range (fun j => changeCoefficients (K := K) ((B j : W) : PolyDer k))))
        ?_ ?_ ?_ ?_ (B.mem_span v)
      · rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨j, rfl⟩
      · simp only [Submodule.coe_zero, changeCoefficients_zero]
        exact Submodule.zero_mem _
      · intro v w hv hw hcv hcw
        simp only [Submodule.coe_add, changeCoefficients_add]
        exact Submodule.add_mem _ hcv hcw
      · intro a v hv hcv
        simp only [Submodule.coe_smul, changeCoefficients_smul]
        exact Submodule.smul_mem _ _ hcv
    exact hall ⟨D, hD⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact changeCoefficients_mem_baseSubspace W (B j).property

theorem planeJet_changeCoefficients (N : ℕ) (D : PolyDer k) :
    planeJet N (changeCoefficients (K := K) D) =
      algebraMap k K ∘ planeJet N D := by
  ext j
  simp [planeJet, changeCoefficients_X, MvPolynomial.coeff_map]

/-- A finite jet containing every degree is injective on the subspace. -/
theorem planeJet_injective_of_components_bounded
    (W : Submodule k (PolyDer k)) (N : ℕ)
    (hW : ∀ D ∈ W, ∀ n : ℕ, N < n → component n D = 0) :
    Function.Injective ((planeJet N).comp W.subtype) := by
  intro D E hDE
  apply Subtype.ext
  apply sub_eq_zero.mp
  have hjet : planeJet N (D.val - E.val) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hDE
  apply component_separated
  intro n
  by_cases hn : n ≤ N
  · exact (planeJet_zero_iff_components N _).mp hjet n hn
  · exact hW _ (W.sub_mem D.property E.property) n (by omega)

/-- Independence of a finite basis is preserved by actual coefficient extension. -/
theorem changeCoefficients_basis_linearIndependent {ι : Type*} [Fintype ι]
    (W : Submodule k (PolyDer k)) (B : Module.Basis ι k W) :
    LinearIndependent K
      (fun j => changeCoefficients (K := K) ((B j : W) : PolyDer k)) := by
  let : FiniteDimensional k W := Module.Finite.of_basis B
  obtain ⟨N, hN⟩ := finiteDimensional_components_bounded W
  let J : W →ₗ[k] (JetIndex N → k) := (planeJet N).comp W.subtype
  have hJ : Function.Injective J := planeJet_injective_of_components_bounded W N hN
  have hli : LinearIndependent k (J ∘ B) :=
    (LinearMap.linearIndependent_iff_of_injOn J hJ.injOn).mpr B.linearIndependent
  have hcoeff : LinearIndependent K (fun j => algebraMap k K ∘ (J (B j))) :=
    linearIndependent_algebraMap_comp_iff.mpr hli
  have hjet : LinearIndependent K ((planeJet N) ∘
      (fun j => changeCoefficients (K := K) ((B j : W) : PolyDer k))) := by
    convert hcoeff using 1
    ext j l
    exact congrFun (planeJet_changeCoefficients N ((B j : W) : PolyDer k)) l
  exact LinearIndependent.of_comp (planeJet N) hjet

theorem baseSubspace_finrank_basis {ι : Type*} [Fintype ι]
    (W : Submodule k (PolyDer k)) (B : Module.Basis ι k W) :
    Module.finrank K (baseSubspace (K := K) W) = Module.finrank k W := by
  rw [baseSubspace_eq_span_basis W B,
    finrank_span_eq_card (changeCoefficients_basis_linearIndependent W B),
    Module.finrank_eq_card_basis B]

theorem baseSubspace_finiteDimensional (W : Submodule k (PolyDer k))
    [FiniteDimensional k W] : FiniteDimensional K (baseSubspace (K := K) W) := by
  let : Module.Free k W := Module.Free.of_divisionRing k W
  let B := Module.finBasis k W
  rw [baseSubspace_eq_span_basis W B]
  exact Module.Finite.of_basis (Module.Basis.span (changeCoefficients_basis_linearIndependent W B))

theorem baseSubspace_finrank (W : Submodule k (PolyDer k))
    [FiniteDimensional k W] :
    Module.finrank K (baseSubspace (K := K) W) = Module.finrank k W := by
  let : Module.Free k W := Module.Free.of_divisionRing k W
  exact baseSubspace_finrank_basis W (Module.finBasis k W)

/-- Scalar extension followed by an arbitrary translation of the variables. -/
def translatedBaseSubspace (p : Fin 2 → K) (W : Submodule k (PolyDer k)) :
    Submodule K (PolyDer K) :=
  (baseSubspace (K := K) W).map (pointTranslate p).toLinearEquiv.toLinearMap

def translatedBaseSubspaceEquiv (p : Fin 2 → K) (W : Submodule k (PolyDer k)) :
    baseSubspace (K := K) W ≃ₗ[K] translatedBaseSubspace p W :=
  (pointTranslate p).toLinearEquiv.submoduleMap (baseSubspace W)

theorem translatedBaseSubspace_finiteDimensional (p : Fin 2 → K)
    (W : Submodule k (PolyDer k)) [FiniteDimensional k W] :
    FiniteDimensional K (translatedBaseSubspace p W) := by
  let := baseSubspace_finiteDimensional (K := K) W
  exact Module.Finite.map (baseSubspace (K := K) W)
    (pointTranslate p).toLinearEquiv.toLinearMap

theorem translatedBaseSubspace_finrank (p : Fin 2 → K)
    (W : Submodule k (PolyDer k)) [FiniteDimensional k W] :
    Module.finrank K (translatedBaseSubspace p W) = Module.finrank k W := by
  rw [← baseSubspace_finrank (K := K) W]
  exact (translatedBaseSubspaceEquiv p W).symm.finrank_eq

theorem translatedBaseSubspace_le_translatedAlgebra (p : Fin 2 → K)
    (W : Submodule k (PolyDer k)) (A : LieSubalgebra k (PolyDer k))
    (hWA : W ≤ A.toSubmodule) :
    translatedBaseSubspace p W ≤ (translatedAlgebra p (baseAlgebra A)).toSubmodule := by
  intro D hD
  obtain ⟨E, hE, rfl⟩ := Submodule.mem_map.mp hD
  exact ⟨E, baseSubspace_le_baseAlgebra W A hWA hE, rfl⟩

end
end Closure.Generic
