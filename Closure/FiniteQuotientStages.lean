module

public import Closure.LineCriterionComplete
public import Closure.TangentQuotient

@[expose] public section

/-!
# A third-stage test for Lie algebras with a dimension-three bound

The finite closure argument is purely algebraic. Once finite-dimensional
instances of a generated Lie algebra have dimension at most three, the third
finite stage decides finite-dimensionality. Images of a generating family
under a surjective Lie homomorphism still generate the target.
-/

namespace Closure

noncomputable section

variable {k L M : Type*} [Field k] [LieRing L] [LieAlgebra k L]
  [LieRing M] [LieAlgebra k M]

theorem finiteDimensional_iff_thirdStage_le_three_of_dimension_bound
    (S : Set L) (hS : S.Finite) (hgen : LieSubalgebra.lieSpan k L S = ⊤)
    (hbound : FiniteDimensional k L → Module.finrank k L ≤ 3) :
    FiniteDimensional k L ↔ Module.finrank k (stages (k := k) S 2) ≤ 3 := by
  constructor
  · intro hfin
    let := hfin
    exact (Submodule.finrank_le (stages (k := k) S 2)).trans (hbound hfin)
  · intro hthird
    have hfin := finiteClosure_of_thirdStage_finrank_le_three (k := k) S hS hthird
    rw [hgen] at hfin
    let : FiniteDimensional k (⊤ : LieSubalgebra k L) := hfin
    exact Module.Finite.of_surjective (⊤ : LieSubalgebra k L).toSubmodule.subtype
      (fun x => ⟨⟨x, LieSubalgebra.mem_top x⟩, rfl⟩)

/-- A surjective Lie homomorphism carries a generating family to a generating family. -/
theorem lieSpan_image_eq_top_of_surjective
    (φ : L →ₗ⁅k⁆ M) (hφ : Function.Surjective φ)
    (S : Set L) (hgen : LieSubalgebra.lieSpan k L S = ⊤) :
    LieSubalgebra.lieSpan k M (φ '' S) = ⊤ := by
  rw [← LieSubalgebra.map_lieSpan, hgen]
  apply top_unique
  intro x hx
  obtain ⟨y, rfl⟩ := hφ x
  exact ⟨y, LieSubalgebra.mem_top y, rfl⟩

theorem lieSpan_range_comp_eq_top_of_surjective
    (φ : L →ₗ⁅k⁆ M) (hφ : Function.Surjective φ)
    {ι : Type*} (X : ι → L) (hgen : LieSubalgebra.lieSpan k L (Set.range X) = ⊤) :
    LieSubalgebra.lieSpan k M (Set.range (fun i => φ (X i))) = ⊤ := by
  have h := lieSpan_image_eq_top_of_surjective φ hφ (Set.range X) hgen
  simpa only [← Set.range_comp'] using h

/-- Lie homomorphisms carry one finite closure step to the corresponding
closure step of the images. -/
theorem map_closureStep (φ : L →ₗ⁅k⁆ M) (S : Set L) (W : Submodule k L) :
    (closureStep S W).map φ.toLinearMap =
      closureStep (φ '' S) (W.map φ.toLinearMap) := by
  simp only [closureStep, Submodule.map_sup, Submodule.map_span]
  congr 1
  apply congrArg (Submodule.span k)
  ext z
  constructor
  · rintro ⟨u, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨φ x, ⟨x, hx, rfl⟩, φ y, Submodule.mem_map_of_mem hy, φ.map_lie x y⟩
  · rintro ⟨x, ⟨a, ha, rfl⟩, y, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨⁅a, b⁆, ⟨a, ha, b, hb, rfl⟩, φ.map_lie a b⟩

theorem map_stages (φ : L →ₗ⁅k⁆ M) (S : Set L) (n : ℕ) :
    (stages (k := k) S n).map φ.toLinearMap =
      stages (k := k) (φ '' S) n := by
  induction n with
  | zero => simp only [stages_zero, Submodule.map_span, LieHom.coe_toLinearMap]
  | succ n ih => rw [stages_succ, map_closureStep, ih, stages_succ]

theorem map_stages_range (φ : L →ₗ⁅k⁆ M) {ι : Type*} (X : ι → L) (n : ℕ) :
    (stages (k := k) (Set.range X) n).map φ.toLinearMap =
      stages (k := k) (Set.range (fun i => φ (X i))) n := by
  simpa only [← Set.range_comp'] using map_stages φ (Set.range X) n

end
end Closure
