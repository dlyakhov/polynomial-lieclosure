module

public import Closure.FiniteStages
public import Closure.LineDerivationBound

@[expose] public section

/-!
# Full one-variable closure criterion (Theorem 2)

  `dim (Lie(X₁,...,Xᵣ)) < ∞ ↔ dim L₃ ≤ 3`.

Article stage `L₃` is `stages (Set.range X) 2` because the
Lean indexing starts from zero.

STATUS: patch awaiting kernel compilation on Ubuntu (Lean 4.35.0).
-/

namespace Closure

section RankOne

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

/-- When the span of generators has dimension at most one, it is stable
under all adjoint actions of the generators. Thus the generated Lie algebra
is precisely their linear span. This also includes the zero-generator case. -/
theorem lieSpan_eq_firstStage_of_finrank_le_one (S : Set L)
    [FiniteDimensional k (stages (k := k) S 0)]
    (hfirst : Module.finrank k (stages (k := k) S 0) ≤ 1) :
    (LieSubalgebra.lieSpan k L S).toSubmodule = stages (k := k) S 0 := by
  classical
  -- `finrank_le_one_iff` is in the root namespace, not `Module`.
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hfirst
  have hstable : ∀ x ∈ S, ∀ y ∈ stages (k := k) S 0,
      ⁅x, y⁆ ∈ stages (k := k) S 0 := by
    intro x hx y hy
    obtain ⟨a, ha⟩ := hv (⟨x, generators_mem_stages (k := k) S 0 hx⟩)
    obtain ⟨b, hb⟩ := hv (⟨y, hy⟩)
    have hxa : x = a • (v : L) := by
      exact (congrArg Subtype.val ha).symm
    have hyb : y = b • (v : L) := by
      exact (congrArg Subtype.val hb).symm
    have hxy : ⁅x, y⁆ = 0 := by
      simp only [hxa, hyb, smul_lie, lie_smul, lie_self, smul_zero]
    rw [hxy]
    exact (stages (k := k) S 0).zero_mem
  have hstop : stages (k := k) S (0 + 1) = stages (k := k) S 0 := by
    change closureStep S (stages (k := k) S 0) = stages (k := k) S 0
    apply le_antisymm
    · unfold closureStep
      refine sup_le le_rfl ?_
      apply Submodule.span_le.mpr
      rintro z ⟨x, hx, y, hy, rfl⟩
      exact hstable x hx y hy
    · exact le_closureStep S (stages (k := k) S 0)
  exact stages_stabilize_exact (k := k) S 0 hstop

/-- A sufficient direction for finite sets of arbitrary Lie generators.
The main work is a dimension-three bound on the *third finite stage*. -/
theorem finiteClosure_of_thirdStage_finrank_le_three
    (S : Set L) (hS : S.Finite)
    (hthird : Module.finrank k (stages (k := k) S 2) ≤ 3) :
    FiniteDimensional k (LieSubalgebra.lieSpan k L S) := by
  letI : FiniteDimensional k (stages (k := k) S 2) :=
    stages_finiteDimensional (k := k) S hS 2
  haveI hfirstFinite : FiniteDimensional k (stages (k := k) S 0) :=
    Submodule.finiteDimensional_of_le
      (le_trans (stages_mono (k := k) S 0) (stages_mono (k := k) S 1))
  by_cases hrank : 2 ≤ Module.finrank k (stages (k := k) S 0)
  · exact line_criterion_sufficient_rank_ge_two (k := k) S hrank hthird
  · have hrank1 : Module.finrank k (stages (k := k) S 0) ≤ 1 := by omega
    change FiniteDimensional k
      ↥((LieSubalgebra.lieSpan k L S).toSubmodule)
    rw [lieSpan_eq_firstStage_of_finrank_le_one (k := k) S hrank1]
    infer_instance

end RankOne

/-- The completely stated **one-dimensional criterion** for polynomial
vector fields with rational coefficients. No finite-dimensionality hypothesis
is added to either side: it is the proposition being decided. -/
theorem polynomialLineClosure_iff_thirdStage_le_three
    {r : ℕ} (X : Fin r → LineDerivation) :
    FiniteDimensional ℚ
        (LieSubalgebra.lieSpan ℚ LineDerivation (Set.range X)) ↔
      Module.finrank ℚ (stages (k := ℚ) (Set.range X) 2) ≤ 3 := by
  constructor
  · intro hfinite
    letI : FiniteDimensional ℚ
        (LieSubalgebra.lieSpan ℚ LineDerivation (Set.range X)) := hfinite
    have hbound := lineDerivation_finrank_le_three
      (LieSubalgebra.lieSpan ℚ LineDerivation (Set.range X))
    have hle : stages (k := ℚ) (Set.range X) 2 ≤
        (LieSubalgebra.lieSpan ℚ LineDerivation (Set.range X)).toSubmodule :=
      stages_le_lieSpan (Set.range X) 2
    exact (Submodule.finrank_mono hle).trans hbound
  · intro hthird
    exact finiteClosure_of_thirdStage_finrank_le_three
      (k := ℚ) (L := LineDerivation)
      (Set.range X) (Set.finite_range X) hthird

end Closure
