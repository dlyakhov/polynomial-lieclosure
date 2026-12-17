module

public import Closure.TangentIdealGeneration
public import Closure.TangentDeterminantQuotient

@[expose] public section

/-!
# Tangent ideal generation from polynomial determinant relations

The finite input data consist of polynomial identities with coefficients in k.
They certify the actual transverse quotient and generate the actual tangent
ideal by adjoint words in the original generators. No termination assertion
about enumerating these words is included.
-/

namespace Closure.Tangent

noncomputable section

open Closure.Generic

variable {k : Type*} [Field k]
variable {ι κ : Type*} [Fintype κ]

/-- Recorded constant-coefficient relations between transverse determinants. -/
def DeterminantRelations (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (X : ι → A) (Q : κ → A) (c : ι → κ → k) (b : κ → κ → κ → k) : Prop :=
  (∀ i, polynomialDeterminant V ((X i : A) : PolyDer k) =
    ∑ j, c i j • polynomialDeterminant V ((Q j : A) : PolyDer k)) ∧
  ∀ i j, polynomialDeterminant V ((⁅Q i,Q j⁆ : A) : PolyDer k) =
    ∑ a, b i j a • polynomialDeterminant V ((Q a : A) : PolyDer k)

theorem generatorResidual_tangent_of_relation
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V)
    (X : ι → A) (Q : κ → A) (c : ι → κ → k) (i : ι)
    (h : polynomialDeterminant V ((X i : A) : PolyDer k) =
      ∑ j, c i j • polynomialDeterminant V ((Q j : A) : PolyDer k)) :
    generatorResidual X Q c i ∈ tangentIdeal A V hnorm := by
  change generatorResidual X Q c i ∈ (tangentIdeal A V hnorm).toSubmodule
  rw [← algebraDeterminantMap_ker A V hnorm hV]
  change algebraDeterminantMap A V (generatorResidual X Q c i) = 0
  simp only [generatorResidual, map_sub, map_sum, map_smul,
    algebraDeterminantMap_apply, h, sub_self]

theorem bracketResidual_tangent_of_relation
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V)
    (Q : κ → A) (b : κ → κ → κ → k) (i j : κ)
    (h : polynomialDeterminant V ((⁅Q i,Q j⁆ : A) : PolyDer k) =
      ∑ a, b i j a • polynomialDeterminant V ((Q a : A) : PolyDer k)) :
    bracketResidual Q b i j ∈ tangentIdeal A V hnorm := by
  change bracketResidual Q b i j ∈ (tangentIdeal A V hnorm).toSubmodule
  rw [← algebraDeterminantMap_ker A V hnorm hV]
  change algebraDeterminantMap A V (bracketResidual Q b i j) = 0
  simp only [bracketResidual, map_sub, map_sum, map_smul,
    algebraDeterminantMap_apply, h, sub_self]

theorem determinantRelations_test
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (X : ι → A) (Q : κ → A) (c : ι → κ → k) (b : κ → κ → κ → k)
    (h : DeterminantRelations A V X Q c b) : DeterminantQuotientTest A V X Q := by
  constructor
  · intro i
    rw [h.1 i]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  · intro i j
    rw [h.2 i j]
    apply Submodule.sum_mem
    intro a ha
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)

/-- The polynomial identities imply the full ideal-generation formula.
The direct complement in the conclusion is a vector-space complement. -/
theorem tangent_residual_ideal_generation [Finite ι]
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V)
    (X : ι → A) (Q : κ → A) (c : ι → κ → k) (b : κ → κ → κ → k)
    (hgen : LieSubalgebra.lieSpan k A (Set.range X) = ⊤)
    (hrel : DeterminantRelations A V X Q c b)
    (hlin : LinearIndependent k
      (fun j => polynomialDeterminant V ((Q j : A) : PolyDer k))) :
    (quotientResiduals X Q c b).Finite ∧
      adjointSpan (k := k) (Set.range X) (quotientResiduals X Q c b) =
        (tangentIdeal A V hnorm).toSubmodule ∧
      IsCompl (Submodule.span k (Set.range Q)) (tangentIdeal A V hnorm).toSubmodule := by
  apply finite_residual_set_generates_ideal X Q c b (tangentIdeal A V hnorm) hgen
  · intro i
    exact generatorResidual_tangent_of_relation A V hnorm hV X Q c i (hrel.1 i)
  · intro i j
    exact bracketResidual_tangent_of_relation A V hnorm hV Q b i j (hrel.2 i j)
  · exact quotient_lifts_disjoint (tangentIdeal A V hnorm) Q
      ((quotient_independent_iff_determinants A V hnorm hV Q).mpr hlin)

/-- A single finite certificate gives both the quotient dimension and all
tangent-ideal generators. The ideal itself may still be infinite-dimensional. -/
theorem tangent_residual_reduction [Fintype ι]
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V)
    (X : ι → A) (Q : κ → A) (c : ι → κ → k) (b : κ → κ → κ → k)
    (hgen : LieSubalgebra.lieSpan k A (Set.range X) = ⊤)
    (hrel : DeterminantRelations A V X Q c b)
    (hlin : LinearIndependent k
      (fun j => polynomialDeterminant V ((Q j : A) : PolyDer k))) :
    FiniteDimensional k (A ⧸ tangentIdeal A V hnorm) ∧
      Module.finrank k (A ⧸ tangentIdeal A V hnorm) = Fintype.card κ ∧
      (quotientResiduals X Q c b).Finite ∧
      adjointSpan (k := k) (Set.range X) (quotientResiduals X Q c b) =
        (tangentIdeal A V hnorm).toSubmodule ∧
      IsCompl (Submodule.span k (Set.range Q)) (tangentIdeal A V hnorm).toSubmodule := by
  have htest := determinantRelations_test A V X Q c b hrel
  exact ⟨tangent_quotient_finiteDimensional_of_test A V hnorm hV X Q hgen htest,
    tangent_quotient_finrank_eq_of_test A V hnorm hV X Q hgen htest hlin,
    tangent_residual_ideal_generation A V hnorm hV X Q c b hgen hrel hlin⟩

end
end Closure.Tangent
