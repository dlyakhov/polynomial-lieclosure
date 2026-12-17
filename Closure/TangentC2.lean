module

public import Closure.RationalTangentRankThree
public import Closure.TangentRankObstruction

@[expose] public section

/-!
# The full tangent certificate C2

Four ground-field independent tangent fields and three constants-field
independent tangent fields cannot lie in a finite-dimensional polynomial
Lie algebra. In particular, four supplied fields suffice when any three
have nonzero polynomial Wronskian. This includes constants-field rank three,
where their Wronskian of order four can vanish.
-/

noncomputable section

namespace Closure.TangentRankThree

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

open Closure.Generic Closure.Tangent Closure.DifferentialTangent

variable {k : Type*} [Field k] [CharZero k]

theorem rational_not_finiteDimensional_of_four_and_three
    (δ : Derivation k (ParamField k) (ParamField k)) (hδ : δ ≠ 0)
    (W : Submodule k (ParamField k)) (hW : BracketClosed δ W)
    (f : Fin 4 → ParamField k) (hf : ∀ j, f j ∈ W)
    (hfour : LinearIndependent k f)
    (g : Fin 3 → ParamField k) (hg : ∀ j, g j ∈ W)
    (hthree : LinearIndependent (constantsField δ) g) :
    ¬ FiniteDimensional k W := by
  intro hfin
  let := hfin
  let J := constantsSpan δ W
  let : FiniteDimensional (constantsField δ) J := constantsSpan_finiteDimensional δ W
  have hthreeJ : LinearIndependent (constantsField δ)
      (fun j => (⟨g j,Submodule.subset_span (hg j)⟩ : J)) := by
    apply LinearIndependent.of_comp J.subtype
    exact hthree
  have hdim : 3 ≤ Module.finrank (constantsField δ) J := by
    simpa using hthreeJ.fintype_card_le_finrank
  have heq := rational_finrank_eq_three_of_constants_rank_ge_three δ hδ W hW hdim
  have hfourW : LinearIndependent k (fun j => (⟨f j,hf j⟩ : W)) := by
    apply LinearIndependent.of_comp W.subtype
    exact hfour
  have hcard : 4 ≤ Module.finrank k W := by
    simpa using hfourW.fintype_card_le_finrank
  omega

/-- The rank formulation of C2 for a four-element coefficient family. -/
theorem rational_not_finiteDimensional_of_four_and_rank_ge_three
    (δ : Derivation k (ParamField k) (ParamField k)) (hδ : δ ≠ 0)
    (W : Submodule k (ParamField k)) (hW : BracketClosed δ W)
    (f : Fin 4 → ParamField k) (hf : ∀ j, f j ∈ W)
    (hfour : LinearIndependent k f)
    (hthree : 3 ≤ Module.finrank (constantsField δ)
      (Submodule.span (constantsField δ) (Set.range f))) :
    ¬ FiniteDimensional k W := by
  intro hfin
  let := hfin
  let : FiniteDimensional (constantsField δ) (constantsSpan δ W) :=
    constantsSpan_finiteDimensional δ W
  have hle : Submodule.span (constantsField δ) (Set.range f) ≤ constantsSpan δ W := by
    apply Submodule.span_le.mpr
    rintro x ⟨j,rfl⟩
    exact Submodule.subset_span (hf j)
  have hdim := hthree.trans (Submodule.finrank_mono hle)
  have heq := rational_finrank_eq_three_of_constants_rank_ge_three δ hδ W hW hdim
  have hfourW : LinearIndependent k (fun j => (⟨f j,hf j⟩ : W)) := by
    apply LinearIndependent.of_comp W.subtype
    exact hfour
  have hcard : 4 ≤ Module.finrank k W := by
    simpa using hfourW.fintype_card_le_finrank
  omega

end Closure.TangentRankThree

namespace Closure.Tangent

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

open Closure.Generic Closure.DifferentialTangent Closure.TangentRankThree

variable {k : Type*} [Field k] [CharZero k]

/-- The full polynomial C2 certificate in its finite Wronskian form.
The direction need only be nonzero; it need not be primitive or normalized. -/
theorem not_finiteDimensional_of_four_independent_and_three_wronskian
    (A : LieSubalgebra k (PolyDer k)) {V : PolyDer k} (hV : V ≠ 0)
    (f : Fin 4 → Poly k) (hf : ∀ j, f j • V ∈ A)
    (hlin : LinearIndependent k f) (pick : Fin 3 → Fin 4)
    (hw : polynomialWronskian V (fun j => f (pick j)) ≠ 0) :
    ¬ FiniteDimensional k A := by
  intro hfin
  let := hfin
  have hWfin := tangentRationalCoefficients_finiteDimensional A hV
  apply rational_not_finiteDimensional_of_four_and_three
    (rationalExtension V) (rationalExtension_ne_zero hV)
    (tangentRationalCoefficients A V) (tangentRationalCoefficients_bracketClosed A V)
    (fun j => parameterEmbedding k (f j))
    (fun j => ⟨f j,hf j,rfl⟩)
    (hlin.map' (parameterEmbedding k).toLinearMap
      (LinearMap.ker_eq_bot.mpr (parameterEmbedding_injective k)))
    (fun j => parameterEmbedding k (f (pick j)))
    (fun j => ⟨f (pick j),hf (pick j),rfl⟩)
    ((polynomialWronskian_ne_zero_iff_linearIndependent V (fun j => f (pick j))).mp hw)
  exact hWfin

/-- C2 stated with ground-field independence of the actual vector fields. -/
theorem not_finiteDimensional_of_four_fields_and_three_wronskian
    (A : LieSubalgebra k (PolyDer k)) {V : PolyDer k} (hV : V ≠ 0)
    (f : Fin 4 → Poly k) (hf : ∀ j, f j • V ∈ A)
    (hlin : LinearIndependent k (fun j => f j • V)) (pick : Fin 3 → Fin 4)
    (hw : polynomialWronskian V (fun j => f (pick j)) ≠ 0) :
    ¬ FiniteDimensional k A := by
  apply not_finiteDimensional_of_four_independent_and_three_wronskian A hV f hf
    (LinearIndependent.of_comp (polynomialMultiplier V) hlin) pick hw

/-- The original rank formulation: four k-independent tangent fields whose
coefficients have constants-field rank at least three. -/
theorem not_finiteDimensional_of_four_independent_and_constants_rank_ge_three
    (A : LieSubalgebra k (PolyDer k)) {V : PolyDer k} (hV : V ≠ 0)
    (f : Fin 4 → Poly k) (hf : ∀ j, f j • V ∈ A)
    (hlin : LinearIndependent k f)
    (hthree : 3 ≤ Module.finrank (constantsField (rationalExtension V))
      (Submodule.span (constantsField (rationalExtension V))
        (Set.range (fun j => parameterEmbedding k (f j))))) :
    ¬ FiniteDimensional k A := by
  intro hfin
  let := hfin
  apply rational_not_finiteDimensional_of_four_and_rank_ge_three
    (rationalExtension V) (rationalExtension_ne_zero hV)
    (tangentRationalCoefficients A V) (tangentRationalCoefficients_bracketClosed A V)
    (fun j => parameterEmbedding k (f j))
    (fun j => ⟨f j,hf j,rfl⟩)
    (hlin.map' (parameterEmbedding k).toLinearMap
      (LinearMap.ker_eq_bot.mpr (parameterEmbedding_injective k))) hthree
  exact tangentRationalCoefficients_finiteDimensional A hV

/-- C2 applied directly to the polynomial Lie algebra generated by S. -/
theorem generated_not_finiteDimensional_of_C2
    (S : Set (PolyDer k)) {V : PolyDer k} (hV : V ≠ 0)
    (f : Fin 4 → Poly k)
    (hf : ∀ j, f j • V ∈ LieSubalgebra.lieSpan k (PolyDer k) S)
    (hlin : LinearIndependent k f) (pick : Fin 3 → Fin 4)
    (hw : polynomialWronskian V (fun j => f (pick j)) ≠ 0) :
    ¬ FiniteDimensional k (LieSubalgebra.lieSpan k (PolyDer k) S) :=
  not_finiteDimensional_of_four_independent_and_three_wronskian _ hV f hf hlin pick hw

end Closure.Tangent
end
