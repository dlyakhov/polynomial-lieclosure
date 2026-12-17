module

public import Closure.TangentDeterminantQuotient
public import Closure.TangentRationalExtension
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

@[expose] public section

/-!
# The transverse quotient when all rational first integrals are constants

For normalized directions, all transverse determinants satisfy the same
first-order equation. Their ratios are therefore rational first integrals.
If the first-integral field contains only the base constants, the transverse
quotient is a cyclic vector space and is finite-dimensional of dimension at
most one. No classification theorem is used.
-/

namespace Closure.Tangent

noncomputable section

open MvPolynomial Closure.Generic

variable {k : Type*} [Field k]

def polynomialDivergence (V : PolyDer k) : Poly k :=
  pderiv 0 (V (X 0)) + pderiv 1 (V (X 1))

/-- The determinant identity before imposing normalization. -/
theorem polynomial_determinant_derivative (V D : PolyDer k) :
    V (polynomialDeterminant V D) =
      polynomialDivergence V * polynomialDeterminant V D -
        polynomialDeterminant V ⁅D,V⁆ := by
  simp only [polynomialDeterminant, polynomialDivergence, map_sub,
    Derivation.leibniz, Derivation.commutator_apply, smul_eq_mul]
  rw [derivation_apply_two V (V (X 0)), derivation_apply_two V (V (X 1)),
    derivation_apply_two D (V (X 0)), derivation_apply_two D (V (X 1))]
  ring

/-- Normalization gives a common scalar differential equation for determinants. -/
theorem normalizer_determinant_derivative (V D : PolyDer k)
    (hD : Normalizes D V) :
    V (polynomialDeterminant V D) =
      polynomialDivergence V * polynomialDeterminant V D := by
  obtain ⟨a,ha⟩ := hD
  rw [polynomial_determinant_derivative, ha]
  simp only [polynomialDeterminant, Derivation.smul_apply, smul_eq_mul]
  ring

/-- A ratio of transverse determinants is a first integral, including the
zero-denominator convention of the field. -/
theorem normalizer_determinant_ratio_firstIntegral (V D E : PolyDer k)
    (hD : Normalizes D V) (hE : Normalizes E V) :
    rationalExtension V
      (parameterEmbedding k (polynomialDeterminant V D) /
        parameterEmbedding k (polynomialDeterminant V E)) = 0 := by
  rw [Derivation.leibniz_div]
  simp only [rationalExtension_embedding, normalizer_determinant_derivative V D hD,
    normalizer_determinant_derivative V E hE, map_mul, smul_eq_mul]
  ring

/-- The exact meaning of having no rational first integrals beyond constants. -/
def HasOnlyConstantFirstIntegrals (V : PolyDer k) : Prop :=
  ∀ u : ParamField k, rationalExtension V u = 0 →
    ∃ c : k, algebraMap k (ParamField k) c = u

theorem hasOnlyConstantFirstIntegrals_iff (V : PolyDer k) :
    HasOnlyConstantFirstIntegrals V ↔ firstIntegrals V = ⊥ := by
  constructor
  · intro h
    apply le_antisymm ?_ bot_le
    intro u hu
    exact h u hu
  · intro h u hu
    have hmem : u ∈ firstIntegrals V := hu
    rw [h] at hmem
    exact hmem

theorem determinants_proportional_of_constant_firstIntegrals
    (V D E : PolyDer k) (hD : Normalizes D V) (hE : Normalizes E V)
    (hconst : HasOnlyConstantFirstIntegrals V)
    (hEne : polynomialDeterminant V E ≠ 0) :
    ∃ c : k, polynomialDeterminant V D = c • polynomialDeterminant V E := by
  obtain ⟨c,hc⟩ := hconst _ (normalizer_determinant_ratio_firstIntegral V D E hD hE)
  have hden : parameterEmbedding k (polynomialDeterminant V E) ≠ 0 := by
    intro h
    exact hEne (parameterEmbedding_injective k (by simpa using h))
  refine ⟨c, parameterEmbedding_injective k ?_⟩
  rw [map_smul, Algebra.smul_def]
  exact (div_eq_iff hden).mp hc.symm

/-- With constant first-integral field, every quotient class is a scalar
multiple of one fixed class. The class is zero when the quotient is zero. -/
theorem tangent_quotient_cyclic_of_constant_firstIntegrals
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V)
    (hconst : HasOnlyConstantFirstIntegrals V) :
    ∃ q : A ⧸ tangentIdeal A V hnorm, ∀ z, ∃ c : k, c • q = z := by
  let I := tangentIdeal A V hnorm
  let F := transverseCoordinateMap A V hnorm hV
  have hF : Function.Injective F := transverseCoordinateMap_injective A V hnorm hV
  by_cases h : ∃ E : A, polynomialDeterminant V (E : PolyDer k) ≠ 0
  · obtain ⟨E,hE⟩ := h
    refine ⟨quotientProjection I E, ?_⟩
    intro z
    obtain ⟨D,rfl⟩ := quotientProjection_surjective I z
    obtain ⟨c,hc⟩ := determinants_proportional_of_constant_firstIntegrals
      V (D : PolyDer k) (E : PolyDer k) (hnorm D D.property) (hnorm E E.property)
      hconst hE
    refine ⟨c,hF ?_⟩
    simpa only [map_smul, F, I, transverseCoordinateMap_projection] using hc.symm
  · refine ⟨0, ?_⟩
    intro z
    obtain ⟨D,rfl⟩ := quotientProjection_surjective I z
    refine ⟨0, ?_⟩
    have hD : polynomialDeterminant V (D : PolyDer k) = 0 := by
      by_contra hne
      exact h ⟨D,hne⟩
    apply hF
    simpa only [zero_smul, map_zero, F, I, transverseCoordinateMap_projection] using hD.symm

/-- Finite-dimensionality is part of the conclusion; the bound on `finrank`
alone would not express this for an infinite-dimensional vector space. -/
theorem tangent_quotient_dimension_le_one_of_constant_firstIntegrals
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V)
    (hconst : HasOnlyConstantFirstIntegrals V) :
    FiniteDimensional k (A ⧸ tangentIdeal A V hnorm) ∧
      Module.finrank k (A ⧸ tangentIdeal A V hnorm) ≤ 1 := by
  obtain ⟨q,hq⟩ := tangent_quotient_cyclic_of_constant_firstIntegrals A V hnorm hV hconst
  refine ⟨Module.Finite.of_surjective
    (LinearMap.toSpanSingleton k (A ⧸ tangentIdeal A V hnorm) q) hq, ?_⟩
  exact finrank_le_one q hq

theorem tangent_quotient_dimension_le_one_of_firstIntegrals_eq_bot
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V)
    (hconst : firstIntegrals V = ⊥) :
    FiniteDimensional k (A ⧸ tangentIdeal A V hnorm) ∧
      Module.finrank k (A ⧸ tangentIdeal A V hnorm) ≤ 1 :=
  tangent_quotient_dimension_le_one_of_constant_firstIntegrals A V hnorm hV
    ((hasOnlyConstantFirstIntegrals_iff V).mpr hconst)

end

end Closure.Tangent
