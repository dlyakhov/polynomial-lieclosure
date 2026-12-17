module

public import Closure.GenericNormalization
public import Closure.GenericPrimitiveDirection
public import Closure.GenericDirectionScaling

@[expose] public section

/-!
# Primitive polynomial form of the invariant rational direction
-/

namespace Closure.Generic

noncomputable section

open MvPolynomial

variable {k : Type*} [Field k]

theorem NormalizesDirection.smul {D : PolyDer k} {T : Fin 2 → ParamField k}
    (h : NormalizesDirection D T) (c : ParamField k) (hc : c ≠ 0) :
    NormalizesDirection D (c • T) :=
  coefficientBracket_normalizes_smul (parameterPartial k) (rationalCoefficients D)
    T c hc h

theorem exists_primitive_normalized_direction (A : LieSubalgebra k (PolyDer k))
    (T : Fin 2 → ParamField k) (hT : T ≠ 0)
    (hnorm : ∀ D ∈ A, NormalizesDirection D T) :
    ∃ V : PolyDer k, ∃ c : ParamField k,
      V ≠ 0 ∧ PrimitiveField V ∧ c ≠ 0 ∧ rationalCoefficients V = c • T ∧
      ∀ D ∈ A, NormalizesDirection D (rationalCoefficients V) := by
  obtain ⟨V,c,hV,hprimitive,hc,hrep⟩ := exists_primitive_polynomial_direction T hT
  refine ⟨V,c,hV,hprimitive,hc,hrep,?_⟩
  intro D hDA
  change NormalizesDirection D (fun i => parameterEmbedding k (V (X i)))
  rw [hrep]
  exact (hnorm D hDA).smul c hc

theorem common_homogeneous_direction_smul (T : Fin 2 → ParamField k)
    (c : ParamField k) (hc : c ≠ 0) (H : PolyDer (ParamField k))
    (hH : ∃ q : Poly (ParamField k), ∀ i : Fin 2, H (X i) = q * C (T i)) :
    ∃ q : Poly (ParamField k), ∀ i : Fin 2, H (X i) = q * C ((c • T) i) := by
  obtain ⟨q,hq⟩ := hH
  refine ⟨q * C c⁻¹, ?_⟩
  intro i
  rw [hq i, mul_assoc, ← map_mul]
  simp [Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc]

/-- Embedding polynomial coefficients in the rational function field respects
the Lie bracket because the localized partial derivatives extend `pderiv`. -/
theorem rationalCoefficients_lie (D V : PolyDer k) :
    rationalCoefficients ⁅D,V⁆ =
      rationalBracket (rationalCoefficients D) (rationalCoefficients V) := by
  funext j
  change parameterEmbedding k (D (V (X j)) - V (D (X j))) =
    ∑ i : Fin 2, (parameterEmbedding k (D (X i)) *
      parameterPartial k i (parameterEmbedding k (V (X j))) -
      parameterEmbedding k (V (X i)) *
      parameterPartial k i (parameterEmbedding k (D (X j))))
  rw [derivation_apply_two D (V (X j)), derivation_apply_two V (D (X j))]
  simp only [map_sub, parameterPartial_embedding, Fin.sum_univ_two, map_add, map_mul]
  ring

/-- A polynomial vector parallel to a primitive polynomial vector has a
polynomial multiplier.  This is Euclid's lemma in `k[x₁,x₂]`. -/
theorem PrimitiveField.multiple_of_determinant_zero {V W : PolyDer k}
    (hV : PrimitiveField V) (hdet : polynomialDeterminant V W = 0) :
    ∃ a : Poly k, W = a • V := by
  change IsRelPrime (V (X 0)) (V (X 1)) at hV
  change V (X 0) * W (X 1) - V (X 1) * W (X 0) = 0 at hdet
  have he := sub_eq_zero.mp hdet
  by_cases h0 : V (X 0) = 0
  · have hu : IsUnit (V (X 1)) := hV (h0 ▸ dvd_zero _) dvd_rfl
    have h1 : V (X 1) ≠ 0 := hu.ne_zero
    have hw0 : W (X 0) = 0 := by
      have hz : V (X 1) * W (X 0) = 0 := by simpa [h0] using he.symm
      exact (mul_eq_zero.mp hz).resolve_left h1
    obtain ⟨a,ha⟩ := (show V (X 1) ∣ W (X 1) from hu.dvd)
    refine ⟨a,?_⟩
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i
    · simp [Derivation.smul_apply, smul_eq_mul, h0, hw0]
    · simpa [Derivation.smul_apply, smul_eq_mul, mul_comm] using ha
  · have hdvd : V (X 0) ∣ W (X 0) :=
      hV.dvd_of_dvd_mul_left (he ▸ dvd_mul_right (V (X 0)) (W (X 1)))
    obtain ⟨a,ha⟩ := hdvd
    have h1 : W (X 1) = a * V (X 1) := by
      apply mul_left_cancel₀ h0
      rw [he, ha]
      ring
    refine ⟨a,?_⟩
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i
    · simpa [Derivation.smul_apply, smul_eq_mul, mul_comm] using ha
    · simpa [Derivation.smul_apply, smul_eq_mul] using h1

/-- For a primitive polynomial representative, rational normalization is
already polynomial normalization. -/
theorem NormalizesDirection.polynomial {D V : PolyDer k} (hV : PrimitiveField V)
    (h : NormalizesDirection D (rationalCoefficients V)) :
    ∃ a : Poly k, ⁅D,V⁆ = a • V := by
  obtain ⟨a,ha⟩ := h
  rw [← rationalCoefficients_lie] at ha
  apply hV.multiple_of_determinant_zero
  apply parameterEmbedding_injective k
  simp only [polynomialDeterminant, map_sub, map_mul, map_zero]
  have he0 := congrFun ha 0
  have he1 := congrFun ha 1
  simp only [rationalCoefficients, Pi.smul_apply, smul_eq_mul] at he0 he1
  rw [he0, he1]
  ring

variable [CharZero k]

/-- Primitive form over the original coefficient field, retaining the common
direction of all higher Taylor pieces and its rational normalization. -/
theorem abelian_generic_primitive_direction (A : LieSubalgebra k (PolyDer k))
    (hA : ¬ FiniteDimensional k A) {D E : PolyDer k}
    (hDA : D ∈ A) (hEA : E ∈ A) (hdet : polynomialDeterminant D E ≠ 0)
    (habelian : HigherAbelian (genericAlgebra A)) :
    ∃ V : PolyDer k, V ≠ 0 ∧ PrimitiveField V ∧
      (∀ d : ℕ, 2 ≤ d → ∀ H ∈ jetPiece (genericAlgebra A) d,
        ∃ q : Poly (ParamField k), ∀ i : Fin 2,
          H (X i) = q * C (rationalCoefficients V i)) ∧
      ∀ X ∈ A, NormalizesDirection X (rationalCoefficients V) := by
  obtain ⟨T,hT,hdir,hnorm⟩ :=
    abelian_generic_rational_direction A hA hDA hEA hdet habelian
  obtain ⟨V,c,hV,hprimitive,hc,hrep,hVnorm⟩ :=
    exists_primitive_normalized_direction A T hT hnorm
  refine ⟨V,hV,hprimitive,?_,hVnorm⟩
  intro d hd H hH
  rw [hrep]
  exact common_homogeneous_direction_smul T c hc H (hdir d hd H hH)

/-- The abelian generic branch yields a primitive polynomial direction with
polynomial normalizer coefficients for every original field. -/
theorem abelian_generic_polynomial_direction (A : LieSubalgebra k (PolyDer k))
    (hA : ¬ FiniteDimensional k A) {D E : PolyDer k}
    (hDA : D ∈ A) (hEA : E ∈ A) (hdet : polynomialDeterminant D E ≠ 0)
    (habelian : HigherAbelian (genericAlgebra A)) :
    ∃ V : PolyDer k, V ≠ 0 ∧ PrimitiveField V ∧
      (∀ d : ℕ, 2 ≤ d → ∀ H ∈ jetPiece (genericAlgebra A) d,
        ∃ q : Poly (ParamField k), ∀ i : Fin 2,
          H (X i) = q * C (rationalCoefficients V i)) ∧
      ∀ X ∈ A, ∃ a : Poly k, ⁅X,V⁆ = a • V := by
  obtain ⟨V,hV,hprimitive,hdir,hnorm⟩ :=
    abelian_generic_primitive_direction A hA hDA hEA hdet habelian
  exact ⟨V,hV,hprimitive,hdir,fun X hXA => (hnorm X hXA).polynomial hprimitive⟩

end
end Closure.Generic
