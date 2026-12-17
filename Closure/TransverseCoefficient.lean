module

public import Closure.TangentConstantFieldQuotient
public import Closure.TangentFirstIntegralFaithful

@[expose] public section

/-!
# A transverse coefficient over the actual field of first integrals

A fixed transverse polynomial field identifies the restrictions of all
normalizers with scalar multiples of one derivation. The scalar is a ratio
of polynomial determinants. Its kernel is the actual tangent ideal.
The induced derivation has only ground-field constants in characteristic zero.
No parametrization or rationality theorem for the first-integral field is used.
-/

namespace Closure.Tangent

noncomputable section

open MvPolynomial Closure.Generic

variable {k : Type*} [Field k]

theorem embedded_polynomialDeterminant (V D : PolyDer k) :
    parameterEmbedding k (polynomialDeterminant V D) =
      rationalCoefficients V 0 * rationalCoefficients D 1 -
        rationalCoefficients V 1 * rationalCoefficients D 0 := by
  simp only [polynomialDeterminant, map_sub, map_mul, rationalCoefficients]

theorem embedded_polynomialDeterminant_ne_zero (V E : PolyDer k)
    (hE : polynomialDeterminant V E ≠ 0) :
    parameterEmbedding k (polynomialDeterminant V E) ≠ 0 := by
  intro hz
  exact hE (parameterEmbedding_injective k (by simpa using hz))

/-- Ratios of transverse determinants are genuine elements of the
first-integral field and depend linearly on the normalizing field over k. -/
def transverseCoefficient (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (E : A) : A →ₗ[k] firstIntegrals V where
  toFun Y := ⟨parameterEmbedding k (polynomialDeterminant V (Y : PolyDer k)) /
    parameterEmbedding k (polynomialDeterminant V (E : PolyDer k)),
    normalizer_determinant_ratio_firstIntegral V Y E
      (hnorm Y Y.property) (hnorm E E.property)⟩
  map_add' Y Z := by
    apply Subtype.ext
    change parameterEmbedding k (algebraDeterminantMap A V (Y+Z)) / _ = _
    rw [map_add, map_add, add_div]
    rfl
  map_smul' c Y := by
    apply Subtype.ext
    change parameterEmbedding k (algebraDeterminantMap A V (c • Y)) / _ = _
    rw [map_smul, map_smul, smul_div_assoc]
    rfl

@[simp] theorem transverseCoefficient_apply
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (E Y : A) :
    ((transverseCoefficient A V hnorm E Y : firstIntegrals V) : ParamField k) =
      parameterEmbedding k (polynomialDeterminant V (Y : PolyDer k)) /
        parameterEmbedding k (polynomialDeterminant V (E : PolyDer k)) := rfl

/-- On first integrals, the coefficient is the exact scalar multiplier of
the restriction of the chosen transverse field. -/
theorem firstIntegralRestriction_eq_transverseCoefficient_smul
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (E : A)
    (hE : polynomialDeterminant V (E : PolyDer k) ≠ 0) (Y : A) :
    firstIntegralRestriction A V hnorm Y =
      transverseCoefficient A V hnorm E Y • firstIntegralRestriction A V hnorm E := by
  apply Derivation.ext
  intro u
  apply Subtype.ext
  change rationalExtension (Y : PolyDer k) (u : ParamField k) =
    (parameterEmbedding k (polynomialDeterminant V (Y : PolyDer k)) /
      parameterEmbedding k (polynomialDeterminant V (E : PolyDer k))) *
        rationalExtension (E : PolyDer k) (u : ParamField k)
  rw [div_mul_eq_mul_div, eq_div_iff (embedded_polynomialDeterminant_ne_zero V E hE)]
  have hu : rationalExtension V (u : ParamField k) = 0 := u.property
  rw [rationalExtension_apply_two] at hu
  simp only [rationalExtension_apply_two, embedded_polynomialDeterminant]
  linear_combination
    (rationalCoefficients E 1 * rationalCoefficients Y 0 -
      rationalCoefficients E 0 * rationalCoefficients Y 1) * hu

theorem transverseCoefficient_kernel_eq
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V) (E : A)
    (hE : polynomialDeterminant V (E : PolyDer k) ≠ 0) :
    LinearMap.ker (transverseCoefficient A V hnorm E) =
      (tangentIdeal A V hnorm).toSubmodule := by
  ext Y
  change transverseCoefficient A V hnorm E Y = 0 ↔ IsTangent V (Y : PolyDer k)
  rw [tangent_iff_determinant_eq_zero hV]
  constructor
  · intro h
    have he := congrArg (fun u : firstIntegrals V => (u : ParamField k)) h
    change parameterEmbedding k (polynomialDeterminant V (Y : PolyDer k)) /
      parameterEmbedding k (polynomialDeterminant V (E : PolyDer k)) = 0 at he
    have hz := (div_eq_zero_iff).mp he
    have hn := hz.resolve_right (embedded_polynomialDeterminant_ne_zero V E hE)
    exact parameterEmbedding_injective k (by simpa using hn)
  · intro h
    apply Subtype.ext
    change parameterEmbedding k (polynomialDeterminant V (Y : PolyDer k)) / _ = 0
    simp [h]

/-- The coefficient is faithful after quotienting by the tangent ideal. -/
def quotientTransverseCoefficient
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V) (E : A)
    (hE : polynomialDeterminant V (E : PolyDer k) ≠ 0) :
    A ⧸ tangentIdeal A V hnorm →ₗ[k] firstIntegrals V :=
  (tangentIdeal A V hnorm).toSubmodule.liftQ (transverseCoefficient A V hnorm E)
    (transverseCoefficient_kernel_eq A V hnorm hV E hE).symm.le

@[simp] theorem quotientTransverseCoefficient_projection
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V) (E : A)
    (hE : polynomialDeterminant V (E : PolyDer k) ≠ 0) (Y : A) :
    quotientTransverseCoefficient A V hnorm hV E hE
      (quotientProjection (tangentIdeal A V hnorm) Y) =
      transverseCoefficient A V hnorm E Y := rfl

theorem quotientTransverseCoefficient_injective
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V) (E : A)
    (hE : polynomialDeterminant V (E : PolyDer k) ≠ 0) :
    Function.Injective (quotientTransverseCoefficient A V hnorm hV E hE) := by
  apply LinearMap.ker_eq_bot.mp
  exact Submodule.ker_liftQ_eq_bot _ _ _
    (transverseCoefficient_kernel_eq A V hnorm hV E hE).le

/-- The coefficient intertwines the bracket with the scalar differential
bracket associated with the nonzero transverse restriction. -/
theorem transverseCoefficient_bracket
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (E : A)
    (hE : polynomialDeterminant V (E : PolyDer k) ≠ 0)
    (hD : firstIntegralRestriction A V hnorm E ≠ 0) (Y Z : A) :
    transverseCoefficient A V hnorm E ⁅Y,Z⁆ =
      transverseCoefficient A V hnorm E Y *
        firstIntegralRestriction A V hnorm E (transverseCoefficient A V hnorm E Z) -
      transverseCoefficient A V hnorm E Z *
        firstIntegralRestriction A V hnorm E (transverseCoefficient A V hnorm E Y) := by
  apply tangent_multiplier_injective hD
  calc
    _ = firstIntegralRestriction A V hnorm ⁅Y,Z⁆ :=
      (firstIntegralRestriction_eq_transverseCoefficient_smul A V hnorm E hE ⁅Y,Z⁆).symm
    _ = ⁅firstIntegralRestriction A V hnorm Y, firstIntegralRestriction A V hnorm Z⁆ :=
      (firstIntegralRestriction A V hnorm).map_lie Y Z
    _ = ⁅transverseCoefficient A V hnorm E Y • firstIntegralRestriction A V hnorm E,
          transverseCoefficient A V hnorm E Z • firstIntegralRestriction A V hnorm E⁆ :=
      congrArg₂ (fun P Q : Derivation k (firstIntegrals V) (firstIntegrals V) => ⁅P,Q⁆)
        (firstIntegralRestriction_eq_transverseCoefficient_smul A V hnorm E hE Y)
        (firstIntegralRestriction_eq_transverseCoefficient_smul A V hnorm E hE Z)
    _ = _ := tangent_bracket (firstIntegralRestriction A V hnorm E)
      (transverseCoefficient A V hnorm E Y) (transverseCoefficient A V hnorm E Z)

theorem quotientTransverseCoefficient_bracket
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V) (E : A)
    (hE : polynomialDeterminant V (E : PolyDer k) ≠ 0)
    (hD : firstIntegralRestriction A V hnorm E ≠ 0)
    (q r : A ⧸ tangentIdeal A V hnorm) :
    quotientTransverseCoefficient A V hnorm hV E hE ⁅q,r⁆ =
      quotientTransverseCoefficient A V hnorm hV E hE q *
        firstIntegralRestriction A V hnorm E
          (quotientTransverseCoefficient A V hnorm hV E hE r) -
      quotientTransverseCoefficient A V hnorm hV E hE r *
        firstIntegralRestriction A V hnorm E
          (quotientTransverseCoefficient A V hnorm hV E hE q) := by
  induction q using Submodule.Quotient.induction_on with
  | _ Y =>
    induction r using Submodule.Quotient.induction_on with
    | _ Z =>
      exact transverseCoefficient_bracket A V hnorm E hE hD Y Z

variable [CharZero k]

/-- Two independent planar fields have only ground-field common rational
constants. Hence the transverse restriction on the first-integral field
has no constants beyond k. -/
theorem firstIntegralRestriction_constants_eq_base
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (E : A)
    (hE : polynomialDeterminant V (E : PolyDer k) ≠ 0)
    (u : firstIntegrals V) (hu : firstIntegralRestriction A V hnorm E u = 0) :
    ∃ c : k, algebraMap k (firstIntegrals V) c = u := by
  have hv : rationalExtension V (u : ParamField k) = 0 := u.property
  have he : rationalExtension (E : PolyDer k) (u : ParamField k) = 0 :=
    congrArg (fun z : firstIntegrals V => (z : ParamField k)) hu
  rw [rationalExtension_apply_two] at hv he
  have hd : rationalCoefficients V 0 * rationalCoefficients E 1 -
      rationalCoefficients V 1 * rationalCoefficients E 0 ≠ 0 := by
    rw [← embedded_polynomialDeterminant]
    exact embedded_polynomialDeterminant_ne_zero V E hE
  obtain ⟨c,hc⟩ := (rational_common_constants_iff (u : ParamField k)).mp (by
    intro i
    fin_cases i
    · have h : (rationalCoefficients V 0 * rationalCoefficients E 1 -
          rationalCoefficients V 1 * rationalCoefficients E 0) *
          parameterPartial k 0 (u : ParamField k) = 0 := by
        linear_combination rationalCoefficients E 1 * hv - rationalCoefficients V 1 * he
      exact (mul_eq_zero.mp h).resolve_left hd
    · have h : (rationalCoefficients V 0 * rationalCoefficients E 1 -
          rationalCoefficients V 1 * rationalCoefficients E 0) *
          parameterPartial k 1 (u : ParamField k) = 0 := by
        linear_combination rationalCoefficients V 0 * he - rationalCoefficients E 0 * hv
      exact (mul_eq_zero.mp h).resolve_left hd)
  exact ⟨c,Subtype.ext hc⟩

theorem firstIntegralRestriction_pivot_ne_zero
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V)
    (hfield : firstIntegrals V ≠ ⊥) (E : A)
    (hE : polynomialDeterminant V (E : PolyDer k) ≠ 0) :
    firstIntegralRestriction A V hnorm E ≠ 0 := by
  intro hz
  have hmem : E ∈ LinearMap.ker (firstIntegralRestriction A V hnorm).toLinearMap := hz
  rw [firstIntegralRestriction_kernel_eq_of_firstIntegrals_ne_bot A V hnorm hV hfield] at hmem
  exact hE ((tangent_iff_determinant_eq_zero hV).mp hmem)

end
end Closure.Tangent
