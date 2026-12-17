module

public import Closure.TangentConstants
public import Closure.TangentIdeal

@[expose] public section

/-!
# The transverse quotient acts on the field of first integrals

The action is an actual Lie algebra homomorphism obtained by factoring the
restriction map through its proved tangent-ideal kernel inclusion.
-/

namespace Closure.Tangent

noncomputable section

open Closure.Generic

variable {k : Type*} [Field k]

theorem tangentIdeal_le_restriction_kernel
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) (hnorm : NormalizedBy A V) :
    (tangentIdeal A V hnorm).toSubmodule ≤
      LinearMap.ker (firstIntegralRestriction A V hnorm).toLinearMap := by
  intro X hX
  exact firstIntegralRestriction_tangent_zero A V hnorm X hX

/-- The induced action of A/I on the actual rational first-integral field. -/
def quotientFirstIntegralAction (A : LieSubalgebra k (PolyDer k))
    (V : PolyDer k) (hnorm : NormalizedBy A V) :
    (A ⧸ tangentIdeal A V hnorm) →ₗ⁅k⁆
      Derivation k (firstIntegrals V) (firstIntegrals V) where
  toLinearMap := (tangentIdeal A V hnorm).toSubmodule.liftQ
    (firstIntegralRestriction A V hnorm).toLinearMap
    (tangentIdeal_le_restriction_kernel A V hnorm)
  map_lie' {x y} := by
    induction x using Submodule.Quotient.induction_on with
    | _ X =>
      induction y using Submodule.Quotient.induction_on with
      | _ Y =>
        change firstIntegralRestriction A V hnorm ⁅X,Y⁆ =
          ⁅firstIntegralRestriction A V hnorm X, firstIntegralRestriction A V hnorm Y⁆
        exact LieHom.map_lie (firstIntegralRestriction A V hnorm) X Y

@[simp] theorem quotientFirstIntegralAction_mk
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) (hnorm : NormalizedBy A V) (X : A) :
    quotientFirstIntegralAction A V hnorm (Submodule.Quotient.mk X) =
      firstIntegralRestriction A V hnorm X := rfl

theorem rationalExtension_apply_two (V : PolyDer k) (u : ParamField k) :
    rationalExtension V u =
      rationalCoefficients V 0 * parameterPartial k 0 u +
      rationalCoefficients V 1 * parameterPartial k 1 u := by
  simp only [rationalExtension, Fin.sum_univ_two, Derivation.add_apply,
    Derivation.smul_apply, smul_eq_mul]

/-- Two planar fields annihilating a rational function with a nonzero
partial derivative are parallel. Primitivity makes the multiplier polynomial.
The gradient hypothesis is explicit; no constants-field classification is used. -/
theorem tangent_of_annihilates_firstIntegral
    (V D : PolyDer k) (hV : PrimitiveField V) (u : ParamField k)
    (hu : u ∈ firstIntegrals V)
    (hgradient : ∃ i : Fin 2, parameterPartial k i u ≠ 0)
    (hD : rationalExtension D u = 0) : IsTangent V D := by
  change rationalExtension V u = 0 at hu
  rw [rationalExtension_apply_two] at hu hD
  have hdet : rationalCoefficients V 0 * rationalCoefficients D 1 -
      rationalCoefficients V 1 * rationalCoefficients D 0 = 0 := by
    obtain ⟨i,hi⟩ := hgradient
    fin_cases i
    · have he : parameterPartial k 0 u *
          (rationalCoefficients V 0 * rationalCoefficients D 1 -
           rationalCoefficients V 1 * rationalCoefficients D 0) = 0 := by
        linear_combination rationalCoefficients D 1 * hu - rationalCoefficients V 1 * hD
      exact (mul_eq_zero.mp he).resolve_left hi
    · have he : parameterPartial k 1 u *
          (rationalCoefficients V 0 * rationalCoefficients D 1 -
           rationalCoefficients V 1 * rationalCoefficients D 0) = 0 := by
        linear_combination rationalCoefficients V 0 * hD - rationalCoefficients D 0 * hu
      exact (mul_eq_zero.mp he).resolve_left hi
  apply hV.multiple_of_determinant_zero
  apply parameterEmbedding_injective k
  simpa only [polynomialDeterminant, map_sub, map_mul, map_zero, rationalCoefficients] using hdet

/-- Exactness of restriction when a first integral with nonzero gradient is
given. This does not assume a parametrization of the entire constants field. -/
theorem firstIntegralRestriction_eq_zero_iff_tangent
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) (hnorm : NormalizedBy A V)
    (hV : PrimitiveField V) (u : ParamField k) (hu : u ∈ firstIntegrals V)
    (hgradient : ∃ i : Fin 2, parameterPartial k i u ≠ 0) (X : A) :
    firstIntegralRestriction A V hnorm X = 0 ↔ IsTangent V (X : PolyDer k) := by
  constructor
  · intro hX
    apply tangent_of_annihilates_firstIntegral V X hV u hu hgradient
    have he := congrArg (fun D : Derivation k (firstIntegrals V) (firstIntegrals V) =>
      ((D ⟨u,hu⟩ : firstIntegrals V) : ParamField k)) hX
    change rationalExtension (X : PolyDer k) u = 0 at he
    exact he
  · exact firstIntegralRestriction_tangent_zero A V hnorm X

theorem firstIntegralRestriction_kernel_eq
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) (hnorm : NormalizedBy A V)
    (hV : PrimitiveField V) (u : ParamField k) (hu : u ∈ firstIntegrals V)
    (hgradient : ∃ i : Fin 2, parameterPartial k i u ≠ 0) :
    LinearMap.ker (firstIntegralRestriction A V hnorm).toLinearMap =
      (tangentIdeal A V hnorm).toSubmodule := by
  ext X
  exact firstIntegralRestriction_eq_zero_iff_tangent A V hnorm hV u hu hgradient X

/-- A genuine Lie embedding of the transverse quotient into derivations of
the first-integral field, under an explicit nonzero-gradient witness. -/
theorem quotientFirstIntegralAction_injective
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) (hnorm : NormalizedBy A V)
    (hV : PrimitiveField V) (u : ParamField k) (hu : u ∈ firstIntegrals V)
    (hgradient : ∃ i : Fin 2, parameterPartial k i u ≠ 0) :
    Function.Injective (quotientFirstIntegralAction A V hnorm) := by
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.ker_liftQ_eq_bot
  exact (firstIntegralRestriction_kernel_eq A V hnorm hV u hu hgradient).le

end
end Closure.Tangent
