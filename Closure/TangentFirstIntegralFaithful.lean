module

public import Closure.TangentFirstIntegralQuotient
public import Closure.RationalCommonConstants

@[expose] public section

/-!
# Faithful action on a nonconstant rational first-integral field

In characteristic zero, a nonconstant rational first integral automatically
has a nonzero partial derivative. Thus the exact restriction kernel and the
faithfulness of the transverse quotient need no separate gradient hypothesis.
Primitivity of the polynomial direction is retained: it identifies rational
parallelism with a polynomial multiple of that direction.

These statements give a Lie algebra embedding. They do not impose any
finite-dimensionality or dimension bound on its image.
-/

namespace Closure.Tangent

noncomputable section

open Closure.Generic

variable {k : Type*} [Field k]

/-- A nontrivial first-integral intermediate field contains a function outside k. -/
theorem firstIntegrals_ne_bot_iff_exists_nonconstant (V : PolyDer k) :
    firstIntegrals V ≠ ⊥ ↔
      ∃ u : ParamField k, u ∈ firstIntegrals V ∧
        ¬ ∃ c : k, algebraMap k (ParamField k) c = u := by
  constructor
  · intro h
    by_contra hn
    apply h
    apply le_antisymm ?_ bot_le
    intro u hu
    by_contra hc
    exact hn ⟨u, hu, hc⟩
  · rintro ⟨u, hu, hc⟩ heq
    rw [heq] at hu
    exact hc hu

variable [CharZero k]

/-- Two polynomial fields annihilating a nonconstant rational first integral
are tangent; the primitive hypothesis makes the multiplier polynomial. -/
theorem tangent_of_annihilates_nonconstant_firstIntegral
    (V D : PolyDer k) (hV : PrimitiveField V) (u : ParamField k)
    (hu : u ∈ firstIntegrals V)
    (hconst : ¬ ∃ c : k, algebraMap k (ParamField k) c = u)
    (hD : rationalExtension D u = 0) : IsTangent V D :=
  tangent_of_annihilates_firstIntegral V D hV u hu
    (exists_parameterPartial_ne_zero_of_not_constant u hconst) hD

theorem firstIntegralRestriction_eq_zero_iff_tangent_of_nonconstant
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) (hnorm : NormalizedBy A V)
    (hV : PrimitiveField V) (u : ParamField k) (hu : u ∈ firstIntegrals V)
    (hconst : ¬ ∃ c : k, algebraMap k (ParamField k) c = u) (X : A) :
    firstIntegralRestriction A V hnorm X = 0 ↔ IsTangent V (X : PolyDer k) :=
  firstIntegralRestriction_eq_zero_iff_tangent A V hnorm hV u hu
    (exists_parameterPartial_ne_zero_of_not_constant u hconst) X

/-- Exact restriction kernel, assuming only a nonconstant first integral. -/
theorem firstIntegralRestriction_kernel_eq_of_nonconstant
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) (hnorm : NormalizedBy A V)
    (hV : PrimitiveField V) (u : ParamField k) (hu : u ∈ firstIntegrals V)
    (hconst : ¬ ∃ c : k, algebraMap k (ParamField k) c = u) :
    LinearMap.ker (firstIntegralRestriction A V hnorm).toLinearMap =
      (tangentIdeal A V hnorm).toSubmodule :=
  firstIntegralRestriction_kernel_eq A V hnorm hV u hu
    (exists_parameterPartial_ne_zero_of_not_constant u hconst)

/-- Faithfulness of the transverse quotient without a separate gradient witness. -/
theorem quotientFirstIntegralAction_injective_of_nonconstant
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) (hnorm : NormalizedBy A V)
    (hV : PrimitiveField V) (u : ParamField k) (hu : u ∈ firstIntegrals V)
    (hconst : ¬ ∃ c : k, algebraMap k (ParamField k) c = u) :
    Function.Injective (quotientFirstIntegralAction A V hnorm) :=
  quotientFirstIntegralAction_injective A V hnorm hV u hu
    (exists_parameterPartial_ne_zero_of_not_constant u hconst)

/-- Field-level formulation of the exact kernel, without choosing an integral in the statement. -/
theorem firstIntegralRestriction_kernel_eq_of_firstIntegrals_ne_bot
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) (hnorm : NormalizedBy A V)
    (hV : PrimitiveField V) (hfield : firstIntegrals V ≠ ⊥) :
    LinearMap.ker (firstIntegralRestriction A V hnorm).toLinearMap =
      (tangentIdeal A V hnorm).toSubmodule := by
  obtain ⟨u, hu, hconst⟩ :=
    (firstIntegrals_ne_bot_iff_exists_nonconstant V).mp hfield
  exact firstIntegralRestriction_kernel_eq_of_nonconstant A V hnorm hV u hu hconst

/-- The quotient A/I embeds as a Lie algebra into derivations of its nonconstant
rational first-integral field. No dimension bound is asserted here. -/
theorem quotientFirstIntegralAction_injective_of_firstIntegrals_ne_bot
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) (hnorm : NormalizedBy A V)
    (hV : PrimitiveField V) (hfield : firstIntegrals V ≠ ⊥) :
    Function.Injective (quotientFirstIntegralAction A V hnorm) := by
  obtain ⟨u, hu, hconst⟩ :=
    (firstIntegrals_ne_bot_iff_exists_nonconstant V).mp hfield
  exact quotientFirstIntegralAction_injective_of_nonconstant A V hnorm hV u hu hconst

end
end Closure.Tangent
