module

public import Closure.RationalCommonConstants
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.FieldTheory.IntermediateField.Basic

@[expose] public section

/-!
# Algebraic constants in the rational function field

In characteristic zero every derivation annihilates elements algebraic over
its ground field. Applied to the two rational partial derivatives, this shows
that the ground field is relatively algebraically closed in k(x,y).
-/

namespace Closure.Generic

noncomputable section

open Polynomial

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [CharZero k]

theorem derivation_eq_zero_of_isAlgebraic (D : Derivation k F F) (u : F)
    (hu : IsAlgebraic k u) : D u = 0 := by
  have hsep : (minpoly k u).Separable := (minpoly.irreducible hu.isIntegral).separable
  have hne := hsep.aeval_derivative_ne_zero (minpoly.aeval k u)
  have hd := congrArg D (minpoly.aeval k u)
  rw [D.map_aeval, map_zero, smul_eq_mul] at hd
  exact (mul_eq_zero.mp hd).resolve_left hne

theorem rational_eq_algebraMap_of_isAlgebraic (u : ParamField k)
    (hu : IsAlgebraic k u) : ∃ c : k, algebraMap k (ParamField k) c = u := by
  apply (rational_common_constants_iff u).mp
  intro i
  exact derivation_eq_zero_of_isAlgebraic (parameterPartial k i) u hu

theorem rational_isAlgebraic_iff (u : ParamField k) :
    IsAlgebraic k u ↔ ∃ c : k, algebraMap k (ParamField k) c = u := by
  constructor
  · exact rational_eq_algebraMap_of_isAlgebraic u
  · rintro ⟨c,rfl⟩
    exact (isIntegral_algebraMap : IsIntegral k (algebraMap k (ParamField k) c)).isAlgebraic

/-- The same relative algebraic closedness holds in every intermediate field. -/
theorem intermediate_rational_eq_algebraMap_of_isAlgebraic
    (E : IntermediateField k (ParamField k)) (u : E) (hu : IsAlgebraic k u) :
    ∃ c : k, algebraMap k E c = u := by
  have hF : IsAlgebraic k (u : ParamField k) := hu.algHom E.val
  obtain ⟨c,hc⟩ := rational_eq_algebraMap_of_isAlgebraic (u : ParamField k) hF
  refine ⟨c, ?_⟩
  apply Subtype.ext
  exact hc

end
end Closure.Generic
