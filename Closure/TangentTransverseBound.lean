module

public import Closure.TransverseCoefficient
public import Closure.DifferentialBaseFieldBound

@[expose] public section

/-!
# The general dimension bound for the transverse quotient

The finite-dimensional transverse quotient of a polynomial Lie algebra
normalizing a primitive planar direction has dimension at most three.
The proof uses determinant-ratio coefficients and the established formal
one-dimensional bound; it does not require a rational parametrization of
the entire first-integral field.
-/

namespace Closure.Tangent

noncomputable section

open Closure.Generic Closure.DifferentialTangent

variable {k : Type*} [Field k]

/-- The determinant-ratio image of the transverse quotient is closed under
the scalar bracket of the chosen nonzero transverse restriction. -/
theorem quotientTransverseCoefficient_range_bracketClosed
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V) (E : A)
    (hE : polynomialDeterminant V (E : PolyDer k) ≠ 0)
    (hD : firstIntegralRestriction A V hnorm E ≠ 0) :
    BracketClosed (firstIntegralRestriction A V hnorm E)
      (LinearMap.range (quotientTransverseCoefficient A V hnorm hV E hE)) := by
  rintro f ⟨q,rfl⟩ g ⟨r,rfl⟩
  obtain ⟨Y,rfl⟩ := quotientProjection_surjective (tangentIdeal A V hnorm) q
  obtain ⟨Z,rfl⟩ := quotientProjection_surjective (tangentIdeal A V hnorm) r
  refine ⟨quotientProjection (tangentIdeal A V hnorm) ⁅Y,Z⁆, ?_⟩
  exact transverseCoefficient_bracket A V hnorm E hE hD Y Z

variable [CharZero k]

/-- Every finite-dimensional transverse quotient has dimension at most
three. Finite-dimensionality is an explicit premise about the quotient,
not an assumption about the ambient polynomial Lie algebra. -/
theorem tangent_quotient_finrank_le_three
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V)
    [FiniteDimensional k (A ⧸ tangentIdeal A V hnorm)] :
    Module.finrank k (A ⧸ tangentIdeal A V hnorm) ≤ 3 := by
  by_cases hfield : firstIntegrals V = ⊥
  · exact (tangent_quotient_dimension_le_one_of_firstIntegrals_eq_bot
      A V hnorm hV hfield).2.trans (by norm_num)
  by_cases hpivot : ∃ E : A, polynomialDeterminant V (E : PolyDer k) ≠ 0
  · obtain ⟨E,hE⟩ := hpivot
    let F := quotientTransverseCoefficient A V hnorm hV E hE
    let W := LinearMap.range F
    let : FiniteDimensional k W := Module.Finite.range F
    have hD := firstIntegralRestriction_pivot_ne_zero A V hnorm hV hfield E hE
    have hW : BracketClosed (firstIntegralRestriction A V hnorm E) W :=
      quotientTransverseCoefficient_range_bracketClosed A V hnorm hV E hE hD
    have hbound := finrank_le_three_of_only_base_constants
      (firstIntegralRestriction A V hnorm E) W hW
      (firstIntegralRestriction_constants_eq_base A V hnorm E hE)
    have heq := (LinearEquiv.ofInjective F
      (quotientTransverseCoefficient_injective A V hnorm hV E hE)).finrank_eq
    exact heq.le.trans hbound
  · have hz (q : A ⧸ tangentIdeal A V hnorm) : q = 0 := by
      obtain ⟨Y,rfl⟩ := quotientProjection_surjective (tangentIdeal A V hnorm) q
      apply (quotientProjection_eq_zero (tangentIdeal A V hnorm) Y).mpr
      apply (tangent_iff_determinant_eq_zero hV).mpr
      by_contra hne
      exact hpivot ⟨Y,hne⟩
    let : Subsingleton (A ⧸ tangentIdeal A V hnorm) :=
      ⟨fun q r => (hz q).trans (hz r).symm⟩
    rw [Module.finrank_zero_of_subsingleton]
    norm_num

/-- The same bound applies in particular when the whole algebra is finite. -/
theorem finiteAlgebra_tangent_quotient_finrank_le_three
    (A : LieSubalgebra k (PolyDer k)) [FiniteDimensional k A]
    (V : PolyDer k) (hnorm : NormalizedBy A V) (hV : PrimitiveField V) :
    Module.finrank k (A ⧸ tangentIdeal A V hnorm) ≤ 3 :=
  tangent_quotient_finrank_le_three A V hnorm hV

end
end Closure.Tangent
