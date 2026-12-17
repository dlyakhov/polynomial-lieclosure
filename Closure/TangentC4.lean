module

public import Closure.TangentTransverseBound

@[expose] public section

/-!
# The transverse certificate C4

Four independent classes modulo a normalized primitive polynomial direction
force the transverse quotient, and hence the whole algebra, to be infinite
dimensional. The independence test is ordinary polynomial determinant
independence over the ground field.
-/

namespace Closure.Tangent

noncomputable section

open Closure.Generic

variable {k : Type*} [Field k] [CharZero k]

/-- Four independent transverse classes imply an infinite-dimensional quotient. -/
theorem tangent_quotient_not_finiteDimensional_of_four_classes
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V) (Q : Fin 4 → A)
    (hlin : LinearIndependent k
      (fun j => quotientProjection (tangentIdeal A V hnorm) (Q j))) :
    ¬ FiniteDimensional k (A ⧸ tangentIdeal A V hnorm) := by
  intro hfin
  let := hfin
  have hlower : 4 ≤ Module.finrank k (A ⧸ tangentIdeal A V hnorm) := by
    simpa using hlin.fintype_card_le_finrank
  have hupper := tangent_quotient_finrank_le_three A V hnorm hV
  omega

/-- The full C4 certificate with independence of the actual quotient classes. -/
theorem not_finiteDimensional_of_four_transverse_classes
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V) (Q : Fin 4 → A)
    (hlin : LinearIndependent k
      (fun j => quotientProjection (tangentIdeal A V hnorm) (Q j))) :
    ¬ FiniteDimensional k A := by
  intro hfin
  let := hfin
  exact tangent_quotient_not_finiteDimensional_of_four_classes
    A V hnorm hV Q hlin inferInstance

/-- C4 in polynomial coordinates: four determinant polynomials are independent. -/
theorem not_finiteDimensional_of_four_transverse_determinants
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V) (Q : Fin 4 → A)
    (hlin : LinearIndependent k (fun j => polynomialDeterminant V (Q j : PolyDer k))) :
    ¬ FiniteDimensional k A :=
  not_finiteDimensional_of_four_transverse_classes A V hnorm hV Q
    ((quotient_independent_iff_determinants A V hnorm hV Q).mpr hlin)

/-- C4 for a generated polynomial algebra. Normalization is checked only
on the supplied input generators. -/
theorem generated_not_finiteDimensional_of_C4
    (S : Set (PolyDer k)) (V : PolyDer k) (hV : PrimitiveField V)
    (hnorm : ∀ X ∈ S, Normalizes X V)
    (Q : Fin 4 → PolyDer k)
    (hQ : ∀ j, Q j ∈ LieSubalgebra.lieSpan k (PolyDer k) S)
    (hlin : LinearIndependent k (fun j => polynomialDeterminant V (Q j))) :
    ¬ FiniteDimensional k (LieSubalgebra.lieSpan k (PolyDer k) S) := by
  let A := LieSubalgebra.lieSpan k (PolyDer k) S
  let lifts : Fin 4 → A := fun j => ⟨Q j,hQ j⟩
  exact not_finiteDimensional_of_four_transverse_determinants A V
    (generated_normalizes V S hnorm) hV lifts hlin

/-- Every normalization condition in C4 can itself be expressed as a zero
polynomial determinant, using the proved primitive-direction equivalence. -/
theorem generated_not_finiteDimensional_of_C4_determinant_tests
    (S : Set (PolyDer k)) (V : PolyDer k) (hV : PrimitiveField V)
    (hnorm : ∀ X ∈ S, polynomialDeterminant V ⁅X,V⁆ = 0)
    (Q : Fin 4 → PolyDer k)
    (hQ : ∀ j, Q j ∈ LieSubalgebra.lieSpan k (PolyDer k) S)
    (hlin : LinearIndependent k (fun j => polynomialDeterminant V (Q j))) :
    ¬ FiniteDimensional k (LieSubalgebra.lieSpan k (PolyDer k) S) :=
  generated_not_finiteDimensional_of_C4 S V hV
    (fun X hX => (tangent_iff_determinant_eq_zero hV).mpr (hnorm X hX)) Q hQ hlin

end
end Closure.Tangent
