module

public import Closure.GenericSpecializationComplex
public import Closure.GenericPrimitiveNormalization
public import Closure.GenericDirectionUniqueness

@[expose] public section

/-!
# The generic rational-direction alternative

The branch predicates retain the abelian/nonabelian conditions. Thus the
exclusivity assertion concerns precisely the two cases in the theorem,
without incorrectly asserting that local witnesses and invariant directions
could never coexist.
-/

namespace Closure.Generic

noncomputable section

open MvPolynomial

variable {k : Type*} [Field k]

/-- The polynomial form of the conclusion in the abelian generic branch. -/
def GenericPolynomialDirection (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) : Prop :=
  V ≠ 0 ∧ PrimitiveField V ∧
    (∀ d : ℕ, 2 ≤ d → ∀ H ∈ jetPiece (genericAlgebra A) d,
      ∃ q : Poly (ParamField k), ∀ i : Fin 2,
        H (X i) = q * C (rationalCoefficients V i)) ∧
    ∀ D ∈ A, ∃ a : Poly k, ⁅D,V⁆ = a • V

def AbelianGenericBranch (A : LieSubalgebra k (PolyDer k)) : Prop :=
  HigherAbelian (genericAlgebra A) ∧ ∃ V : PolyDer k, GenericPolynomialDirection A V

/-- A nonempty principal open set of ordinary points has both a nonabelian
higher graded algebra and an actual local witness in the original algebra. -/
def NonabelianGenericBranch (A : LieSubalgebra ℂ (PolyDer ℂ)) : Prop :=
  ¬ HigherAbelian (genericAlgebra A) ∧
    ∃ f : Poly ℂ, f ≠ 0 ∧
      (∃ p : Fin 2 → ℂ, MvPolynomial.eval p f ≠ 0) ∧
      ∀ p : Fin 2 → ℂ, MvPolynomial.eval p f ≠ 0 →
        NoncommutingHighJetsAt A p ∧
          ∃ D ∈ A, ∃ E ∈ A, Closure.Plane.LocalWitness p D E

/-- The abelian branch, including a primitive representative and polynomial
normalizer coefficients, is valid over the original characteristic-zero field. -/
theorem abelianGenericBranch_of_higherAbelian [CharZero k]
    (A : LieSubalgebra k (PolyDer k)) (hA : ¬ FiniteDimensional k A)
    {D E : PolyDer k} (hDA : D ∈ A) (hEA : E ∈ A)
    (hdet : polynomialDeterminant D E ≠ 0)
    (habelian : HigherAbelian (genericAlgebra A)) : AbelianGenericBranch A := by
  exact ⟨habelian, abelian_generic_polynomial_direction A hA hDA hEA hdet habelian⟩

theorem nonabelianGenericBranch_of_not_higherAbelian
    (A : LieSubalgebra ℂ (PolyDer ℂ)) (hA : ¬ FiniteDimensional ℂ A)
    (hna : ¬ HigherAbelian (genericAlgebra A)) : NonabelianGenericBranch A := by
  obtain ⟨f, hf, hs⟩ := nonabelian_generic_specializes A hna
  refine ⟨hna, f, hf, nonzero_polynomial_has_point hf, ?_⟩
  intro p hp
  exact ⟨hs p hp, local_witness_of_noncommuting_high_jets A hA p (hs p hp)⟩

/-- The two tagged branches are mutually exclusive. -/
theorem generic_branches_disjoint (A : LieSubalgebra ℂ (PolyDer ℂ)) :
    ¬ (NonabelianGenericBranch A ∧ AbelianGenericBranch A) := by
  rintro ⟨hna, ha⟩
  exact hna.1 ha.1

/-- The generic rational-direction theorem for infinite-dimensional rank-two
complex polynomial Lie algebras. Rank two is given by two actual elements
with nonzero polynomial determinant. -/
theorem generic_rational_direction
    (A : LieSubalgebra ℂ (PolyDer ℂ)) (hA : ¬ FiniteDimensional ℂ A)
    {D E : PolyDer ℂ} (hDA : D ∈ A) (hEA : E ∈ A)
    (hdet : polynomialDeterminant D E ≠ 0) :
    (NonabelianGenericBranch A ∨ AbelianGenericBranch A) ∧
      ¬ (NonabelianGenericBranch A ∧ AbelianGenericBranch A) := by
  classical
  refine ⟨?_, generic_branches_disjoint A⟩
  by_cases ha : HigherAbelian (genericAlgebra A)
  · exact Or.inr (abelianGenericBranch_of_higherAbelian A hA hDA hEA hdet ha)
  · exact Or.inl (nonabelianGenericBranch_of_not_higherAbelian A hA ha)

end
end Closure.Generic
