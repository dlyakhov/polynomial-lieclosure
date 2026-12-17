module

public import Closure.DifferentialTangentBound
public import Closure.TangentWronskian
public import Closure.TangentIdeal

@[expose] public section

/-!
# A polynomial Wronskian obstruction to finite-dimensional Lie closure

No normalization or primitivity of the nonzero direction V is assumed.
The coefficient subspace of A ∩ k[x,y]V is bracket closed and finite
dimensional whenever A is. Its differential-field Wronskian rank is at most
three, giving a concrete nonzero-polynomial certificate of infinite dimension.
-/

namespace Closure.Tangent

noncomputable section

open Closure.Generic Closure.Wronskian

variable {k : Type*} [Field k]

/-- Coefficients of polynomial tangent fields, mapped into the actual algebra. -/
def coefficientsIntoAlgebra (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) :
    tangentCoefficients A V →ₗ[k] A where
  toFun f := ⟨f.val • V, f.property⟩
  map_add' f g := by
    apply Subtype.ext
    exact add_smul f.val g.val V
  map_smul' c f := by
    apply Subtype.ext
    exact smul_assoc c f.val V

theorem coefficientsIntoAlgebra_injective (A : LieSubalgebra k (PolyDer k))
    {V : PolyDer k} (hV : V ≠ 0) :
    Function.Injective (coefficientsIntoAlgebra A V) := by
  intro f g hfg
  apply Subtype.ext
  apply polynomial_smul_injective hV
  exact congrArg (fun D : A => (D : PolyDer k)) hfg

theorem tangentCoefficients_finiteDimensional_of_finiteAlgebra
    (A : LieSubalgebra k (PolyDer k)) [FiniteDimensional k A]
    {V : PolyDer k} (hV : V ≠ 0) : FiniteDimensional k (tangentCoefficients A V) :=
  FiniteDimensional.of_injective (coefficientsIntoAlgebra A V)
    (coefficientsIntoAlgebra_injective A hV)

def tangentRationalCoefficients (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) :
    Submodule k (ParamField k) :=
  (tangentCoefficients A V).map (parameterEmbedding k).toLinearMap

theorem tangentRationalCoefficients_finiteDimensional
    (A : LieSubalgebra k (PolyDer k)) [FiniteDimensional k A]
    {V : PolyDer k} (hV : V ≠ 0) : FiniteDimensional k (tangentRationalCoefficients A V) := by
  let : FiniteDimensional k (tangentCoefficients A V) :=
    tangentCoefficients_finiteDimensional_of_finiteAlgebra A hV
  exact inferInstanceAs (FiniteDimensional k
    ((tangentCoefficients A V).map (parameterEmbedding k).toLinearMap))

theorem tangentRationalCoefficients_bracketClosed
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) :
    Closure.DifferentialTangent.BracketClosed (rationalExtension V)
      (tangentRationalCoefficients A V) := by
  rintro f ⟨p,hp,rfl⟩ g ⟨q,hq,rfl⟩
  refine ⟨p * V q - q * V p, tangentCoefficients_bracket A V hp hq, ?_⟩
  simp only [AlgHom.toLinearMap_apply, map_sub, map_mul, rationalExtension_embedding]

variable [CharZero k]

/-- The actual constants-field span of the tangent coefficients of a finite
polynomial Lie algebra has dimension at most three. -/
theorem tangent_constants_finrank_le_three
    (A : LieSubalgebra k (PolyDer k)) [FiniteDimensional k A]
    {V : PolyDer k} (hV : V ≠ 0) :
    Module.finrank (constantsField (rationalExtension V))
      (Closure.DifferentialTangent.constantsSpan (rationalExtension V)
        (tangentRationalCoefficients A V)) ≤ 3 := by
  let : FiniteDimensional k (tangentRationalCoefficients A V) :=
    tangentRationalCoefficients_finiteDimensional A hV
  exact Closure.DifferentialTangent.constantsSpan_finrank_le_three
    (rationalExtension V) (tangentRationalCoefficients A V)
    (tangentRationalCoefficients_bracketClosed A V)

/-- A finite-dimensional polynomial Lie algebra has no tangent family of
Wronskian rank greater than three. The fields need not be homogeneous. -/
theorem polynomialWronskian_size_le_three
    (A : LieSubalgebra k (PolyDer k)) [FiniteDimensional k A]
    {V : PolyDer k} (hV : V ≠ 0) {n : ℕ} (f : Fin n → Poly k)
    (hf : ∀ j, f j • V ∈ A) (hw : polynomialWronskian V f ≠ 0) : n ≤ 3 := by
  let : FiniteDimensional k (tangentRationalCoefficients A V) :=
    tangentRationalCoefficients_finiteDimensional A hV
  apply Closure.DifferentialTangent.constantsIndependent_card_le_three
    (rationalExtension V) (tangentRationalCoefficients A V)
    (tangentRationalCoefficients_bracketClosed A V)
    (fun j => parameterEmbedding k (f j))
  · intro j
    exact ⟨f j, hf j, rfl⟩
  · exact (polynomialWronskian_ne_zero_iff_linearIndependent V f).mp hw

/-- Four tangent fields with nonzero polynomial Wronskian certify infinite
dimension of the original polynomial Lie algebra. -/
theorem not_finiteDimensional_of_polynomialWronskian_four
    (A : LieSubalgebra k (PolyDer k)) {V : PolyDer k} (hV : V ≠ 0)
    (f : Fin 4 → Poly k) (hf : ∀ j, f j • V ∈ A)
    (hw : polynomialWronskian V f ≠ 0) : ¬ FiniteDimensional k A := by
  intro hfin
  let := hfin
  have h := polynomialWronskian_size_le_three A hV f hf hw
  omega

/-- The same obstruction directly for the Lie closure of the supplied inputs. -/
theorem generated_not_finiteDimensional_of_polynomialWronskian_four
    (S : Set (PolyDer k)) {V : PolyDer k} (hV : V ≠ 0)
    (f : Fin 4 → Poly k)
    (hf : ∀ j, f j • V ∈ LieSubalgebra.lieSpan k (PolyDer k) S)
    (hw : polynomialWronskian V f ≠ 0) :
    ¬ FiniteDimensional k (LieSubalgebra.lieSpan k (PolyDer k) S) :=
  not_finiteDimensional_of_polynomialWronskian_four _ hV f hf hw

end
end Closure.Tangent
