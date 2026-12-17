module

public import Closure.GenericPoint
public import Closure.GenericAbelian
public import Closure.GenericParameterAction

@[expose] public section

/-!
# The invariant rational direction in the abelian generic branch

The parameter field, Taylor algebra, coefficient derivations and moving
connection are all concrete constructions.  Normalization is concluded for
every member of the original polynomial Lie algebra.
-/

namespace Closure.Generic

noncomputable section

open MvPolynomial

variable {k : Type*} [Field k]

def rationalCoefficients (D : PolyDer k) : Fin 2 → ParamField k :=
  fun i => parameterEmbedding k (D (X i))

/-- Bracket of rational coefficient vectors with respect to the independent
coordinates; the derivatives were constructed by localization. -/
def rationalBracket (U T : Fin 2 → ParamField k) : Fin 2 → ParamField k :=
  coefficientBracket (parameterPartial k) U T

def NormalizesDirection (D : PolyDer k) (T : Fin 2 → ParamField k) : Prop :=
  ∃ a : ParamField k, rationalBracket (rationalCoefficients D) T = a • T

theorem proportional_of_determinant_zero {K : Type*} [Field K]
    (T V : Fin 2 → K) (hT : T ≠ 0)
    (hdet : T 0 * V 1 - T 1 * V 0 = 0) : ∃ a : K, V = a • T := by
  by_cases h0 : T 0 = 0
  · have h1 : T 1 ≠ 0 := by
      intro hz
      apply hT
      funext i
      fin_cases i <;> simp [h0, hz]
    have hv0 : V 0 = 0 := by
      have he : T 1 = 0 ∨ V 0 = 0 := by simpa [h0] using hdet
      exact he.resolve_left h1
    refine ⟨V 1 / T 1, ?_⟩
    funext i
    fin_cases i
    · simp [h0, hv0]
    · simp [div_mul_cancel₀ _ h1]
  · refine ⟨V 0 / T 0, ?_⟩
    funext i
    fin_cases i
    · simp [div_mul_cancel₀ _ h0]
    · change V 1 = V 0 / T 0 * T 1
      field_simp
      linear_combination hdet

theorem generic_direction_normalized (A : LieSubalgebra k (PolyDer k))
    (hA : ¬ FiniteDimensional k A) (T : Fin 2 → ParamField k) (hT : T ≠ 0)
    (hdir : ∀ d : ℕ, 2 ≤ d → ∀ H ∈ jetPiece (genericAlgebra A) d,
      ∃ q : Poly (ParamField k), ∀ i : Fin 2, H (X i) = q * C (T i)) :
    ∀ D ∈ A, NormalizesDirection D T := by
  intro D hDA
  have hgeneric := genericAlgebra_not_finiteDimensional A hA
  obtain ⟨d, hd, H, hH, hH0⟩ :=
    exists_high_jetPiece_of_not_finiteDimensional (genericAlgebra A) hgeneric 1
  obtain ⟨Y, hYA, hY, hYH⟩ := (mem_jetPiece (genericAlgebra A) d H).mp hH
  have hY0 : component d Y ≠ 0 := by rwa [hYH]
  have hU : CompatibleFirstJet (parameterPartial k) (genericLift D) :=
    compatibleFirstJet_translatedBase (parameterPartial k) (genericPoint k)
      (parameterPartial_genericPoint k) D
  have hmove : movingJet (parameterPartial k) (genericLift D) Y ∈ genericAlgebra A :=
    movingJet_mem_translatedBaseAlgebra A (parameterPartial k) (genericPoint k)
      (parameterPartial_genericPoint k) hDA hYA
  have hdet := movingJet_normalizes_of_common_direction (parameterPartial k)
    (genericAlgebra A) T hdir (genericLift D) Y (by omega) hU hYA hY hY0 hmove
  have hcoeff : (fun i => ((genericLift D) (X i)).coeff 0) = rationalCoefficients D := by
    funext i
    exact constantCoefficient_genericLift D i
  rw [hcoeff] at hdet
  exact proportional_of_determinant_zero T _ hT hdet

/-- Full abelian generic branch: a rational direction over the original
coefficient field, shared by all higher Taylor pieces and normalized by A. -/
theorem abelian_generic_rational_direction [CharZero k] (A : LieSubalgebra k (PolyDer k))
    (hA : ¬ FiniteDimensional k A) {D E : PolyDer k}
    (hDA : D ∈ A) (hEA : E ∈ A) (hdet : polynomialDeterminant D E ≠ 0)
    (habelian : HigherAbelian (genericAlgebra A)) :
    ∃ T : Fin 2 → ParamField k, T ≠ 0 ∧
      (∀ d : ℕ, 2 ≤ d → ∀ H ∈ jetPiece (genericAlgebra A) d,
        ∃ q : Poly (ParamField k), ∀ i : Fin 2, H (X i) = q * C (T i)) ∧
      ∀ X ∈ A, NormalizesDirection X T := by
  obtain ⟨T, hT, hdir⟩ := abelian_high_jet_constant_direction (genericAlgebra A)
    (genericAlgebra_not_finiteDimensional A hA)
    (genericAlgebra_partial_directions A hDA hEA hdet) habelian
  exact ⟨T, hT, hdir, generic_direction_normalized A hA T hT hdir⟩

end
end Closure.Generic
