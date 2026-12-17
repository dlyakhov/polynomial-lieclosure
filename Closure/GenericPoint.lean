module

public import Closure.GenericBaseChange
public import Closure.GenericParameters
public import Closure.GenericTranslation
public import Closure.GenericRegularPoint

@[expose] public section

/-!
# Taylor algebra at the actual generic point

The parameters are independent polynomial variables embedded in their
fraction field.  Scalar extension and translation preserve infinite
dimension, and rank two gives every constant direction in the zeroth piece.
-/

namespace Closure.Generic

noncomputable section

variable {k : Type*} [Field k]

theorem coeff_zero_pointShift {K : Type*} [Field K] (p : Fin 2 → K) (f : Poly K) :
    (pointShiftHom p f).coeff 0 = MvPolynomial.eval p f := by
  have he : (MvPolynomial.constantCoeff : Poly K →+* K).comp
      (pointShiftHom p).toRingHom = MvPolynomial.eval p := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      simp
  exact RingHom.congr_fun he f

theorem eval_genericPoint_map (f : Poly k) :
    MvPolynomial.eval (genericPoint k)
      (MvPolynomial.map (algebraMap k (ParamField k)) f) = parameterEmbedding k f := by
  rw [MvPolynomial.eval_map]
  have he : MvPolynomial.eval₂Hom (algebraMap k (ParamField k)) (genericPoint k) =
      (parameterEmbedding k).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [MvPolynomial.eval₂Hom_C]
      change algebraMap k (ParamField k) a =
        algebraMap (ParamRing k) (ParamField k) (algebraMap k (ParamRing k) a)
      exact IsScalarTower.algebraMap_apply k (ParamRing k) (ParamField k) a
    · intro i
      simp [genericPoint, parameterEmbedding]
  exact RingHom.congr_fun he f

theorem coeff_zero_shift_map (f : Poly k) :
    (pointShiftHom (genericPoint k) (MvPolynomial.map (algebraMap k (ParamField k)) f)).coeff 0 =
      parameterEmbedding k f := by
  rw [coeff_zero_pointShift, eval_genericPoint_map]

def genericLift (D : PolyDer k) : PolyDer (ParamField k) :=
  pointTranslate (genericPoint k) (changeCoefficients D)

@[simp] theorem genericLift_X (D : PolyDer k) (i : Fin 2) :
    genericLift D (MvPolynomial.X i) =
      pointShiftHom (genericPoint k)
        (MvPolynomial.map (algebraMap k (ParamField k)) (D (MvPolynomial.X i))) := by
  simp [genericLift]

theorem constantCoefficient_genericLift (D : PolyDer k) (i : Fin 2) :
    constantCoefficient (genericLift D) i = parameterEmbedding k (D (MvPolynomial.X i)) := by
  unfold constantCoefficient
  rw [genericLift_X, coeff_zero_shift_map]

def genericAlgebra (A : LieSubalgebra k (PolyDer k)) :
    LieSubalgebra (ParamField k) (PolyDer (ParamField k)) :=
  translatedAlgebra (genericPoint k) (baseAlgebra A)

theorem genericLift_mem (A : LieSubalgebra k (PolyDer k))
    {D : PolyDer k} (hD : D ∈ A) : genericLift D ∈ genericAlgebra A :=
  ⟨changeCoefficients D, changeCoefficients_mem_baseAlgebra A hD, rfl⟩

theorem genericAlgebra_not_finiteDimensional (A : LieSubalgebra k (PolyDer k))
    (hA : ¬ FiniteDimensional k A) : ¬ FiniteDimensional (ParamField k) (genericAlgebra A) := by
  intro h
  exact baseAlgebra_not_finiteDimensional A hA
    ((translatedAlgebra_finiteDimensional_iff (genericPoint k) (baseAlgebra A)).mp h)

def polynomialDeterminant (D E : PolyDer k) : Poly k :=
  D (MvPolynomial.X 0) * E (MvPolynomial.X 1) -
    D (MvPolynomial.X 1) * E (MvPolynomial.X 0)

theorem constantDeterminant_genericLift (D E : PolyDer k) :
    constantDeterminant (genericLift D) (genericLift E) =
      parameterEmbedding k (polynomialDeterminant D E) := by
  simp only [constantDeterminant, constantCoefficient_genericLift,
    polynomialDeterminant, map_sub, map_mul]

/-- Rank two becomes full rank at the generic point. -/
theorem genericAlgebra_constant_directions (A : LieSubalgebra k (PolyDer k))
    {D E : PolyDer k} (hD : D ∈ A) (hE : E ∈ A)
    (hdet : polynomialDeterminant D E ≠ 0) (c : Fin 2 → ParamField k) :
    constantField c ∈ jetPiece (genericAlgebra A) 0 := by
  apply constantField_mem_jetPiece_zero_of_det_ne_zero (genericAlgebra A)
    (genericLift_mem A hD) (genericLift_mem A hE)
  rw [constantDeterminant_genericLift]
  intro hz
  apply hdet
  apply parameterEmbedding_injective k
  simpa using hz

theorem genericAlgebra_partial_directions (A : LieSubalgebra k (PolyDer k))
    {D E : PolyDer k} (hD : D ∈ A) (hE : E ∈ A)
    (hdet : polynomialDeterminant D E ≠ 0) (i : Fin 2) :
    (MvPolynomial.pderiv i : PolyDer (ParamField k)) ∈ jetPiece (genericAlgebra A) 0 := by
  apply pderiv_mem_jetPiece_zero_of_det_ne_zero (genericAlgebra A)
    (genericLift_mem A hD) (genericLift_mem A hE)
  rw [constantDeterminant_genericLift]
  intro hz
  apply hdet
  apply parameterEmbedding_injective k
  simpa using hz

end
end Closure.Generic
