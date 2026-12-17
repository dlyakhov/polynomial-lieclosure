module

public import Closure.GenericParameters
public import Closure.GenericBaseChange
public import Closure.GenericMovingJet
public import Closure.GenericTranslation

@[expose] public section

/-!
# Parameter differentiation preserves scalar-extended polynomial algebras
-/

namespace Closure.Generic

noncomputable section

open MvPolynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem coeffDeriv_map_constants (δ : Derivation k K K) (f : Poly k) :
    coeffDeriv δ (MvPolynomial.map (algebraMap k K) f) = 0 := by
  apply MvPolynomial.ext
  intro m
  simp [MvPolynomial.coeff_map]

theorem parameterDeriv_changeCoefficients (δ : Derivation k K K) (D : PolyDer k) :
    parameterDeriv δ (changeCoefficients (K := K) D) = 0 := by
  apply MvPolynomial.derivation_ext
  intro i
  simp [coeffDeriv_map_constants]

theorem parameterDeriv_add (δ : Derivation k K K) (D E : PolyDer K) :
    parameterDeriv δ (D+E) = parameterDeriv δ D + parameterDeriv δ E := by
  apply MvPolynomial.derivation_ext
  intro i
  simp

theorem parameterDeriv_smul (δ : Derivation k K K) (a : K) (D : PolyDer K) :
    parameterDeriv δ (a • D) = a • parameterDeriv δ D + δ a • D := by
  apply MvPolynomial.derivation_ext
  intro i
  simp only [parameterDeriv_X, Derivation.smul_apply, Derivation.add_apply,
    ← MvPolynomial.C_mul', coeffDeriv_mul, coeffDeriv_C]
  ring

theorem parameterDeriv_mem_baseAlgebra (A : LieSubalgebra k (PolyDer k))
    (δ : Derivation k K K) {Y : PolyDer K} (hY : Y ∈ baseAlgebra (K := K) A) :
    parameterDeriv δ Y ∈ baseAlgebra (K := K) A := by
  change Y ∈ Submodule.span K (changeCoefficients (K := K) '' (A : Set (PolyDer k))) at hY
  induction hY using Submodule.span_induction with
  | mem Y hY =>
      obtain ⟨D, hD, rfl⟩ := hY
      rw [parameterDeriv_changeCoefficients]
      exact (baseAlgebra A).zero_mem
  | zero =>
      have hz : parameterDeriv δ (0 : PolyDer K) = 0 := by
        apply MvPolynomial.derivation_ext
        intro i
        simp
      rw [hz]
      exact (baseAlgebra A).zero_mem
  | add X Y hX hY ihX ihY =>
      rw [parameterDeriv_add]
      exact (baseAlgebra A).add_mem ihX ihY
  | smul a Y hY ihY =>
      rw [parameterDeriv_smul]
      exact (baseAlgebra A).add_mem ((baseAlgebra A).smul_mem a ihY)
        ((baseAlgebra A).smul_mem (δ a) hY)

theorem shiftField_eq_pointTranslate (c : Fin 2 → K) (Y : PolyDer K) :
    shiftField c Y = pointTranslate c Y := by
  apply MvPolynomial.derivation_ext
  intro i
  rw [shiftField_X, pointTranslate_X]
  rfl

theorem parameterConnection_mem_baseAlgebra (A : LieSubalgebra k (PolyDer k))
    (δ : Fin 2 → Derivation k K K) (b : Fin 2 → K)
    {U Y : PolyDer K} (hU : U ∈ baseAlgebra (K := K) A)
    (hY : Y ∈ baseAlgebra (K := K) A) :
    parameterConnection δ b U Y ∈ baseAlgebra (K := K) A := by
  apply (baseAlgebra A).add_mem ((baseAlgebra A).lie_mem hU hY)
  apply Submodule.sum_mem
  intro i hi
  exact (baseAlgebra A).smul_mem (b i) (parameterDeriv_mem_baseAlgebra A (δ i) hY)

theorem movingJet_mem_translatedBaseAlgebra (A : LieSubalgebra k (PolyDer k))
    (δ : Fin 2 → Derivation k K K) (c : Fin 2 → K)
    (hc : ∀ i j, δ i (c j) = if j = i then 1 else 0)
    {D : PolyDer k} (hD : D ∈ A) {Y : PolyDer K}
    (hY : Y ∈ translatedAlgebra c (baseAlgebra (K := K) A)) :
    movingJet δ (pointTranslate c (changeCoefficients D)) Y ∈
      translatedAlgebra c (baseAlgebra (K := K) A) := by
  obtain ⟨Z, hZ, hZY⟩ := hY
  change pointTranslate c Z = Y at hZY
  let U : PolyDer K := changeCoefficients D
  let b : Fin 2 → K := fun i => (paramShift c (U (X i))).coeff 0
  have hconn : parameterConnection δ b U Z ∈ baseAlgebra (K := K) A :=
    parameterConnection_mem_baseAlgebra A δ b
    (changeCoefficients_mem_baseAlgebra A hD) hZ
  have ht : pointTranslate c (parameterConnection δ b U Z) ∈
      translatedAlgebra c (baseAlgebra (K := K) A) :=
    ⟨parameterConnection δ b U Z, hconn, rfl⟩
  rw [← shiftField_eq_pointTranslate, shift_parameterConnection δ c hc] at ht
  simpa only [shiftField_eq_pointTranslate, hZY] using ht

theorem compatibleFirstJet_translatedBase (δ : Fin 2 → Derivation k K K)
    (c : Fin 2 → K) (hc : ∀ i j, δ i (c j) = if j = i then 1 else 0)
    (D : PolyDer k) : CompatibleFirstJet δ (pointTranslate c (changeCoefficients D)) := by
  rw [← shiftField_eq_pointTranslate]
  apply compatibleFirstJet_shift δ c hc
  intro i j
  rw [changeCoefficients_X]
  exact coeffDeriv_map_constants (δ i) _

end
end Closure.Generic
