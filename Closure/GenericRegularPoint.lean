module

public import Closure.GenericTaylor

@[expose] public section

/-!
# The zeroth Taylor piece at a regular point

Two independent constant coefficient vectors span all constant directions.
The proof uses the explicit inverse of their two-by-two coefficient matrix.
-/

namespace Closure.Generic

noncomputable section

variable {K : Type*} [Field K]

def constantField (c : Fin 2 → K) : PolyDer K :=
  MvPolynomial.mkDerivation K (fun i => MvPolynomial.C (c i))

@[simp] theorem constantField_X (c : Fin 2 → K) (i : Fin 2) :
    constantField c (MvPolynomial.X i) = MvPolynomial.C (c i) := by
  simp [constantField]

def constantCoefficient (D : PolyDer K) (i : Fin 2) : K :=
  (D (MvPolynomial.X i)).coeff 0

theorem component_zero_X (D : PolyDer K) (i : Fin 2) :
    component 0 D (MvPolynomial.X i) = MvPolynomial.C (constantCoefficient D i) := by
  rw [component_X, MvPolynomial.homogeneousComponent_zero]
  rfl

theorem component_zero_eq_constantField (D : PolyDer K) :
    component 0 D = constantField (constantCoefficient D) := by
  apply MvPolynomial.derivation_ext
  intro i
  rw [component_zero_X, constantField_X]

def constantDeterminant (D E : PolyDer K) : K :=
  constantCoefficient D 0 * constantCoefficient E 1 -
    constantCoefficient D 1 * constantCoefficient E 0

theorem component_mem_jetPiece_zero (A : LieSubalgebra K (PolyDer K))
    {D : PolyDer K} (hD : D ∈ A) : component 0 D ∈ jetPiece A 0 := by
  apply (mem_jetPiece A 0 _).mpr
  exact ⟨D, hD, by intro n hn; omega, rfl⟩

theorem constantField_mem_jetPiece_zero_of_det_ne_zero
    (A : LieSubalgebra K (PolyDer K)) {D E : PolyDer K}
    (hD : D ∈ A) (hE : E ∈ A) (hdet : constantDeterminant D E ≠ 0)
    (c : Fin 2 → K) : constantField c ∈ jetPiece A 0 := by
  let α := (c 0 * constantCoefficient E 1 - c 1 * constantCoefficient E 0) /
    constantDeterminant D E
  let β := (constantCoefficient D 0 * c 1 - constantCoefficient D 1 * c 0) /
    constantDeterminant D E
  have heq : constantField c = α • component 0 D + β • component 0 E := by
    apply MvPolynomial.derivation_ext
    intro i
    simp only [constantField_X, Derivation.add_apply, Derivation.smul_apply,
      component_zero_X, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [← map_mul, ← map_mul, ← map_add]
    congr 1
    dsimp [α, β, constantDeterminant]
    dsimp [constantDeterminant] at hdet
    fin_cases i
    · change c 0 =
        (c 0 * constantCoefficient E 1 - c 1 * constantCoefficient E 0) /
          (constantCoefficient D 0 * constantCoefficient E 1 - constantCoefficient D 1 * constantCoefficient E 0) * constantCoefficient D 0 +
        (constantCoefficient D 0 * c 1 - constantCoefficient D 1 * c 0) /
          (constantCoefficient D 0 * constantCoefficient E 1 - constantCoefficient D 1 * constantCoefficient E 0) * constantCoefficient E 0
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      apply (eq_div_iff hdet).mpr
      ring
    · change c 1 =
        (c 0 * constantCoefficient E 1 - c 1 * constantCoefficient E 0) /
          (constantCoefficient D 0 * constantCoefficient E 1 - constantCoefficient D 1 * constantCoefficient E 0) * constantCoefficient D 1 +
        (constantCoefficient D 0 * c 1 - constantCoefficient D 1 * c 0) /
          (constantCoefficient D 0 * constantCoefficient E 1 - constantCoefficient D 1 * constantCoefficient E 0) * constantCoefficient E 1
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      apply (eq_div_iff hdet).mpr
      ring
  rw [heq]
  exact (jetPiece A 0).add_mem
    ((jetPiece A 0).smul_mem α (component_mem_jetPiece_zero A hD))
    ((jetPiece A 0).smul_mem β (component_mem_jetPiece_zero A hE))

theorem pderiv_mem_jetPiece_zero_of_det_ne_zero
    (A : LieSubalgebra K (PolyDer K)) {D E : PolyDer K}
    (hD : D ∈ A) (hE : E ∈ A) (hdet : constantDeterminant D E ≠ 0)
    (i : Fin 2) : (MvPolynomial.pderiv i : PolyDer K) ∈ jetPiece A 0 := by
  have he : constantField (Pi.single i 1) = (MvPolynomial.pderiv i : PolyDer K) := by
    apply MvPolynomial.derivation_ext
    intro j
    by_cases h : j=i
    · subst j; simp
    · simp [h]
  rw [← he]
  exact constantField_mem_jetPiece_zero_of_det_ne_zero A hD hE hdet _

end
end Closure.Generic
