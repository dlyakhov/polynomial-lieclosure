module

public import Closure.DifferentialWronskian

@[expose] public section

/-!
# Polynomial Wronskians for tangent fields

All entries of the determinant are obtained by polynomial differentiation.
The determinant tests independence over the actual rational first-integral
field, without constructing a generator of that field.
-/

namespace Closure.Tangent

noncomputable section

open Closure.Generic Closure.Wronskian

section DifferentialField

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Scalar coefficients, viewed as tangent derivations over the constants. -/
def constantsTangentMultiplier (δ : Derivation k F F) :
    F →ₗ[constantsField δ] Derivation (constantsField δ) F F where
  toFun f := f • derivationOverConstants δ
  map_add' f g := add_smul f g _
  map_smul' a f := smul_assoc a f _

theorem derivationOverConstants_ne_zero {δ : Derivation k F F} (hδ : δ ≠ 0) :
    derivationOverConstants δ ≠ 0 := by
  intro h
  apply hδ
  apply Derivation.ext
  intro f
  exact congrArg (fun D : Derivation (constantsField δ) F F => D f) h

theorem constantsTangentMultiplier_injective {δ : Derivation k F F} (hδ : δ ≠ 0) :
    Function.Injective (constantsTangentMultiplier δ) :=
  smul_left_injective F (derivationOverConstants_ne_zero hδ)

theorem wronskian_ne_zero_iff_linearIndependent_tangent
    {δ : Derivation k F F} (hδ : δ ≠ 0) {n : ℕ} (f : Fin n → F) :
    wronskian δ f ≠ 0 ↔ LinearIndependent (constantsField δ)
      (fun j => f j • derivationOverConstants δ) := by
  rw [wronskian_ne_zero_iff_linearIndependent]
  exact ((constantsTangentMultiplier δ).linearIndependent_iff
    (LinearMap.ker_eq_bot.mpr (constantsTangentMultiplier_injective hδ))).symm

end DifferentialField

variable {k : Type*} [Field k]

def polynomialWronskianMatrix (V : PolyDer k) {n : ℕ} (f : Fin n → Poly k) :
    Matrix (Fin n) (Fin n) (Poly k) := fun i j => (V^[i.val]) (f j)

def polynomialWronskian (V : PolyDer k) {n : ℕ} (f : Fin n → Poly k) : Poly k :=
  (polynomialWronskianMatrix V f).det

theorem rationalExtension_iterate_embedding (V : PolyDer k) (m : ℕ) (f : Poly k) :
    ((rationalExtension V)^[m]) (parameterEmbedding k f) =
      parameterEmbedding k ((V^[m]) f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [Function.iterate_succ_apply', ih, rationalExtension_embedding]

/-- The polynomial determinant embeds as the differential-field Wronskian. -/
theorem polynomialWronskian_embedding (V : PolyDer k) {n : ℕ} (f : Fin n → Poly k) :
    parameterEmbedding k (polynomialWronskian V f) =
      wronskian (rationalExtension V) (fun j => parameterEmbedding k (f j)) := by
  unfold polynomialWronskian wronskian
  rw [AlgHom.map_det]
  congr 1
  funext i j
  exact (rationalExtension_iterate_embedding V i.val (f j)).symm

/-- A finite polynomial determinant exactly tests constants-field rank. -/
theorem polynomialWronskian_ne_zero_iff_linearIndependent
    (V : PolyDer k) {n : ℕ} (f : Fin n → Poly k) :
    polynomialWronskian V f ≠ 0 ↔ LinearIndependent (firstIntegrals V)
      (fun j => parameterEmbedding k (f j)) := by
  change polynomialWronskian V f ≠ 0 ↔
    LinearIndependent (constantsField (rationalExtension V))
      (fun j => parameterEmbedding k (f j))
  rw [← wronskian_ne_zero_iff_linearIndependent, ← polynomialWronskian_embedding]
  constructor
  · intro h hz
    apply h
    apply parameterEmbedding_injective k
    simpa only [map_zero] using hz
  · intro h hz
    apply h
    rw [hz, map_zero]

theorem polynomialWronskian_eq_zero_iff_not_linearIndependent
    (V : PolyDer k) {n : ℕ} (f : Fin n → Poly k) :
    polynomialWronskian V f = 0 ↔ ¬ LinearIndependent (firstIntegrals V)
      (fun j => parameterEmbedding k (f j)) := by
  simpa only [not_not] using
    not_congr (polynomialWronskian_ne_zero_iff_linearIndependent V f)

/-- For a nonzero direction, the same determinant tests independence of
the actual rational tangent derivations over their first-integral field. -/
theorem polynomialWronskian_ne_zero_iff_tangent_independent
    {V : PolyDer k} (hV : V ≠ 0) {n : ℕ} (f : Fin n → Poly k) :
    polynomialWronskian V f ≠ 0 ↔ LinearIndependent (firstIntegrals V)
      (fun j => parameterEmbedding k (f j) •
        derivationOverConstants (rationalExtension V)) := by
  rw [polynomialWronskian_ne_zero_iff_linearIndependent]
  exact ((constantsTangentMultiplier (rationalExtension V)).linearIndependent_iff
    (LinearMap.ker_eq_bot.mpr
      (constantsTangentMultiplier_injective (rationalExtension_ne_zero hV)))).symm

end
end Closure.Tangent
