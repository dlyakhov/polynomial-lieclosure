module

public import Closure.RankTwoStructure
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

/-!
# Semilinear normalizers of a two-dimensional affine Lie algebra

A normalizer acts on a Lie algebra over its constants field semilinearly:
the induced derivation of that field differentiates scalar coefficients.
It preserves the derived eigenline and differentiates the affine character.
No linearity over the constants field is assumed.
-/

namespace Closure.RankTwo

noncomputable section

variable {k K L : Type*} [Field k] [Field K] [Algebra k K]
  [LieRing L] [LieAlgebra K L] [Module k L]

/-- The two Leibniz rules satisfied by an actual normalizer action.
The map is linear over the ground field `k`, and only semilinear over `K`.
-/
structure IsSemilinearLieDerivation (δ : Derivation k K K) (T : L →ₗ[k] L) : Prop where
  map_smul_K : ∀ (c : K) (Z : L), T (c • Z) = δ c • Z + c • T Z
  map_lie : ∀ (Z W : L), T ⁅Z,W⁆ = ⁅T Z,W⁆ + ⁅Z,T W⁆

namespace AffineBasis

/-- The derived eigenline is invariant under every semilinear normalizer. -/
theorem normalizer_eigenline (B : AffineBasis K L)
    (δ : Derivation k K K) (T : L →ₗ[k] L)
    (hT : IsSemilinearLieDerivation δ T) :
    ∃ b : K, T B.e = b • B.e := by
  apply (B.character_eq_zero_iff (T B.e)).mp
  have h := congrArg B.character (hT.map_lie B.h B.e)
  simpa only [B.lie_h_e, map_add, B.character_lie, add_zero] using h

/-- The affine character intertwines the semilinear action with the
induced derivation of the constants field. -/
theorem normalizer_character (B : AffineBasis K L)
    (δ : Derivation k K K) (T : L →ₗ[k] L)
    (hT : IsSemilinearLieDerivation δ T) (Z : L) :
    B.character (T Z) = δ (B.character Z) := by
  obtain ⟨b,hb⟩ := B.normalizer_eigenline δ T hT
  have h := hT.map_lie Z B.e
  have h' : δ (B.character Z) • B.e + (b * B.character Z) • B.e =
      B.character (T Z) • B.e + (b * B.character Z) • B.e := by
    simpa only [B.lie_e, hT.map_smul_K, hb, lie_smul, smul_smul, mul_comm] using h
  exact ((smul_left_injective K B.e_ne_zero) (add_right_cancel h')).symm

/-- In particular the character kernel is stable under the normalizer. -/
theorem normalizer_preserves_kernel (B : AffineBasis K L)
    (δ : Derivation k K K) (T : L →ₗ[k] L)
    (hT : IsSemilinearLieDerivation δ T) {Z : L}
    (hZ : B.character Z = 0) : B.character (T Z) = 0 := by
  rw [B.normalizer_character δ T hT, hZ, map_zero]

/-- Repeated normalizer actions differentiate the character repeatedly. -/
theorem normalizer_character_iterates (B : AffineBasis K L)
    (δ : Derivation k K K) (T : L →ₗ[k] L)
    (hT : IsSemilinearLieDerivation δ T) (n : ℕ) (Z : L) :
    B.character ((T : L → L)^[n] Z) =
      (δ : K → K)^[n] (B.character Z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', B.normalizer_character δ T hT,
        ih, Function.iterate_succ_apply']

/-- The image of the affine generator is also in the derived eigenline. -/
theorem normalizer_h_in_eigenline (B : AffineBasis K L)
    (δ : Derivation k K K) (T : L →ₗ[k] L)
    (hT : IsSemilinearLieDerivation δ T) :
    ∃ c : K, T B.h = c • B.e := by
  apply (B.character_eq_zero_iff (T B.h)).mp
  rw [B.normalizer_character δ T hT, B.character_h]
  exact δ.map_one_eq_zero

/-- A ground-field constant character vanishes after one normalizer action. -/
theorem normalizer_character_eq_zero_of_base (B : AffineBasis K L)
    (δ : Derivation k K K) (T : L →ₗ[k] L)
    (hT : IsSemilinearLieDerivation δ T) (Z : L) (c : k)
    (hZ : B.character Z = algebraMap k K c) :
    B.character (T Z) = 0 := by
  rw [B.normalizer_character δ T hT, hZ]
  exact δ.map_algebraMap c

/-- The invariant-line coefficient is the second affine coordinate,
so no additional choice of a coefficient is required. -/
theorem normalizer_e_eq_secondary (B : AffineBasis K L)
    (δ : Derivation k K K) (T : L →ₗ[k] L)
    (hT : IsSemilinearLieDerivation δ T) :
    T B.e = B.secondary (T B.e) • B.e := by
  calc
    T B.e = B.character (T B.e) • B.h + B.secondary (T B.e) • B.e :=
      B.decompose (T B.e)
    _ = B.secondary (T B.e) • B.e := by
      rw [B.normalizer_character δ T hT, B.character_e, map_zero,
        zero_smul, zero_add]

/-- The affine generator has the same canonical coordinate description. -/
theorem normalizer_h_eq_secondary (B : AffineBasis K L)
    (δ : Derivation k K K) (T : L →ₗ[k] L)
    (hT : IsSemilinearLieDerivation δ T) :
    T B.h = B.secondary (T B.h) • B.e := by
  calc
    T B.h = B.character (T B.h) • B.h + B.secondary (T B.h) • B.e :=
      B.decompose (T B.h)
    _ = B.secondary (T B.h) • B.e := by
      rw [B.normalizer_character δ T hT, B.character_h, δ.map_one_eq_zero,
        zero_smul, zero_add]

/-- The second coordinate contains the two normalizer coefficients and
the derivative of the input's second coordinate. -/
theorem normalizer_secondary (B : AffineBasis K L)
    (δ : Derivation k K K) (T : L →ₗ[k] L)
    (hT : IsSemilinearLieDerivation δ T) (Z : L) :
    B.secondary (T Z) = δ (B.secondary Z) +
      B.character Z * B.secondary (T B.h) +
      B.secondary Z * B.secondary (T B.e) := by
  calc
    B.secondary (T Z) =
        B.secondary (T (B.character Z • B.h + B.secondary Z • B.e)) :=
      congrArg (fun W => B.secondary (T W)) (B.decompose Z)
    _ = _ := by
      simp only [map_add, hT.map_smul_K, map_smul,
        B.secondary_h, B.secondary_e, smul_eq_mul, mul_zero, mul_one]
      ring

/-- The full affine-coordinate formula for a semilinear normalizer. -/
theorem normalizer_affine_coordinates (B : AffineBasis K L)
    (δ : Derivation k K K) (T : L →ₗ[k] L)
    (hT : IsSemilinearLieDerivation δ T) (Z : L) :
    T Z = δ (B.character Z) • B.h +
      (δ (B.secondary Z) + B.character Z * B.secondary (T B.h) +
        B.secondary Z * B.secondary (T B.e)) • B.e := by
  calc
    T Z = B.character (T Z) • B.h + B.secondary (T Z) • B.e :=
      B.decompose (T Z)
    _ = _ := by
      rw [B.normalizer_character δ T hT, B.normalizer_secondary δ T hT]

end AffineBasis

end
end Closure.RankTwo
