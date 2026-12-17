module

public import Closure.TangentRational
public import Closure.IdealOperatorWords
public import Mathlib.Algebra.Lie.Abelian

@[expose] public section

/-!
# Scalar coordinates for an actual rank-one ideal

A nonzero represented element of an ideal fixes its scalar coordinate.
The coordinate map is constructed from collinearity, with linearity proved
by cancellation of the nonzero direction. For an abelian ideal, all its
coordinates are first integrals of that direction. Faithfulness is needed
only to identify the original ideal with its scalar image.
-/

namespace Closure.AbelianScalar

noncomputable section

open Closure.Tangent Closure.IdealWords

variable {k F A : Type*} [Field k] [Field F] [Algebra k F]
  [LieRing A] [LieAlgebra k A]

/-- Scalar coordinates relative to an actual nonzero element of the ideal. -/
structure Coordinates (ρ : A →ₗ⁅k⁆ Derivation k F F) (J : LieIdeal k A) where
  base : J
  base_nonzero : ρ (base : A) ≠ 0
  coefficient : J →ₗ[k] F
  coefficient_spec : ∀ Z : J, ρ (Z : A) = coefficient Z • ρ (base : A)

namespace Coordinates

variable {ρ : A →ₗ⁅k⁆ Derivation k F F} {J : LieIdeal k A}

/-- Collinearity suffices to construct the coordinate map. No linearity
or uniqueness of the chosen scalar coefficients is assumed. -/
def ofCollinear (ρ : A →ₗ⁅k⁆ Derivation k F F) (J : LieIdeal k A)
    (z₀ : J) (hz₀ : ρ (z₀ : A) ≠ 0)
    (hcol : ∀ Z : J, ∃ f : F, ρ (Z : A) = f • ρ (z₀ : A)) :
    Coordinates ρ J := by
  classical
  let f : J → F := fun Z => Classical.choose (hcol Z)
  have hf (Z : J) : ρ (Z : A) = f Z • ρ (z₀ : A) :=
    Classical.choose_spec (hcol Z)
  refine ⟨z₀, hz₀, { toFun := f, map_add' := ?_, map_smul' := ?_ }, hf⟩
  · intro Z W
    apply tangent_multiplier_injective hz₀
    calc
      f (Z + W) • ρ (z₀ : A) = ρ ((Z + W : J) : A) := (hf (Z + W)).symm
      _ = ρ (Z : A) + ρ (W : A) := ρ.map_add (Z : A) (W : A)
      _ = (f Z + f W) • ρ (z₀ : A) := by rw [hf Z, hf W, add_smul]
  · intro c Z
    apply tangent_multiplier_injective hz₀
    calc
      f (c • Z) • ρ (z₀ : A) = ρ ((c • Z : J) : A) := (hf (c • Z)).symm
      _ = c • ρ (Z : A) := ρ.map_smul c (Z : A)
      _ = (c • f Z) • ρ (z₀ : A) := by rw [hf Z, smul_assoc]

variable (C : Coordinates ρ J)

/-- The actual nonzero rational direction represented by the chosen base. -/
def direction : Derivation k F F := ρ (C.base : A)

theorem direction_ne_zero : C.direction ≠ 0 := C.base_nonzero

/-- The scalar space is the image of the actual ideal. -/
def space : Submodule k F := C.coefficient.range

@[simp] theorem mem_space_iff (g : F) :
    g ∈ C.space ↔ ∃ Z : J, C.coefficient Z = g := Iff.rfl

theorem coefficient_mem_space (Z : J) : C.coefficient Z ∈ C.space := ⟨Z,rfl⟩

/-- A coordinate is uniquely determined by the represented field. -/
theorem coefficient_eq_iff (Z : J) (g : F) :
    C.coefficient Z = g ↔ ρ (Z : A) = g • C.direction := by
  constructor
  · intro h
    rw [C.coefficient_spec Z, h]
    rfl
  · intro h
    apply tangent_multiplier_injective C.direction_ne_zero
    exact (C.coefficient_spec Z).symm.trans h

@[simp] theorem coefficient_base : C.coefficient C.base = 1 := by
  apply (C.coefficient_eq_iff C.base 1).mpr
  exact (one_smul F C.direction).symm

theorem one_mem_space : (1 : F) ∈ C.space := by
  rw [← C.coefficient_base]
  exact C.coefficient_mem_space C.base

/-- Evaluating one nonzero component gives an explicit division formula
for every coefficient. -/
theorem coefficient_eq_div (Z : J) (t : F) (ht : C.direction t ≠ 0) :
    C.coefficient Z = (ρ (Z : A)) t / C.direction t := by
  apply (eq_div_iff ht).mpr
  symm
  exact congrArg (fun D : Derivation k F F => D t) (C.coefficient_spec Z)

theorem coefficient_injective (hρ : Function.Injective ρ) :
    Function.Injective C.coefficient := by
  intro Z W h
  apply Subtype.ext
  apply hρ
  rw [C.coefficient_spec Z, C.coefficient_spec W, h]

/-- A faithful representation identifies the original ideal and its
scalar coordinate space, including in infinite dimension. -/
def coefficientEquiv (hρ : Function.Injective ρ) : J ≃ₗ[k] C.space :=
  LinearEquiv.ofInjective C.coefficient (C.coefficient_injective hρ)

@[simp] theorem coefficientEquiv_apply (hρ : Function.Injective ρ) (Z : J) :
    (C.coefficientEquiv hρ Z : F) = C.coefficient Z := rfl

@[simp] theorem coefficientEquiv_symm_spec (hρ : Function.Injective ρ) (g : C.space) :
    C.coefficient ((C.coefficientEquiv hρ).symm g) = (g : F) := by
  exact congrArg (fun f : C.space => (f : F))
    ((C.coefficientEquiv hρ).apply_symm_apply g)

theorem finiteDimensional_iff (hρ : Function.Injective ρ) :
    FiniteDimensional k J ↔ FiniteDimensional k C.space := by
  constructor
  · intro h
    let := h
    exact (C.coefficientEquiv hρ).finiteDimensional
  · intro h
    let := h
    exact (C.coefficientEquiv hρ).symm.finiteDimensional

theorem finrank_eq (hρ : Function.Injective ρ) :
    Module.finrank k J = Module.finrank k C.space :=
  (C.coefficientEquiv hρ).finrank_eq

/-- Abelianity is retained by the actual represented derivations. -/
theorem image_lie_eq_zero (habel : IsLieAbelian J) (Z W : J) :
    ⁅ρ (Z : A), ρ (W : A)⁆ = 0 := by
  calc
    ⁅ρ (Z : A), ρ (W : A)⁆ = ρ ((⁅Z,W⁆ : J) : A) :=
      (ρ.map_lie (Z : A) (W : A)).symm
    _ = 0 := by rw [habel.trivial Z W]; exact map_zero ρ

/-- Every coefficient of an abelian ideal is a first integral of the
chosen direction. This uses the fact that the base belongs to the ideal. -/
theorem direction_coefficient_eq_zero (habel : IsLieAbelian J) (Z : J) :
    C.direction (C.coefficient Z) = 0 := by
  have hbr := image_lie_eq_zero (ρ := ρ) habel C.base Z
  rw [C.coefficient_spec Z] at hbr
  change ⁅C.direction, C.coefficient Z • C.direction⁆ = 0 at hbr
  rw [derivation_bracket_smul_right, lie_self, smul_zero, add_zero] at hbr
  apply tangent_multiplier_injective C.direction_ne_zero
  simpa only [zero_smul] using hbr

theorem direction_eq_zero_of_mem_space (habel : IsLieAbelian J)
    {g : F} (hg : g ∈ C.space) : C.direction g = 0 := by
  obtain ⟨Z,rfl⟩ := hg
  exact C.direction_coefficient_eq_zero habel Z

theorem space_subset_constants (habel : IsLieAbelian J) :
    (C.space : Set F) ⊆ constantsField C.direction := by
  intro g hg
  exact C.direction_eq_zero_of_mem_space habel hg

theorem space_multiples_lie_eq_zero (habel : IsLieAbelian J)
    {f g : F} (hf : f ∈ C.space) (hg : g ∈ C.space) :
    ⁅f • C.direction, g • C.direction⁆ = 0 := by
  rw [tangent_bracket, C.direction_eq_zero_of_mem_space habel hf,
    C.direction_eq_zero_of_mem_space habel hg]
  simp

/-- The coefficient of the normalizer action on the actual base element. -/
def normalizingCoefficient (X : A) : F :=
  C.coefficient (idealAdjoint J X C.base)

theorem normalizingCoefficient_spec (X : A) :
    ⁅ρ X, C.direction⁆ = C.normalizingCoefficient X • C.direction := by
  calc
    ⁅ρ X, C.direction⁆ = ρ (idealAdjoint J X C.base : A) :=
      (ρ.map_lie X (C.base : A)).symm
    _ = C.normalizingCoefficient X • C.direction :=
      C.coefficient_spec (idealAdjoint J X C.base)

theorem normalizingCoefficient_mem_space (X : A) :
    C.normalizingCoefficient X ∈ C.space :=
  C.coefficient_mem_space (idealAdjoint J X C.base)

end Coordinates
end
end Closure.AbelianScalar
