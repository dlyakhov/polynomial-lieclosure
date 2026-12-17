module

public import Closure.TangentRankTwo
public import Closure.SemilinearCharacter
public import Closure.TangentFiniteReduction

@[expose] public section

/-!
# The actual abelian ideal in the constant-character rank-two branch

The affine character kernel of the polynomial tangent ideal is an actual
abelian ideal of the original polynomial algebra. Constant character values
on finite residual generators yield an explicit finite stable generating
set for this ideal and preserve the finite-dimensionality question.
-/

namespace Closure.TangentRankTwo

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

open Closure.Generic Closure.Tangent Closure.RankTwo Closure.IdealWords
open Closure.CharacterGeneration Closure.SemilinearCharacter

variable {k : Type*} [Field k]

/-- The affine character kernel, embedded as a Lie ideal in the original
polynomial algebra. Its ideal property needs no base-valuedness assumption. -/
def tangentCharacterIdeal (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V)) : LieIdeal k A where
  toSubmodule := (LinearMap.ker (tangentCharacter A V hV hnorm B)).map
    (tangentIdeal A V hnorm).toSubmodule.subtype
  lie_mem {X Y} hY := by
    obtain ⟨Z,hZ,rfl⟩ := Submodule.mem_map.mp hY
    apply Submodule.mem_map.mpr
    refine ⟨idealAdjoint (tangentIdeal A V hnorm) X Z,?_,rfl⟩
    change tangentCharacter A V hV hnorm B
      (idealAdjoint (tangentIdeal A V hnorm) X Z) = 0
    rw [tangentCharacter_equivariant]
    change tangentCharacter A V hV hnorm B Z = 0 at hZ
    rw [hZ]
    exact (firstIntegralRestriction A V hnorm X).map_zero

theorem tangentCharacterIdeal_le_tangent (A : LieSubalgebra k (PolyDer k))
    (V : PolyDer k) (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V)) :
    tangentCharacterIdeal A V hV hnorm B ≤ tangentIdeal A V hnorm := by
  intro Y hY
  obtain ⟨Z,hZ,rfl⟩ := Submodule.mem_map.mp hY
  exact Z.property

theorem coe_mem_tangentCharacterIdeal_iff (A : LieSubalgebra k (PolyDer k))
    (V : PolyDer k) (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (Z : tangentIdeal A V hnorm) :
    (Z : A) ∈ tangentCharacterIdeal A V hV hnorm B ↔
      tangentCharacter A V hV hnorm B Z = 0 := by
  constructor
  · intro hZ
    obtain ⟨Y,hY,hYZ⟩ := Submodule.mem_map.mp hZ
    have heq : Y = Z := Subtype.ext hYZ
    exact heq ▸ hY
  · intro hZ
    exact Submodule.mem_map.mpr ⟨Z,hZ,rfl⟩

theorem tangentCharacterIdeal_abelian (A : LieSubalgebra k (PolyDer k))
    (V : PolyDer k) (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V)) :
    IsLieAbelian (tangentCharacterIdeal A V hV hnorm B) := by
  constructor
  intro X Y
  apply Subtype.ext
  obtain ⟨Z,hZ,hZX⟩ := Submodule.mem_map.mp X.property
  obtain ⟨U,hU,hUY⟩ := Submodule.mem_map.mp Y.property
  change ⁅(X : A),(Y : A)⁆ = 0
  rw [← hZX,← hUY]
  let ZI : tangentIdeal A V hnorm := Z
  let UI : tangentIdeal A V hnorm := U
  have hz : ⁅ZI,UI⁆ = 0 := by
    apply idealIntoSpan_injective A V hV hnorm
    rw [idealIntoSpan_lie,map_zero]
    exact B.lie_eq_zero_of_character_eq_zero hZ hU
  exact congrArg (fun W : tangentIdeal A V hnorm => (W : A)) hz

/-- The intrinsic character kernel and its ambient ideal have the same
underlying vector space. -/
def tangentCharacterKernelEquiv (A : LieSubalgebra k (PolyDer k))
    (V : PolyDer k) (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V)) :
    LinearMap.ker (tangentCharacter A V hV hnorm B) ≃ₗ[k]
      tangentCharacterIdeal A V hV hnorm B :=
  Submodule.equivMapOfInjective (tangentIdeal A V hnorm).toSubmodule.subtype
    Subtype.val_injective (LinearMap.ker (tangentCharacter A V hV hnorm B))

/-- The kernel remains nonzero in the affine rank-two case: it contains
a nonzero bracket of two actual polynomial tangent fields. -/
theorem tangentCharacterIdeal_ne_bot (A : LieSubalgebra k (PolyDer k))
    (V : PolyDer k) (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V)) :
    tangentCharacterIdeal A V hV hnorm B ≠ ⊥ := by
  obtain ⟨Y,Z,hYZ⟩ := exists_nonzero_bracket_in_ideal A V hV hnorm B
  intro hz
  have hmem : (⁅Y,Z⁆ : tangentIdeal A V hnorm).val ∈
      tangentCharacterIdeal A V hV hnorm B :=
    (coe_mem_tangentCharacterIdeal_iff A V hV hnorm B ⁅Y,Z⁆).mpr
      (tangentCharacter_lie A V hV hnorm B Y Z)
  rw [hz] at hmem
  have hzero : (⁅Y,Z⁆ : tangentIdeal A V hnorm).val = 0 := hmem
  exact hYZ (Subtype.ext hzero)

/-- Once the character takes ground-field values, its one-dimensional
scalar image can be split off without changing finite-dimensionality. -/
theorem tangent_finiteDimensional_iff_characterIdeal
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (hbase : ∀ Z : tangentIdeal A V hnorm,
      ∃ c : k, algebraMap k (TangentConstants V) c =
        tangentCharacter A V hV hnorm B Z) :
    FiniteDimensional k (tangentIdeal A V hnorm) ↔
      FiniteDimensional k (tangentCharacterIdeal A V hV hnorm B) := by
  let φ := tangentCharacter A V hV hnorm B
  let α := descendedCharacter φ hbase
  let E : LinearMap.ker α ≃ₗ[k] tangentCharacterIdeal A V hV hnorm B :=
    (LinearEquiv.ofEq _ _ (descendedCharacter_ker φ hbase)) ≪≫ₗ
      tangentCharacterKernelEquiv A V hV hnorm B
  constructor
  · intro hfin
    let := (finiteDimensional_iff_kernel α).mp hfin
    exact E.finiteDimensional
  · intro hfin
    let := hfin
    apply (finiteDimensional_iff_kernel α).mpr
    exact E.symm.finiteDimensional

/-- With a finite transverse quotient, the whole original algebra reduces
to the actual abelian character ideal. -/
theorem algebra_finiteDimensional_iff_characterIdeal
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (hbase : ∀ Z : tangentIdeal A V hnorm,
      ∃ c : k, algebraMap k (TangentConstants V) c =
        tangentCharacter A V hV hnorm B Z)
    (hQ : FiniteDimensional k (A ⧸ tangentIdeal A V hnorm)) :
    FiniteDimensional k A ↔
      FiniteDimensional k (tangentCharacterIdeal A V hV hnorm B) :=
  (tangent_finiteDimensional_iff_coefficients A V hV hnorm hQ).trans
    ((tangentCoefficients_finiteDimensional_iff A V hV hnorm).trans
      (tangent_finiteDimensional_iff_characterIdeal A V hV hnorm B hbase))

/-- Some original residual already has nonzero affine character. No search
through higher operator words is required to find a normalized lift. -/
theorem exists_residual_tangentCharacter_ne_zero {ι : Type*}
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (X : ι → A) (R : Set (tangentIdeal A V hnorm))
    (hgen : operatorSpan (fun i => idealAdjoint (tangentIdeal A V hnorm) (X i)) R = ⊤) :
    ∃ r ∈ R, tangentCharacter A V hV hnorm B r ≠ 0 := by
  by_contra hn
  push Not at hn
  apply tangentCharacter_ne_zero A V hV hnorm B
  have hle : operatorSpan (fun i => idealAdjoint (tangentIdeal A V hnorm) (X i)) R ≤
      LinearMap.ker (tangentCharacter A V hV hnorm B) := by
    apply operatorSpan_le_of_stable
    · intro r hr
      exact hn r hr
    · intro i z hz
      change tangentCharacter A V hV hnorm B
        (idealAdjoint (tangentIdeal A V hnorm) (X i) z) = 0
      rw [tangentCharacter_equivariant]
      change tangentCharacter A V hV hnorm B z = 0 at hz
      rw [hz]
      exact (firstIntegralRestriction A V hnorm (X i)).map_zero
  rw [hgen] at hle
  apply LinearMap.ext
  intro z
  change tangentCharacter A V hV hnorm B z = 0
  exact hle (Submodule.mem_top)

/-- A nonzero residual value of the descended character gives the actual
normalized polynomial lift by one ground-field scalar division. -/
theorem exists_normalized_residual_lift {ι : Type*}
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (X : ι → A) (R : Set (tangentIdeal A V hnorm))
    (hgen : operatorSpan (fun i => idealAdjoint (tangentIdeal A V hnorm) (X i)) R = ⊤)
    (α : tangentIdeal A V hnorm →ₗ[k] k)
    (hα : ∀ Z, algebraMap k (TangentConstants V) (α Z) =
      tangentCharacter A V hV hnorm B Z) :
    ∃ r ∈ R, α r ≠ 0 ∧ α ((α r)⁻¹ • r) = 1 := by
  obtain ⟨r,hr,hrφ⟩ := exists_residual_tangentCharacter_ne_zero A V hV hnorm B X R hgen
  have hrα : α r ≠ 0 := by
    intro hz
    apply hrφ
    rw [← hα r,hz,map_zero]
  refine ⟨r,hr,hrα,?_⟩
  simp only [map_smul,smul_eq_mul,inv_mul_cancel₀ hrα]

/-- Constant residual character values give explicit finite generators for
the actual abelian ideal, with a normalized actual polynomial tangent lift. -/
theorem tangent_rank_two_constant_reduction {ι : Type*} [Finite ι]
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (X : ι → A) (R : Set (tangentIdeal A V hnorm)) (hRfin : R.Finite)
    (hR : ∀ r ∈ R, ∃ c : k, algebraMap k (TangentConstants V) c =
      tangentCharacter A V hV hnorm B r)
    (hgen : operatorSpan (fun i => idealAdjoint (tangentIdeal A V hnorm) (X i)) R = ⊤) :
    ∃ (α : tangentIdeal A V hnorm →ₗ[k] k) (h : tangentIdeal A V hnorm),
      α h = 1 ∧
      (∀ Z, algebraMap k (TangentConstants V) (α Z) = tangentCharacter A V hV hnorm B Z) ∧
      (∀ Y : A, ∀ Z, α (idealAdjoint (tangentIdeal A V hnorm) Y Z) = 0) ∧
      IsCompl (Submodule.span k ({h} : Set (tangentIdeal A V hnorm))) (LinearMap.ker α) ∧
      (kernelResiduals (fun i => idealAdjoint (tangentIdeal A V hnorm) (X i)) α R h).Finite ∧
      operatorSpan (fun i => idealAdjoint (tangentIdeal A V hnorm) (X i))
        (kernelResiduals (fun i => idealAdjoint (tangentIdeal A V hnorm) (X i)) α R h) =
          LinearMap.ker α ∧
      (LinearMap.ker α).map (tangentIdeal A V hnorm).toSubmodule.subtype =
        (tangentCharacterIdeal A V hV hnorm B).toSubmodule ∧
      (FiniteDimensional k (tangentIdeal A V hnorm) ↔
        FiniteDimensional k (tangentCharacterIdeal A V hV hnorm B)) := by
  let φ := tangentCharacter A V hV hnorm B
  let T : ι → Module.End k (tangentIdeal A V hnorm) :=
    fun i => idealAdjoint (tangentIdeal A V hnorm) (X i)
  let δ : ι → Derivation k (TangentConstants V) (TangentConstants V) :=
    fun i => firstIntegralRestriction A V hnorm (X i)
  have hφ : ∀ i z, φ (T i z) = δ i (φ z) :=
    fun i z => tangentCharacter_equivariant A V hV hnorm B (X i) z
  let hb := base_values_of_operatorSpan_top φ T δ hφ R hR hgen
  let α := descendedCharacter φ hb
  obtain ⟨r,hr,hrα,hh⟩ := exists_normalized_residual_lift A V hV hnorm B X R hgen
    α (descendedCharacter_spec φ hb)
  let h : tangentIdeal A V hnorm := (α r)⁻¹ • r
  have hT : ∀ Y : A, ∀ Z, α (idealAdjoint (tangentIdeal A V hnorm) Y Z) = 0 := by
    intro Y Z
    apply (descendedCharacter_eq_zero_iff φ hb _).mpr
    rw [tangentCharacter_equivariant]
    obtain ⟨c,hc⟩ := hb Z
    rw [← hc]
    exact (firstIntegralRestriction A V hnorm Y).map_algebraMap c
  refine ⟨α,h,hh,descendedCharacter_spec φ hb,hT,
    span_lift_isCompl_kernel α h hh,kernelResiduals_finite T α R hRfin h,
    (kernel_eq_operatorSpan T α R h hh (fun i => hT (X i)) hgen).symm,?_,
    tangent_finiteDimensional_iff_characterIdeal A V hV hnorm B hb⟩
  change (LinearMap.ker (descendedCharacter φ hb)).map _ = (LinearMap.ker φ).map _
  rw [descendedCharacter_ker]

/-- The new generators can be returned as actual elements of the original
polynomial algebra, with the existing ambient adjoint-word semantics. -/
theorem tangent_rank_two_finite_abelian_generators {ι : Type*} [Finite ι]
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (X : ι → A) (R : Set (tangentIdeal A V hnorm)) (hRfin : R.Finite)
    (hR : ∀ r ∈ R, ∃ c : k, algebraMap k (TangentConstants V) c =
      tangentCharacter A V hV hnorm B r)
    (hgen : operatorSpan (fun i => idealAdjoint (tangentIdeal A V hnorm) (X i)) R = ⊤) :
    ∃ Γ : Set A, Γ.Finite ∧ Γ ⊆ tangentCharacterIdeal A V hV hnorm B ∧
      adjointSpan (Set.range X) Γ = (tangentCharacterIdeal A V hV hnorm B).toSubmodule := by
  obtain ⟨α,h,hh,hα,hT,hcompl,hΓfin,hΓgen,hmap,hfd⟩ :=
    tangent_rank_two_constant_reduction A V hV hnorm B X R hRfin hR hgen
  let T : ι → Module.End k (tangentIdeal A V hnorm) :=
    fun i => idealAdjoint (tangentIdeal A V hnorm) (X i)
  let S := kernelResiduals T α R h
  have hS : S ⊆ LinearMap.ker α :=
    kernelResiduals_subset_ker T α R h hh (fun i => hT (X i))
  refine ⟨(fun Z : tangentIdeal A V hnorm => (Z : A)) '' S,hΓfin.image _,?_,?_⟩
  · rintro Z ⟨Y,hY,rfl⟩
    change (Y : A) ∈ (tangentCharacterIdeal A V hV hnorm B).toSubmodule
    rw [← hmap]
    exact Submodule.mem_map.mpr ⟨Y,hS hY,rfl⟩
  · rw [← map_operatorSpan_eq_adjointSpan (tangentIdeal A V hnorm) X S,
      hΓgen,hmap]

/-- The positive rank-two branch reduces the original closure question to
a nonzero abelian ideal with finite adjoint-word generators. -/
theorem tangent_rank_two_reduction_to_abelian {ι : Type*} [Finite ι]
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (B : AffineBasis (TangentConstants V) (TangentLieSpan A V))
    (X : ι → A) (R : Set (tangentIdeal A V hnorm)) (hRfin : R.Finite)
    (hR : ∀ r ∈ R, ∃ c : k, algebraMap k (TangentConstants V) c =
      tangentCharacter A V hV hnorm B r)
    (hgen : operatorSpan (fun i => idealAdjoint (tangentIdeal A V hnorm) (X i)) R = ⊤)
    (hQ : FiniteDimensional k (A ⧸ tangentIdeal A V hnorm)) :
    ∃ J : LieIdeal k A, J ≠ ⊥ ∧ IsLieAbelian J ∧ J ≤ tangentIdeal A V hnorm ∧
      (FiniteDimensional k A ↔ FiniteDimensional k J) ∧
      ∃ Γ : Set A, Γ.Finite ∧ Γ ⊆ J ∧ adjointSpan (Set.range X) Γ = J.toSubmodule := by
  have hbase : ∀ Z : tangentIdeal A V hnorm,
      ∃ c : k, algebraMap k (TangentConstants V) c =
        tangentCharacter A V hV hnorm B Z := by
    apply base_values_of_operatorSpan_top (tangentCharacter A V hV hnorm B)
      (fun i => idealAdjoint (tangentIdeal A V hnorm) (X i))
      (fun i => firstIntegralRestriction A V hnorm (X i))
      (fun i Z => tangentCharacter_equivariant A V hV hnorm B (X i) Z) R hR hgen
  exact ⟨tangentCharacterIdeal A V hV hnorm B,
    tangentCharacterIdeal_ne_bot A V hV hnorm B,
    tangentCharacterIdeal_abelian A V hV hnorm B,
    tangentCharacterIdeal_le_tangent A V hV hnorm B,
    algebra_finiteDimensional_iff_characterIdeal A V hV hnorm B hbase hQ,
    tangent_rank_two_finite_abelian_generators A V hV hnorm B X R hRfin hR hgen⟩

end
end Closure.TangentRankTwo
