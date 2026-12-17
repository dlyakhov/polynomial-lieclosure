module

public import Closure.RankTwoStructure
public import Mathlib.Algebra.Algebra.Tower

@[expose] public section

/-!
# Ground-field subspaces in the affine normal form

A subspace over the ground field which spans a two-dimensional affine Lie
algebra over the larger field contains a nonzero commutator. If its affine
character takes ground-field values, that character descends to a
surjective ground-field linear functional with abelian kernel.
Finite-dimensionality over the ground field is not assumed.
-/

namespace Closure.RankTwo.AffineBasis

noncomputable section

variable {k K L : Type*} [Field k] [Field K]
  [LieRing L] [LieAlgebra K L] [Module k L]

theorem exists_nonzero_bracket_of_span_top (B : AffineBasis K L)
    (U : Submodule k L) (hspan : Submodule.span K (U : Set L) = ⊤) :
    ∃ X ∈ U, ∃ Y ∈ U, ⁅X,Y⁆ ≠ 0 := by
  by_contra hno
  push Not at hno
  have hz {X Y : L} (hX : X ∈ Submodule.span K (U : Set L))
      (hY : Y ∈ Submodule.span K (U : Set L)) : ⁅X,Y⁆ = 0 := by
    induction hX, hY using Submodule.span_induction₂ with
    | mem_mem X Y hX hY => exact hno X hX Y hY
    | zero_left Y hY => simp
    | zero_right X hX => simp
    | add_left X Y Z _ _ _ hX hY => simp [add_lie, hX, hY]
    | add_right X Y Z _ _ _ hY hZ => simp [lie_add, hY, hZ]
    | smul_left c X Y _ _ h => simp [smul_lie, h]
    | smul_right c X Y _ _ h => simp [lie_smul, h]
  apply B.e_ne_zero
  rw [← B.lie_h_e]
  exact hz (by rw [hspan]; trivial) (by rw [hspan]; trivial)

theorem exists_nonzero_bracket_in_subspace (B : AffineBasis K L)
    (U : Submodule k L) (hspan : Submodule.span K (U : Set L) = ⊤)
    (hclosed : ∀ {X Y : L}, X ∈ U → Y ∈ U → ⁅X,Y⁆ ∈ U) :
    ∃ X ∈ U, ∃ Y ∈ U,
      ⁅X,Y⁆ ≠ 0 ∧ ⁅X,Y⁆ ∈ U ∧ B.character ⁅X,Y⁆ = 0 := by
  obtain ⟨X,hX,Y,hY,hne⟩ := B.exists_nonzero_bracket_of_span_top U hspan
  exact ⟨X,hX,Y,hY,hne,hclosed hX hY,B.character_lie X Y⟩

theorem exists_character_ne_zero_on_subspace (B : AffineBasis K L)
    (U : Submodule k L) (hspan : Submodule.span K (U : Set L) = ⊤) :
    ∃ X ∈ U, B.character X ≠ 0 := by
  by_contra hno
  push Not at hno
  have hker : Submodule.span K (U : Set L) ≤ LinearMap.ker B.character :=
    Submodule.span_le.mpr hno
  have hh : B.h ∈ Submodule.span K (U : Set L) := by rw [hspan]; trivial
  have hzero : B.character B.h = 0 := hker hh
  simp at hzero

variable [Algebra k K] [IsScalarTower k K L]

/-- The affine character descended to the ground field when all its values
on the supplied ground-field subspace lie in that field. -/
def baseCharacter (B : AffineBasis K L) (U : Submodule k L)
    (hbase : ∀ X ∈ U, ∃ c : k, algebraMap k K c = B.character X) : U →ₗ[k] k where
  toFun X := (hbase X X.property).choose
  map_add' X Y := by
    apply (algebraMap k K).injective
    rw [(hbase (X+Y) (X+Y).property).choose_spec, (algebraMap k K).map_add,
      (hbase X X.property).choose_spec, (hbase Y Y.property).choose_spec]
    exact B.character.map_add X Y
  map_smul' c X := by
    apply (algebraMap k K).injective
    change algebraMap k K ((hbase (c • X) (c • X).property).choose) =
      algebraMap k K (c * (hbase X X.property).choose)
    rw [(hbase (c • X) (c • X).property).choose_spec, map_mul,
      (hbase X X.property).choose_spec]
    rw [← IsScalarTower.algebraMap_smul K c (X : L), B.character.map_smul, smul_eq_mul]

@[simp] theorem baseCharacter_spec (B : AffineBasis K L) (U : Submodule k L)
    (hbase : ∀ X ∈ U, ∃ c : k, algebraMap k K c = B.character X) (X : U) :
    algebraMap k K (B.baseCharacter U hbase X) = B.character (X : L) :=
  (hbase X X.property).choose_spec

theorem baseCharacter_eq_zero_iff (B : AffineBasis K L) (U : Submodule k L)
    (hbase : ∀ X ∈ U, ∃ c : k, algebraMap k K c = B.character X) (X : U) :
    B.baseCharacter U hbase X = 0 ↔ B.character (X : L) = 0 := by
  constructor
  · intro hz
    rw [← B.baseCharacter_spec U hbase X, hz, map_zero]
  · intro hz
    apply (algebraMap k K).injective
    rw [B.baseCharacter_spec U hbase X, hz, map_zero]

theorem baseCharacter_surjective (B : AffineBasis K L) (U : Submodule k L)
    (hspan : Submodule.span K (U : Set L) = ⊤)
    (hbase : ∀ X ∈ U, ∃ c : k, algebraMap k K c = B.character X) :
    Function.Surjective (B.baseCharacter U hbase) := by
  obtain ⟨X,hX,hne⟩ := B.exists_character_ne_zero_on_subspace U hspan
  let u : U := ⟨X,hX⟩
  have hu : B.baseCharacter U hbase u ≠ 0 := by
    intro hz
    exact hne ((B.baseCharacter_eq_zero_iff U hbase u).mp hz)
  intro c
  refine ⟨(c / B.baseCharacter U hbase u) • u, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hu]

theorem baseCharacter_kernel_abelian (B : AffineBasis K L) (U : Submodule k L)
    (hbase : ∀ X ∈ U, ∃ c : k, algebraMap k K c = B.character X)
    {X Y : U} (hX : X ∈ LinearMap.ker (B.baseCharacter U hbase))
    (hY : Y ∈ LinearMap.ker (B.baseCharacter U hbase)) :
    ⁅(X : L),(Y : L)⁆ = 0 :=
  B.lie_eq_zero_of_character_eq_zero
    ((B.baseCharacter_eq_zero_iff U hbase X).mp hX)
    ((B.baseCharacter_eq_zero_iff U hbase Y).mp hY)

/-- The constant-character branch has an actual one-dimensional quotient
over the ground field, even when its kernel is infinite dimensional. -/
def baseCharacterQuotientEquiv (B : AffineBasis K L) (U : Submodule k L)
    (hspan : Submodule.span K (U : Set L) = ⊤)
    (hbase : ∀ X ∈ U, ∃ c : k, algebraMap k K c = B.character X) :
    (U ⧸ LinearMap.ker (B.baseCharacter U hbase)) ≃ₗ[k] k :=
  (B.baseCharacter U hbase).quotKerEquivOfSurjective
    (B.baseCharacter_surjective U hspan hbase)

theorem baseCharacter_quotient_one_dimensional (B : AffineBasis K L) (U : Submodule k L)
    (hspan : Submodule.span K (U : Set L) = ⊤)
    (hbase : ∀ X ∈ U, ∃ c : k, algebraMap k K c = B.character X) :
    FiniteDimensional k (U ⧸ LinearMap.ker (B.baseCharacter U hbase)) ∧
      Module.finrank k (U ⧸ LinearMap.ker (B.baseCharacter U hbase)) = 1 := by
  let E := B.baseCharacterQuotientEquiv U hspan hbase
  exact ⟨FiniteDimensional.of_injective E.toLinearMap E.injective,
    by simpa using E.finrank_eq⟩

end
end Closure.RankTwo.AffineBasis
