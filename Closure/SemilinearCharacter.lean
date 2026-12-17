module

public import Closure.CharacterStableGeneration
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

/-!
# Descent of an equivariant character from constant residual values

The character of a normalizer action takes values in a differential field.
If its values on the original residuals belong to the ground field, the
same is true on their full operator-word span. On the generated space it
therefore descends to a ground-field linear functional annihilating every
operator image. This supplies the hypotheses for finite stable generation
of the character kernel.
-/

namespace Closure.SemilinearCharacter

noncomputable section

open Closure.CharacterGeneration

variable {k K M ι : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup M] [Module k M]

/-- The inverse image of the ground field under a field-valued character. -/
def baseValues (φ : M →ₗ[k] K) : Submodule k M :=
  (LinearMap.range (Algebra.linearMap k K)).comap φ

theorem mem_baseValues_iff (φ : M →ₗ[k] K) (z : M) :
    z ∈ baseValues φ ↔ ∃ c : k, algebraMap k K c = φ z := Iff.rfl

/-- Equivariance extends from single operators to every finite word. -/
theorem character_operatorWord (φ : M →ₗ[k] K) (T : ι → Module.End k M)
    (δ : ι → Derivation k K K)
    (hφ : ∀ i z, φ (T i z) = δ i (φ z)) (is : List ι) (z : M) :
    φ (operatorWord T is z) =
      operatorWord (fun i => (δ i).toLinearMap) is (φ z) :=
  operatorWord_intertwines φ T (fun i => (δ i).toLinearMap) hφ is z

theorem baseValues_operatorStable (φ : M →ₗ[k] K) (T : ι → Module.End k M)
    (δ : ι → Derivation k K K)
    (hφ : ∀ i z, φ (T i z) = δ i (φ z)) :
    OperatorStable T (baseValues φ) := by
  intro i z hz
  obtain ⟨c,hc⟩ := (mem_baseValues_iff φ z).mp hz
  apply (mem_baseValues_iff φ (T i z)).mpr
  refine ⟨0, ?_⟩
  rw [map_zero, hφ, ← hc, (δ i).map_algebraMap]

theorem operatorSpan_le_baseValues (φ : M →ₗ[k] K) (T : ι → Module.End k M)
    (δ : ι → Derivation k K K)
    (hφ : ∀ i z, φ (T i z) = δ i (φ z))
    (R : Set M) (hR : ∀ r ∈ R, ∃ c : k, algebraMap k K c = φ r) :
    operatorSpan T R ≤ baseValues φ := by
  apply operatorSpan_le_of_stable T R (baseValues φ)
  · intro r hr
    exact (mem_baseValues_iff φ r).mpr (hR r hr)
  · exact baseValues_operatorStable φ T δ hφ

/-- Constancy on residuals propagates to their entire stable span. -/
theorem base_values_of_operatorSpan_top (φ : M →ₗ[k] K)
    (T : ι → Module.End k M) (δ : ι → Derivation k K K)
    (hφ : ∀ i z, φ (T i z) = δ i (φ z))
    (R : Set M) (hR : ∀ r ∈ R, ∃ c : k, algebraMap k K c = φ r)
    (hgen : operatorSpan T R = ⊤) (z : M) :
    ∃ c : k, algebraMap k K c = φ z := by
  apply (mem_baseValues_iff φ z).mp
  have hle := operatorSpan_le_baseValues φ T δ hφ R hR
  rw [hgen] at hle
  exact hle (Submodule.mem_top)

/-- Under stable generation, one operator application kills the character. -/
theorem character_operator_eq_zero (φ : M →ₗ[k] K)
    (T : ι → Module.End k M) (δ : ι → Derivation k K K)
    (hφ : ∀ i z, φ (T i z) = δ i (φ z))
    (R : Set M) (hR : ∀ r ∈ R, ∃ c : k, algebraMap k K c = φ r)
    (hgen : operatorSpan T R = ⊤) (i : ι) (z : M) : φ (T i z) = 0 := by
  obtain ⟨c,hc⟩ := base_values_of_operatorSpan_top φ T δ hφ R hR hgen z
  rw [hφ, ← hc, (δ i).map_algebraMap]

/-- A field-valued linear map whose values lie in the ground field descends
uniquely along the injective algebra map. -/
def descendedCharacter (φ : M →ₗ[k] K)
    (hbase : ∀ z : M, ∃ c : k, algebraMap k K c = φ z) : M →ₗ[k] k where
  toFun z := (hbase z).choose
  map_add' x y := by
    apply (algebraMap k K).injective
    rw [(hbase (x+y)).choose_spec, (algebraMap k K).map_add,
      (hbase x).choose_spec, (hbase y).choose_spec]
    exact φ.map_add x y
  map_smul' c x := by
    apply (algebraMap k K).injective
    change algebraMap k K ((hbase (c • x)).choose) =
      algebraMap k K (c * (hbase x).choose)
    rw [(hbase (c • x)).choose_spec, map_mul, (hbase x).choose_spec]
    simpa only [Algebra.smul_def] using φ.map_smul c x

@[simp] theorem descendedCharacter_spec (φ : M →ₗ[k] K)
    (hbase : ∀ z : M, ∃ c : k, algebraMap k K c = φ z) (z : M) :
    algebraMap k K (descendedCharacter φ hbase z) = φ z :=
  (hbase z).choose_spec

theorem descendedCharacter_eq_zero_iff (φ : M →ₗ[k] K)
    (hbase : ∀ z : M, ∃ c : k, algebraMap k K c = φ z) (z : M) :
    descendedCharacter φ hbase z = 0 ↔ φ z = 0 := by
  constructor
  · intro hz
    rw [← descendedCharacter_spec φ hbase z, hz, map_zero]
  · intro hz
    apply (algebraMap k K).injective
    rw [descendedCharacter_spec φ hbase z, hz, map_zero]

theorem descendedCharacter_ker (φ : M →ₗ[k] K)
    (hbase : ∀ z : M, ∃ c : k, algebraMap k K c = φ z) :
    LinearMap.ker (descendedCharacter φ hbase) = LinearMap.ker φ := by
  ext z
  exact descendedCharacter_eq_zero_iff φ hbase z

theorem descendedCharacter_ne_zero (φ : M →ₗ[k] K)
    (hbase : ∀ z : M, ∃ c : k, algebraMap k K c = φ z) (hφ : φ ≠ 0) :
    descendedCharacter φ hbase ≠ 0 := by
  intro hz
  apply hφ
  ext z
  rw [← descendedCharacter_spec φ hbase z, hz, LinearMap.zero_apply, map_zero]
  rfl

theorem descendedCharacter_surjective (φ : M →ₗ[k] K)
    (hbase : ∀ z : M, ∃ c : k, algebraMap k K c = φ z) (hφ : φ ≠ 0) :
    Function.Surjective (descendedCharacter φ hbase) := by
  obtain ⟨h,hh⟩ := exists_normalized_lift (descendedCharacter φ hbase)
    (descendedCharacter_ne_zero φ hbase hφ)
  intro c
  exact ⟨c • h, by rw [map_smul, hh, smul_eq_mul, mul_one]⟩

theorem descendedCharacter_operator_eq_zero (φ : M →ₗ[k] K)
    (hbase : ∀ z : M, ∃ c : k, algebraMap k K c = φ z)
    (T : ι → Module.End k M) (δ : ι → Derivation k K K)
    (hφ : ∀ i z, φ (T i z) = δ i (φ z)) (i : ι) (z : M) :
    descendedCharacter φ hbase (T i z) = 0 := by
  apply (descendedCharacter_eq_zero_iff φ hbase (T i z)).mpr
  obtain ⟨c,hc⟩ := hbase z
  rw [hφ, ← hc, (δ i).map_algebraMap]

/-- Constant values on finite residual data yield a nonzero descended
character and a finite stably generating set for its kernel. -/
theorem finite_kernel_generating_set_of_constant_residuals [Finite ι]
    (φ : M →ₗ[k] K) (hφ0 : φ ≠ 0)
    (T : ι → Module.End k M) (δ : ι → Derivation k K K)
    (hφ : ∀ i z, φ (T i z) = δ i (φ z))
    (R : Set M) (hRfin : R.Finite)
    (hR : ∀ r ∈ R, ∃ c : k, algebraMap k K c = φ r)
    (hgen : operatorSpan T R = ⊤) :
    ∃ α : M →ₗ[k] k, α ≠ 0 ∧
      (∀ z, algebraMap k K (α z) = φ z) ∧
      (∀ i z, α (T i z) = 0) ∧
      LinearMap.ker α = LinearMap.ker φ ∧
      ∃ S : Set M, S.Finite ∧ S ⊆ LinearMap.ker α ∧
        operatorSpan T S = LinearMap.ker α := by
  let hb := base_values_of_operatorSpan_top φ T δ hφ R hR hgen
  let α := descendedCharacter φ hb
  have hα : α ≠ 0 := descendedCharacter_ne_zero φ hb hφ0
  have hT : ∀ i z, α (T i z) = 0 :=
    descendedCharacter_operator_eq_zero φ hb T δ hφ
  exact ⟨α,hα,descendedCharacter_spec φ hb,hT,descendedCharacter_ker φ hb,
    finite_kernel_generating_set_of_ne_zero T α hα R hRfin hT hgen⟩

end
end Closure.SemilinearCharacter
