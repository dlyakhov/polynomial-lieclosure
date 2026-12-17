module

public import Closure.PlanarUnifiedCertificate

@[expose] public section

/-!
# Finite-stage exhaustion of the original planar Lie algebra

Every element of the generated Lie algebra, including every finite complex
linear combination after scalar extension, belongs to one exact finite stage.
Consequently an actual C1 witness exists in the whole algebra if and only if
one exists at a finite stage. This is semantic completeness of stage exhaustion;
it does not assert completeness of a bounded point sampler or provide a bound
on the first witnessing stage.
-/

namespace Closure.FiniteStageExhaustion

section General

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

theorem stages_monotone (S : Set L) : Monotone (Closure.stages (k := k) S) :=
  monotone_nat_of_le_succ (Closure.stages_mono S)

theorem generator_bracket_mem_next (S : Set L) (n : ℕ)
    {x y : L} (hx : x ∈ S) (hy : y ∈ Closure.stages (k := k) S n) :
    ⁅x, y⁆ ∈ Closure.stages (k := k) S (n + 1) := by
  apply (show Submodule.span k {z | ∃ a ∈ S, ∃ b ∈ Closure.stages (k := k) S n,
      z = ⁅a, b⁆} ≤ Closure.stages (k := k) S (n + 1) from le_sup_right)
  exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

/-- Ordinary adjoint stages exhaust the full Lie span, without a dimension
assumption and without assuming that the chain stabilizes. -/
theorem iSup_stages_eq_lieSpan (S : Set L) :
    (⨆ n : ℕ, Closure.stages (k := k) S n) =
      (LieSubalgebra.lieSpan k L S).toSubmodule := by
  apply le_antisymm
  · exact iSup_le (Closure.stages_le_lieSpan S)
  · apply Closure.lieSpan_le_of_generator_stable S
    · intro x hx
      exact (le_iSup (Closure.stages (k := k) S) 0)
        (Closure.generators_mem_stages S 0 hx)
    · intro x hx y hy
      obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed
        (Closure.stages (k := k) S) (stages_monotone S).directed_le).mp hy
      exact (le_iSup (Closure.stages (k := k) S) (n + 1))
        (generator_bracket_mem_next S n hx hn)

/-- Every individual generated element is already in a finite stage. -/
theorem mem_lieSpan_iff_exists_stage (S : Set L) (x : L) :
    x ∈ LieSubalgebra.lieSpan k L S ↔
      ∃ n : ℕ, x ∈ Closure.stages (k := k) S n := by
  change x ∈ (LieSubalgebra.lieSpan k L S).toSubmodule ↔ _
  rw [← iSup_stages_eq_lieSpan S]
  exact Submodule.mem_iSup_of_directed
    (Closure.stages (k := k) S) (stages_monotone S).directed_le

/-- A finite collection of generated elements can be captured simultaneously. -/
theorem finite_subset_stage (S T : Set L) (hT : T.Finite)
    (hTS : T ⊆ LieSubalgebra.lieSpan k L S) :
    ∃ n : ℕ, T ⊆ Closure.stages (k := k) S n := by
  classical
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨0, Set.empty_subset _⟩
  | @insert x T hx hT ih =>
      obtain ⟨n, hn⟩ := (mem_lieSpan_iff_exists_stage S x).mp
        (hTS (Set.mem_insert x T))
      obtain ⟨m, hm⟩ := ih (fun y hy => hTS (Set.mem_insert_of_mem x hy))
      refine ⟨max n m, ?_⟩
      intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact stages_monotone S (Nat.le_max_left n m) hn
      · exact stages_monotone S (Nat.le_max_right n m) (hm hy)

end General
end Closure.FiniteStageExhaustion

namespace Closure.PlanarFiniteStageExhaustion

open Closure.PlanarPolynomial (FieldData)
open Closure.Plane (PlaneDerivation LocalWitness)
open Closure.Plane.C1.FiniteStage (rationalStage complexStage)

noncomputable section

theorem rationalStage_monotone (ds : List FieldData) : Monotone (rationalStage ds) :=
  Closure.FiniteStageExhaustion.stages_monotone _

theorem rational_mem_iff_exists_stage (ds : List FieldData) (D : Generic.PolyDer ℚ) :
    D ∈ PlanarPolynomialClosure.generated ds ↔ ∃ n : ℕ, D ∈ rationalStage ds n :=
  Closure.FiniteStageExhaustion.mem_lieSpan_iff_exists_stage _ _

theorem complexStage_monotone (ds : List FieldData) : Monotone (complexStage ds) := by
  intro n m hnm
  apply Submodule.span_mono
  rintro _ ⟨D, hD, rfl⟩
  exact ⟨D, rationalStage_monotone ds hnm hD, rfl⟩

/-- Extending scalars preserves exhaustion: finite complex linear combinations
of rational generated fields are captured in one common exact stage. -/
theorem iSup_complexStage_eq_baseAlgebra (ds : List FieldData) :
    (⨆ n : ℕ, complexStage ds n) =
      (Generic.baseAlgebra (K := ℂ) (PlanarPolynomialClosure.generated ds)).toSubmodule := by
  apply le_antisymm
  · exact iSup_le (Closure.Plane.C1.FiniteStage.complexStage_le_baseAlgebra ds)
  · apply Submodule.span_le.mpr
    rintro _ ⟨D, hD, rfl⟩
    obtain ⟨n, hn⟩ := (rational_mem_iff_exists_stage ds D).mp hD
    exact (le_iSup (complexStage ds) n)
      (Generic.changeCoefficients_mem_baseSubspace (rationalStage ds n) hn)

theorem complex_mem_iff_exists_stage (ds : List FieldData) (D : PlaneDerivation) :
    D ∈ Generic.baseAlgebra (K := ℂ) (PlanarPolynomialClosure.generated ds) ↔
      ∃ n : ℕ, D ∈ complexStage ds n := by
  change D ∈ (Generic.baseAlgebra (K := ℂ)
    (PlanarPolynomialClosure.generated ds)).toSubmodule ↔ _
  rw [← iSup_complexStage_eq_baseAlgebra ds]
  exact Submodule.mem_iSup_of_directed
    (complexStage ds) (complexStage_monotone ds).directed_le

theorem complex_pair_mem_stage (ds : List FieldData) (D E : PlaneDerivation)
    (hD : D ∈ Generic.baseAlgebra (K := ℂ) (PlanarPolynomialClosure.generated ds))
    (hE : E ∈ Generic.baseAlgebra (K := ℂ) (PlanarPolynomialClosure.generated ds)) :
    ∃ n : ℕ, D ∈ complexStage ds n ∧ E ∈ complexStage ds n := by
  obtain ⟨n, hn⟩ := (complex_mem_iff_exists_stage ds D).mp hD
  obtain ⟨m, hm⟩ := (complex_mem_iff_exists_stage ds E).mp hE
  exact ⟨max n m, complexStage_monotone ds (Nat.le_max_left n m) hn,
    complexStage_monotone ds (Nat.le_max_right n m) hm⟩

/-- Exact C1 witness existence is unchanged when the full algebra is replaced
by the collection of all finite stages. Points and scalar coefficients remain
arbitrary complex numbers. -/
theorem localWitness_iff_exists_stage (ds : List FieldData) :
    (∃ (p : Fin 2 → ℂ) (D E : PlaneDerivation),
      D ∈ Generic.baseAlgebra (K := ℂ) (PlanarPolynomialClosure.generated ds) ∧
      E ∈ Generic.baseAlgebra (K := ℂ) (PlanarPolynomialClosure.generated ds) ∧
      LocalWitness p D E) ↔
    ∃ (n : ℕ) (p : Fin 2 → ℂ) (D E : PlaneDerivation),
      D ∈ complexStage ds n ∧ E ∈ complexStage ds n ∧ LocalWitness p D E := by
  constructor
  · rintro ⟨p, D, E, hD, hE, hw⟩
    obtain ⟨n, hnD, hnE⟩ := complex_pair_mem_stage ds D E hD hE
    exact ⟨n, p, D, E, hnD, hnE, hw⟩
  · rintro ⟨n, p, D, E, hD, hE, hw⟩
    exact ⟨p, D, E, Closure.Plane.C1.FiniteStage.complexStage_le_baseAlgebra ds n hD,
      Closure.Plane.C1.FiniteStage.complexStage_le_baseAlgebra ds n hE, hw⟩

/-- The Stage38 common C1 certificate is semantically complete with respect to
the exact finite-stage witness family, without any search-completeness premise. -/
theorem valid_c1_iff_exists_stage (ds : List FieldData) :
    PlanarUnifiedCertificate.Valid ds .c1 ↔
      ∃ (n : ℕ) (p : Fin 2 → ℂ) (D E : PlaneDerivation),
        D ∈ complexStage ds n ∧ E ∈ complexStage ds n ∧ LocalWitness p D E := by
  constructor
  · intro h
    cases h with
    | localWitness p D E hD hE hw =>
        exact (localWitness_iff_exists_stage ds).mp ⟨p, D, E, hD, hE, hw⟩
  · rintro ⟨n, p, D, E, hD, hE, hw⟩
    exact PlanarUnifiedCertificate.of_stage_local ds n p D E hD hE hw

/-- Refuting C1 on every complete stage refutes it on the full algebra. This
requires all stages; a single bounded negative run supplies only one instance. -/
theorem no_c1_iff_all_stages (ds : List FieldData) :
    ¬ PlanarUnifiedCertificate.Valid ds .c1 ↔
      ∀ (n : ℕ) (p : Fin 2 → ℂ) (D E : PlaneDerivation),
        D ∈ complexStage ds n → E ∈ complexStage ds n → ¬ LocalWitness p D E := by
  rw [valid_c1_iff_exists_stage]
  simp only [not_exists, not_and]

end
end Closure.PlanarFiniteStageExhaustion
