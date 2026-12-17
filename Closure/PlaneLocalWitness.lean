module

public import Closure.PlaneTaylorAt
public import Closure.PlaneHomogeneousWitness
public import Closure.PlaneFiltration

@[expose] public section

/-!
# A local symbol witness forces infinite-dimensional Lie closure

All iterates here are actual polynomial derivations.  The first homogeneous
terms are transported through the bracket, and their strictly increasing
Taylor orders give linear independence inside any containing Lie subalgebra.
-/

namespace Closure.Plane

noncomputable section

open HomogeneousField

theorem witness_hasLeading_adIterate {F G : HomogeneousField} {l : Option ℂ}
    (hw : WitnessAt F G l) {D E : PlaneDerivation}
    (hD : HasLeading D (F.val.mu + 1) F.val.toDerivation)
    (hE : HasLeading E (G.val.mu + 1) G.val.toDerivation) (n : ℕ) :
    HasLeading (adIterate D E n) (n * F.val.mu + G.val.mu + 1)
      (adIterate F.val.toDerivation G.val.toDerivation n) := by
  induction n with
  | zero => simpa using hE
  | succ n ih =>
      have hnz := hw.adIterate_ne_zero (n + 1)
      rw [adIterate_succ] at hnz
      have hh := leading_bracket hD ih (by omega) (by omega) hnz
      have he : (F.val.mu + 1) + (n * F.val.mu + G.val.mu + 1) - 1 =
          (n + 1) * F.val.mu + G.val.mu + 1 := by
        simp only [Nat.add_mul, Nat.one_mul]
        omega
      simpa only [he, adIterate_succ] using hh

theorem witness_adIterate_linearIndependent {F G : HomogeneousField} {l : Option ℂ}
    (hw : WitnessAt F G l) {D E : PlaneDerivation}
    (hD : HasLeading D (F.val.mu + 1) F.val.toDerivation)
    (hE : HasLeading E (G.val.mu + 1) G.val.toDerivation) :
    LinearIndependent ℂ (adIterate D E) := by
  apply linearIndependent_of_triangular_extractors (adIterate D E)
    (fun n => taylorComponent (n * F.val.mu + G.val.mu + 1))
  · intro n
    rw [(witness_hasLeading_adIterate hw hD hE n).2.1]
    exact hw.adIterate_ne_zero n
  · intro n m hnm
    apply (witness_hasLeading_adIterate hw hD hE m).1
    have := F.val.mu_pos
    nlinarith

theorem witness_not_finiteDimensional (A : LieSubalgebra ℂ PlaneDerivation)
    {D E : PlaneDerivation} (hDA : D ∈ A) (hEA : E ∈ A)
    {F G : HomogeneousField} {l : Option ℂ} (hw : WitnessAt F G l)
    (hD : HasLeading D (F.val.mu + 1) F.val.toDerivation)
    (hE : HasLeading E (G.val.mu + 1) G.val.toDerivation) :
    ¬ FiniteDimensional ℂ A := by
  let v : ℕ → A := fun n => ⟨adIterate D E n, adIterate_mem A hDA hEA n⟩
  let extract : ℕ → A →ₗ[ℂ] PlaneDerivation := fun n =>
    (taylorComponent (n * F.val.mu + G.val.mu + 1)).comp A.toSubmodule.subtype
  apply not_finiteDimensional_of_triangular_extractors v extract
  · intro n
    change taylorComponent (n * F.val.mu + G.val.mu + 1) (adIterate D E n) ≠ 0
    rw [(witness_hasLeading_adIterate hw hD hE n).2.1]
    exact hw.adIterate_ne_zero n
  · intro n m hnm
    change taylorComponent (n * F.val.mu + G.val.mu + 1) (adIterate D E m) = 0
    apply (witness_hasLeading_adIterate hw hD hE m).1
    have := F.val.mu_pos
    nlinarith

/-- A local witness is the Stage-3 symbol certificate applied to the actual
lowest Taylor parts at `p`. The positive weights ensure orders at least two. -/
def LocalWitness (p : Fin 2 → ℂ) (D E : PlaneDerivation) : Prop :=
  ∃ F G : HomogeneousField, ∃ l : Option ℂ,
    HasLeadingAt p D (F.val.mu + 1) F.val.toDerivation ∧
    HasLeadingAt p E (G.val.mu + 1) G.val.toDerivation ∧ WitnessAt F G l

theorem localWitness_not_finiteDimensional (p : Fin 2 → ℂ)
    (A : LieSubalgebra ℂ PlaneDerivation) {D E : PlaneDerivation}
    (hDA : D ∈ A) (hEA : E ∈ A) (hw : LocalWitness p D E) :
    ¬ FiniteDimensional ℂ A := by
  obtain ⟨F, G, l, hD, hE, hFG⟩ := hw
  have hDt : pointTranslate p D ∈ translatedAlgebra p A := by
    exact ⟨D, hDA, rfl⟩
  have hEt : pointTranslate p E ∈ translatedAlgebra p A := by
    exact ⟨E, hEA, rfl⟩
  have hinf := witness_not_finiteDimensional (translatedAlgebra p A) hDt hEt hFG hD hE
  intro hfin
  exact hinf ((translatedAlgebra_finiteDimensional_iff p A).mpr hfin)

end
end Closure.Plane
