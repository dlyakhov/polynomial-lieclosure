module

public import Closure.PlaneLocalWitness
public import Closure.PlaneTaylorHomogeneous
public import Closure.PlanePointJets

@[expose] public section

/-!
# The local order test for arbitrary polynomial fields

No input field is assumed homogeneous.  The two selected fields must have
order at least two at the chosen point, and their lowest Taylor parts must
have a nonzero bracket.  The homogeneous dichotomy is applied to these
proved Taylor heads and every witness is lifted to actual derivations.
-/

namespace Closure.Plane

noncomputable section

open HomogeneousField

def TripleLocalWitness (p : Fin 2 → ℂ) (D E : PlaneDerivation) : Prop :=
  LocalWitness p D E ∨ LocalWitness p E D ∨
  LocalWitness p D ⁅D, E⁆ ∨ LocalWitness p ⁅D, E⁆ D ∨
  LocalWitness p E ⁅D, E⁆ ∨ LocalWitness p ⁅D, E⁆ E

/-- Every field above the bound supplies one of the four ordered witnesses. -/
def HighOrderWitnesses (p : Fin 2 → ℂ) (D E : PlaneDerivation) (B : ℚ) : Prop :=
  ∀ H : PlaneDerivation, H ≠ 0 → B + 1 < (orderAt p H : ℚ) →
    LocalWitness p D H ∨ LocalWitness p H D ∨
    LocalWitness p E H ∨ LocalWitness p H E

/-- The bounded branch, including the exact finite-jet dimension bound. -/
structure LocalOrderCertificate (p : Fin 2 → ℂ)
    (A : LieSubalgebra ℂ PlaneDerivation) (D E : PlaneDerivation) (B : ℚ) : Prop where
  bound_pos : 0 < B
  high_order_witness : HighOrderWitnesses p D E B
  finite_iff : FiniteDimensional ℂ A ↔
    ∀ H ∈ A, H ≠ 0 → (orderAt p H : ℚ) ≤ B + 1
  finrank_bound : FiniteDimensional ℂ A →
    Module.finrank ℂ A ≤ (Nat.floor B + 2) * (Nat.floor B + 3)

theorem degreeBound_highOrderWitnesses (p : Fin 2 → ℂ) (D E : PlaneDerivation)
    (F G : HomogeneousField) (l : Option ℂ) (B : ℚ)
    (hD : HasLeadingAt p D (F.val.mu + 1) F.val.toDerivation)
    (hE : HasLeadingAt p E (G.val.mu + 1) G.val.toDerivation)
    (hB : DegreeBoundAt F G l B) : HighOrderWitnesses p D E B := by
  intro H hH hhigh
  have horder : 2 ≤ orderAt p H := by
    have hh : (1 : ℚ) < (orderAt p H : ℚ) := by linarith [hB.1]
    have hh' : 1 < orderAt p H := by exact_mod_cast hh
    omega
  have hHt : pointTranslate p H ≠ 0 := HasLeading.ne_zero (hasLeadingAt_order p hH)
  obtain ⟨K, hKm, hK⟩ := exists_homogeneousField_leadingPart hHt horder
  have hHL : HasLeadingAt p H (K.val.mu + 1) K.val.toDerivation := by
    change HasLeading (pointTranslate p H) (K.val.mu + 1) K.val.toDerivation
    rw [hKm, hK]
    exact hasLeading_order hHt
  have hmu : B < (K.val.mu : ℚ) := by
    have he : (K.val.mu : ℚ) + 1 = (orderAt p H : ℚ) := by
      exact_mod_cast hKm
    linarith
  rcases hB.2.2.2 K hmu with hw | hw | hw | hw
  · exact Or.inl ⟨F, K, l, hD, hHL, hw⟩
  · exact Or.inr (Or.inl ⟨K, F, l, hHL, hD, hw⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨G, K, l, hE, hHL, hw⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨K, G, l, hHL, hE, hw⟩))

theorem HighOrderWitnesses.symm {p : Fin 2 → ℂ} {D E : PlaneDerivation} {B : ℚ}
    (h : HighOrderWitnesses p D E B) : HighOrderWitnesses p E D B := by
  intro H hH hhigh
  rcases h H hH hhigh with hw | hw | hw | hw
  · exact Or.inr (Or.inr (Or.inl hw))
  · exact Or.inr (Or.inr (Or.inr hw))
  · exact Or.inl hw
  · exact Or.inr (Or.inl hw)

theorem localOrderCertificate_of_highOrderWitnesses (p : Fin 2 → ℂ)
    (A : LieSubalgebra ℂ PlaneDerivation) (D E : PlaneDerivation)
    (hDA : D ∈ A) (hEA : E ∈ A) (B : ℚ) (hB : 0 < B)
    (hw : HighOrderWitnesses p D E B) : LocalOrderCertificate p A D E B := by
  have hnecess : FiniteDimensional ℂ A →
      ∀ H ∈ A, H ≠ 0 → (orderAt p H : ℚ) ≤ B + 1 := by
    intro hfinite H hHA hH
    by_contra hbad
    have hhigh : B + 1 < (orderAt p H : ℚ) := lt_of_not_ge hbad
    rcases hw H hH hhigh with hh | hh | hh | hh
    · exact localWitness_not_finiteDimensional p A hDA hHA hh hfinite
    · exact localWitness_not_finiteDimensional p A hHA hDA hh hfinite
    · exact localWitness_not_finiteDimensional p A hEA hHA hh hfinite
    · exact localWitness_not_finiteDimensional p A hHA hEA hh hfinite
  refine ⟨hB, hw, ⟨hnecess, ?_⟩, ?_⟩
  · intro hbound
    exact finiteDimensional_of_rational_order_bound_at p A B (le_of_lt hB) hbound
  · intro hfinite
    exact finrank_le_of_rational_order_bound_at p A B (le_of_lt hB) (hnecess hfinite)

theorem tripleWitnessAt_lifts (p : Fin 2 → ℂ) (D E : PlaneDerivation)
    (F G Z : HomogeneousField) (l : Option ℂ)
    (hD : HasLeadingAt p D (F.val.mu + 1) F.val.toDerivation)
    (hE : HasLeadingAt p E (G.val.mu + 1) G.val.toDerivation)
    (hZ : HasLeadingAt p ⁅D, E⁆ (Z.val.mu + 1) Z.val.toDerivation)
    (hw : TripleWitnessAt F G Z l) : TripleLocalWitness p D E := by
  rcases hw with hw | hw | hw | hw | hw | hw
  · exact Or.inl ⟨F, G, l, hD, hE, hw⟩
  · exact Or.inr (Or.inl ⟨G, F, l, hE, hD, hw⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨F, Z, l, hD, hZ, hw⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Z, F, l, hZ, hD, hw⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨G, Z, l, hE, hZ, hw⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Z, G, l, hZ, hE, hw⟩))))

/-- The article's local order test at an arbitrary point, for arbitrary
polynomial derivations in an arbitrary containing Lie subalgebra. -/
theorem polynomialDerivation_local_order_test (p : Fin 2 → ℂ)
    (A : LieSubalgebra ℂ PlaneDerivation) (D E : PlaneDerivation)
    (hDA : D ∈ A) (hEA : E ∈ A)
    (hDorder : 2 ≤ orderAt p D) (hEorder : 2 ≤ orderAt p E)
    (hcomm : ⁅lowestPartAt p D, lowestPartAt p E⁆ ≠ 0) :
    TripleLocalWitness p D E ∨ ∃ B : ℚ, LocalOrderCertificate p A D E B := by
  have hD0 : D ≠ 0 := by
    intro hz
    simp [hz, orderAt, leadingOrder] at hDorder
  have hE0 : E ≠ 0 := by
    intro hz
    simp [hz, orderAt, leadingOrder] at hEorder
  have hDt := hasLeadingAt_order p hD0
  have hEt := hasLeadingAt_order p hE0
  obtain ⟨F, hFm, hF⟩ := exists_homogeneousField_leadingPart
    (HasLeading.ne_zero hDt) hDorder
  obtain ⟨G, hGm, hG⟩ := exists_homogeneousField_leadingPart
    (HasLeading.ne_zero hEt) hEorder
  have hD : HasLeadingAt p D (F.val.mu + 1) F.val.toDerivation := by
    change HasLeading (pointTranslate p D) _ _
    rw [hFm, hF]
    exact hDt
  have hE : HasLeadingAt p E (G.val.mu + 1) G.val.toDerivation := by
    change HasLeading (pointTranslate p E) _ _
    rw [hGm, hG]
    exact hEt
  have hbr : ⁅F.val.toDerivation, G.val.toDerivation⁆ ≠ 0 := by
    rw [hF, hG]
    exact hcomm
  have hn := ChartField.bracket_nonzero_of_commutator_ne_zero
    F.val G.val F.property G.property hbr
  let Z := commutator F G hn
  have hZder : Z.val.toDerivation = ⁅F.val.toDerivation, G.val.toDerivation⁆ :=
    ChartField.toDerivation_bracket F.val G.val Z.val
      F.property G.property Z.property rfl rfl rfl
  have hZ : HasLeadingAt p ⁅D, E⁆ (Z.val.mu + 1) Z.val.toDerivation := by
    rw [hZder]
    have hh := leading_bracket_at hD hE (by omega) (by omega) hbr
    have he : (F.val.mu + 1) + (G.val.mu + 1) - 1 = Z.val.mu + 1 := by
      change _ = F.val.mu + G.val.mu + 1
      omega
    rwa [he] at hh
  rcases local_dichotomy_alternative F G hn with hall | ⟨l, _, hcase⟩
  · exact Or.inl (tripleWitnessAt_lifts p D E F G Z none hD hE hZ (hall none))
  · rcases hcase with hw | hb | hb
    · exact Or.inl (tripleWitnessAt_lifts p D E F G Z l hD hE hZ hw)
    · obtain ⟨B, hB⟩ := hb.2
      exact Or.inr ⟨B, localOrderCertificate_of_highOrderWitnesses p A D E hDA hEA B hB.1
        (degreeBound_highOrderWitnesses p D E F G l B hD hE hB)⟩
    · obtain ⟨B, hB⟩ := hb.2
      exact Or.inr ⟨B, localOrderCertificate_of_highOrderWitnesses p A D E hDA hEA B hB.1
        (degreeBound_highOrderWitnesses p E D G F l B hE hD hB).symm⟩

theorem tripleLocalWitness_not_finiteDimensional (p : Fin 2 → ℂ)
    (A : LieSubalgebra ℂ PlaneDerivation) {D E : PlaneDerivation}
    (hDA : D ∈ A) (hEA : E ∈ A) (hw : TripleLocalWitness p D E) :
    ¬ FiniteDimensional ℂ A := by
  have hZ := A.lie_mem hDA hEA
  rcases hw with hw | hw | hw | hw | hw | hw
  · exact localWitness_not_finiteDimensional p A hDA hEA hw
  · exact localWitness_not_finiteDimensional p A hEA hDA hw
  · exact localWitness_not_finiteDimensional p A hDA hZ hw
  · exact localWitness_not_finiteDimensional p A hZ hDA hw
  · exact localWitness_not_finiteDimensional p A hEA hZ hw
  · exact localWitness_not_finiteDimensional p A hZ hEA hw

end
end Closure.Plane
