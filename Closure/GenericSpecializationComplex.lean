module

public import Closure.GenericSpecialization
public import Closure.PlaneLocalOrder

@[expose] public section

/-!
# The nonabelian generic branch over the complex numbers

The actual polynomial-family specialization is connected to the local
order theorem of Stage 4, giving genuine local witnesses in the original
complex Lie algebra at every point of a nonempty principal open subset.
-/

namespace Closure.Generic

noncomputable section

theorem component_eq_plane (n : ℕ) (D : PolyDer ℂ) :
    component n D = Closure.Plane.taylorComponent n D := by
  apply MvPolynomial.derivation_ext
  intro i
  rw [component_X, Closure.Plane.taylorComponent_X]

theorem pointTranslate_eq_plane (p : Fin 2 → ℂ) (D : PolyDer ℂ) :
    pointTranslate p D = Closure.Plane.pointTranslate p D := by
  apply MvPolynomial.derivation_ext
  intro i
  rw [pointTranslate_X, Closure.Plane.pointTranslate_X]
  rfl

theorem plane_hasLeading_of_generic (p : Fin 2 → ℂ) (D : PolyDer ℂ) (d : ℕ)
    (hbelow : VanishesBelow (pointTranslate p D) d)
    (hne : component d (pointTranslate p D) ≠ 0) :
    Closure.Plane.HasLeadingAt p D d (component d (pointTranslate p D)) := by
  unfold Closure.Plane.HasLeadingAt Closure.Plane.HasLeading
  rw [← pointTranslate_eq_plane]
  refine ⟨?_, ?_, hne⟩
  · intro n hn
    rw [← component_eq_plane]
    exact hbelow n hn
  · rw [← component_eq_plane]

theorem plane_lowestPart_of_generic (p : Fin 2 → ℂ) (D : PolyDer ℂ) (d : ℕ)
    (hbelow : VanishesBelow (pointTranslate p D) d)
    (hne : component d (pointTranslate p D) ≠ 0) :
    Closure.Plane.lowestPartAt p D = component d (pointTranslate p D) := by
  have hlead := plane_hasLeading_of_generic p D d hbelow hne
  have hord := hlead.order_eq
  change Closure.Plane.taylorComponent (Closure.Plane.orderAt p D)
    (Closure.Plane.pointTranslate p D) = _
  rw [hord, ← pointTranslate_eq_plane, ← component_eq_plane]

theorem NoncommutingHighJetsAt.plane_pair
    {A : LieSubalgebra ℂ (PolyDer ℂ)} {p : Fin 2 → ℂ}
    (h : NoncommutingHighJetsAt A p) :
    ∃ D ∈ A, ∃ E ∈ A,
      2 ≤ Closure.Plane.orderAt p D ∧ 2 ≤ Closure.Plane.orderAt p E ∧
      ⁅Closure.Plane.lowestPartAt p D, Closure.Plane.lowestPartAt p E⁆ ≠ 0 := by
  obtain ⟨D, hD, E, hE, d, e, hd, he, hDl, hEl, hbr⟩ := h
  have hDn : component d (pointTranslate p D) ≠ 0 := by
    intro hz
    apply hbr
    apply Derivation.ext
    intro f
    simp [Derivation.commutator_apply, hz]
  have hEn : component e (pointTranslate p E) ≠ 0 := by
    intro hz
    apply hbr
    apply Derivation.ext
    intro f
    simp [Derivation.commutator_apply, hz]
  refine ⟨D, hD, E, hE, ?_, ?_, ?_⟩
  · rw [(plane_hasLeading_of_generic p D d hDl hDn).order_eq]
    exact hd
  · rw [(plane_hasLeading_of_generic p E e hEl hEn).order_eq]
    exact he
  · rw [plane_lowestPart_of_generic p D d hDl hDn,
      plane_lowestPart_of_generic p E e hEl hEn]
    exact hbr

theorem local_witness_of_noncommuting_high_jets
    (A : LieSubalgebra ℂ (PolyDer ℂ)) (hA : ¬ FiniteDimensional ℂ A)
    (p : Fin 2 → ℂ) (h : NoncommutingHighJetsAt A p) :
    ∃ D ∈ A, ∃ E ∈ A, Closure.Plane.LocalWitness p D E := by
  obtain ⟨D, hD, E, hE, hd, he, hbr⟩ := h.plane_pair
  rcases Closure.Plane.polynomialDerivation_local_order_test p A D E hD hE hd he hbr with
    hw | ⟨B, hB⟩
  · have hZ := A.lie_mem hD hE
    rcases hw with hw | hw | hw | hw | hw | hw
    · exact ⟨D, hD, E, hE, hw⟩
    · exact ⟨E, hE, D, hD, hw⟩
    · exact ⟨D, hD, ⁅D,E⁆, hZ, hw⟩
    · exact ⟨⁅D,E⁆, hZ, D, hD, hw⟩
    · exact ⟨E, hE, ⁅D,E⁆, hZ, hw⟩
    · exact ⟨⁅D,E⁆, hZ, E, hE, hw⟩
  · have hbad : ¬ (∀ H ∈ A, H ≠ 0 → (Closure.Plane.orderAt p H : ℚ) ≤ B+1) :=
      fun hh => hA (hB.finite_iff.mpr hh)
    push Not at hbad
    obtain ⟨H, hHA, hH, hhigh⟩ := hbad
    rcases hB.high_order_witness H hH hhigh with hw | hw | hw | hw
    · exact ⟨D, hD, H, hHA, hw⟩
    · exact ⟨H, hHA, D, hD, hw⟩
    · exact ⟨E, hE, H, hHA, hw⟩
    · exact ⟨H, hHA, E, hE, hw⟩

/-- The nonabelian branch of the generic-direction theorem: a nonempty
polynomial nonvanishing set of ordinary points carries actual local witnesses. -/
theorem nonabelian_generic_local_witnesses
    (A : LieSubalgebra ℂ (PolyDer ℂ)) (hA : ¬ FiniteDimensional ℂ A)
    (hna : ¬ HigherAbelian (genericAlgebra A)) :
    ∃ f : Poly ℂ, f ≠ 0 ∧
      (∃ p : Fin 2 → ℂ, MvPolynomial.eval p f ≠ 0) ∧
      ∀ p : Fin 2 → ℂ, MvPolynomial.eval p f ≠ 0 →
        ∃ D ∈ A, ∃ E ∈ A, Closure.Plane.LocalWitness p D E := by
  obtain ⟨f, hf, hs⟩ := nonabelian_generic_specializes A hna
  refine ⟨f, hf, nonzero_polynomial_has_point hf, ?_⟩
  intro p hp
  exact local_witness_of_noncommuting_high_jets A hA p (hs p hp)

end
end Closure.Generic
