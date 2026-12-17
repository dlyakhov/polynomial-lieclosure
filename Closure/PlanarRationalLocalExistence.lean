module

public import Closure.PlanarGenericCertificateAlternative
public import Closure.PlaneC1RationalTaylorBridge

@[expose] public section

/-! Stage38C: on the nonabelian structural branch, the two actual fields
and the base point can be chosen rational. The projective line in the
local witness is still complex; its effective algebraic encoding is a
separate obligation. -/
namespace Closure.PlanarRationalLocalExistence
open Closure.Generic
open Closure.Plane.C1 (complexField complexPoint RawLeading)
open Closure.PlanarPolynomial (FieldData)
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The high-jet lift is rational: no descent of an arbitrary complex
linear combination is required. -/
theorem rational_high_order (A : LieSubalgebra ℚ (PolyDer ℚ))
    (hinf : ¬ FiniteDimensional ℚ A) (p : Fin 2 → ℚ) (N : ℕ) :
    ∃ H : PolyDer ℚ, H ∈ A ∧ H ≠ 0 ∧
      N < Closure.Plane.orderAt (complexPoint p) (complexField H) := by
  classical
  let T := translatedAlgebra p A
  have ht : ¬ FiniteDimensional ℚ T := fun h =>
    hinf ((translatedAlgebra_finiteDimensional_iff p A).mp h)
  have hex : ∃ D : PolyDer ℚ, D ∈ T ∧ planeJet N D = 0 ∧ D ≠ 0 := by
    by_contra h
    push Not at h
    apply ht
    exact finiteDimensional_of_jet_detects N T.toSubmodule h
  obtain ⟨D,hD,hjet,hn⟩ := hex
  change ∃ H ∈ A, pointTranslate p H = D at hD
  obtain ⟨H,hH,hEq⟩ := hD
  have hH0 : H ≠ 0 := by
    intro hz
    apply hn
    rw [← hEq,hz,map_zero]
  obtain ⟨d,hbelow,hhead⟩ := exists_first_component hn
  have hd : N < d := by
    by_contra h
    exact hhead ((planeJet_zero_iff_components N D).mp hjet d (by omega))
  have hraw : RawLeading p H (component d D) d := by
    rw [← hEq] at hbelow hhead ⊢
    exact ⟨hbelow,rfl,hhead⟩
  exact ⟨H,hH,hH0,by rw [hraw.toComplex.order_eq]; exact hd⟩

/-- The noncommuting high jets can be kept attached to rational source
fields throughout the local dichotomy, including the bounded branch. -/
theorem rational_pair_of_noncommuting (A : LieSubalgebra ℚ (PolyDer ℚ))
    (hinf : ¬ FiniteDimensional ℚ A) (p : Fin 2 → ℚ)
    (h : NoncommutingHighJetsAt A p) :
    ∃ D ∈ A, ∃ E ∈ A, Closure.Plane.LocalWitness
      (complexPoint p) (complexField D) (complexField E) := by
  obtain ⟨D,hD,E,hE,d,e,hd,he,hDl,hEl,hbr⟩ := h
  have hDn : component d (pointTranslate p D) ≠ 0 := by
    intro hz
    apply hbr
    rw [hz]
    ext f
    simp [Derivation.commutator_apply]
  have hEn : component e (pointTranslate p E) ≠ 0 := by
    intro hz
    apply hbr
    rw [hz]
    ext f
    simp [Derivation.commutator_apply]
  have hDlead : RawLeading p D (component d (pointTranslate p D)) d :=
    ⟨hDl,rfl,hDn⟩
  have hElead : RawLeading p E (component e (pointTranslate p E)) e :=
    ⟨hEl,rfl,hEn⟩
  have hdo : 2 ≤ Closure.Plane.orderAt (complexPoint p) (complexField D) := by
    rw [hDlead.toComplex.order_eq]; exact hd
  have heo : 2 ≤ Closure.Plane.orderAt (complexPoint p) (complexField E) := by
    rw [hElead.toComplex.order_eq]; exact he
  have hDlow : Closure.Plane.lowestPartAt (complexPoint p) (complexField D) =
      complexField (component d (pointTranslate p D)) := by
    change Closure.Plane.taylorComponent
      (Closure.Plane.orderAt (complexPoint p) (complexField D))
      (Closure.Plane.pointTranslate (complexPoint p) (complexField D)) = _
    rw [hDlead.toComplex.order_eq]
    exact hDlead.toComplex.2.1
  have hElow : Closure.Plane.lowestPartAt (complexPoint p) (complexField E) =
      complexField (component e (pointTranslate p E)) := by
    change Closure.Plane.taylorComponent
      (Closure.Plane.orderAt (complexPoint p) (complexField E))
      (Closure.Plane.pointTranslate (complexPoint p) (complexField E)) = _
    rw [hElead.toComplex.order_eq]
    exact hElead.toComplex.2.1
  have hmap (U W : PolyDer ℚ) : complexField ⁅U,W⁆ = ⁅complexField U,complexField W⁆ := by
    exact coefficientMap_lie (algebraMap ℚ ℂ) U W
  have hcb : ⁅Closure.Plane.lowestPartAt (complexPoint p) (complexField D),
      Closure.Plane.lowestPartAt (complexPoint p) (complexField E)⁆ ≠ 0 := by
    rw [hDlow,hElow,← hmap]
    intro hz
    exact hbr (Closure.Plane.C1.complexField_injective (by simpa using hz))
  have hdA : complexField D ∈ baseAlgebra (K := ℂ) A :=
    changeCoefficients_mem_baseAlgebra A hD
  have heA : complexField E ∈ baseAlgebra (K := ℂ) A :=
    changeCoefficients_mem_baseAlgebra A hE
  rcases Closure.Plane.polynomialDerivation_local_order_test
      (complexPoint p) (baseAlgebra (K := ℂ) A) (complexField D) (complexField E)
      hdA heA hdo heo hcb with hw | ⟨B,hB⟩
  · have hZ := A.lie_mem hD hE
    rcases hw with hw | hw | hw | hw | hw | hw
    · exact ⟨D,hD,E,hE,hw⟩
    · exact ⟨E,hE,D,hD,hw⟩
    · exact ⟨D,hD,⁅D,E⁆,hZ,by simpa only [hmap] using hw⟩
    · exact ⟨⁅D,E⁆,hZ,D,hD,by simpa only [hmap] using hw⟩
    · exact ⟨E,hE,⁅D,E⁆,hZ,by simpa only [hmap] using hw⟩
    · exact ⟨⁅D,E⁆,hZ,E,hE,by simpa only [hmap] using hw⟩
  · obtain ⟨H,hH,hn,hh⟩ := rational_high_order A hinf p (Nat.floor B+1)
    have hhigh : B+1 < (Closure.Plane.orderAt (complexPoint p) (complexField H) : ℚ) := by
      apply lt_of_not_ge
      intro hle
      exact (not_le_of_gt hh) ((Closure.Plane.rational_order_bound_iff B hB.bound_pos.le _).mp hle)
    have hne : complexField H ≠ 0 := by
      intro hz
      exact hn (Closure.Plane.C1.complexField_injective (by simpa using hz))
    rcases hB.high_order_witness (complexField H) hne hhigh with hw | hw | hw | hw
    · exact ⟨D,hD,H,hH,hw⟩
    · exact ⟨H,hH,D,hD,hw⟩
    · exact ⟨E,hE,H,hH,hw⟩
    · exact ⟨H,hH,E,hE,hw⟩

/-- Rational points and rational actual fields suffice for this structural
branch, which is the branch needed by the global completeness theorem. -/
theorem rational_pair_of_nonabelian_generic (ds : List FieldData)
    (hinf : ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds))
    (hna : ¬ HigherAbelian (genericAlgebra (PlanarPolynomialClosure.generated ds))) :
    ∃ (p : Fin 2 → ℚ) (D E : PolyDer ℚ),
      D ∈ PlanarPolynomialClosure.generated ds ∧
      E ∈ PlanarPolynomialClosure.generated ds ∧
      Closure.Plane.LocalWitness (complexPoint p) (complexField D) (complexField E) := by
  obtain ⟨f,hf,hs⟩ := nonabelian_generic_specializes (PlanarPolynomialClosure.generated ds) hna
  obtain ⟨p,hp⟩ := nonzero_polynomial_has_point hf
  obtain ⟨D,hD,E,hE,hw⟩ := rational_pair_of_noncommuting _ hinf p (hs p hp)
  exact ⟨p,D,E,hD,hE,hw⟩

end
end Closure.PlanarRationalLocalExistence
