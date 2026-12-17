module

public import Closure.PlanarRationalLocalExistence
public import Mathlib.FieldTheory.Minpoly.Field

@[expose] public section

/-! # Algebraic projective directions suffice on the C1 structural branch

The local dichotomy selects either the line at infinity or a tangency line
of one of the two rational Taylor heads. Its finite direction is therefore
algebraic over the rationals. This module retains that information through
both the immediate-witness and the high-order branches.
-/
namespace Closure.PlanarC1AlgebraicExistence
open Closure.Generic
open Closure.Plane
open Closure.Plane.HomogeneousField
open Closure.Plane.C1 (complexField complexPoint RawLeading)
open Closure.PlanarPolynomial (FieldData)
open Polynomial
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option Elab.async false

def AlgebraicLine : Option ℂ → Prop
  | none => True
  | some z => IsAlgebraic ℚ z

def RationalChart (F : HomogeneousField) : Prop :=
  ∃ p q : Polynomial ℚ,
    F.val.p = p.map (algebraMap ℚ ℂ) ∧ F.val.q = q.map (algebraMap ℚ ℂ)

def rationalDehom : Generic.Poly ℚ →ₐ[ℚ] Polynomial ℚ := MvPolynomial.aeval ![X, 1]

theorem dehom_map (p : Generic.Poly ℚ) :
    dehom (MvPolynomial.map (algebraMap ℚ ℂ) p) =
      (rationalDehom p).map (algebraMap ℚ ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [rationalDehom]
  | add f g hf hg => simp [hf, hg]
  | mul_X f j hf =>
    simp only [map_mul, hf]
    fin_cases j <;> simp [rationalDehom]

theorem rationalChart_of_derivation (F : HomogeneousField) (H : PolyDer ℚ)
    (h : F.val.toDerivation = complexField H) : RationalChart F := by
  refine ⟨rationalDehom (H (MvPolynomial.X 0)),
    rationalDehom (H (MvPolynomial.X 1)), ?_, ?_⟩
  · rw [← ChartField.dehom_toDerivation_X0 F.val F.property, h]
    simpa only [complexField, Generic.coefficientMap_X] using
      (dehom_map (H (MvPolynomial.X 0)))
  · rw [← ChartField.dehom_toDerivation_X1 F.val F.property, h]
    simpa only [complexField, Generic.coefficientMap_X] using
      (dehom_map (H (MvPolynomial.X 1)))

theorem rationalChart_of_leading (p : Fin 2 → ℚ) (D : PolyDer ℚ)
    (F : HomogeneousField)
    (h : HasLeadingAt (complexPoint p) (complexField D)
      (F.val.mu+1) F.val.toDerivation) : RationalChart F := by
  apply rationalChart_of_derivation F (component (F.val.mu+1) (Generic.pointTranslate p D))
  rw [Closure.Plane.C1.complexField_component, Closure.Plane.C1.complexField_translate]
  exact h.2.1.symm

theorem tangencyLine_algebraic (F : HomogeneousField) (hF : RationalChart F)
    (l : Option ℂ) (hl : TangencyLine F l) : AlgebraicLine l := by
  cases l with
  | none => trivial
  | some z =>
    obtain ⟨p,q,hp,hq⟩ := hF
    let r : Polynomial ℚ := p - X*q
    have hr : r.map (algebraMap ℚ ℂ) = F.val.tangency := by
      simp [r, ChartField.tangency, ChartField.second, hp, hq]
    have hr0 : r ≠ 0 := by
      intro h
      apply hl.1
      rw [← hr,h,Polynomial.map_zero]
    have hz : F.val.tangency.eval z = 0 :=
      (Polynomial.rootMultiplicity_pos hl.1).mp hl.2
    refine ⟨r,hr0,?_⟩
    rw [← hr,Polynomial.eval_map] at hz
    exact hz

/-- A local witness retaining the algebraicity of its projective direction. -/
def AlgebraicLocalWitness (p : Fin 2 → ℚ) (D E : PolyDer ℚ) : Prop :=
  ∃ F G : HomogeneousField, ∃ l : Option ℂ,
    HasLeadingAt (complexPoint p) (complexField D) (F.val.mu+1) F.val.toDerivation ∧
    HasLeadingAt (complexPoint p) (complexField E) (G.val.mu+1) G.val.toDerivation ∧
    WitnessAt F G l ∧ AlgebraicLine l

theorem AlgebraicLocalWitness.toLocalWitness {p : Fin 2 → ℚ} {D E : PolyDer ℚ}
    (h : AlgebraicLocalWitness p D E) :
    LocalWitness (complexPoint p) (complexField D) (complexField E) := by
  obtain ⟨F,G,l,hD,hE,hw,hl⟩ := h
  exact ⟨F,G,l,hD,hE,hw⟩

theorem AlgebraicLocalWitness.rational_charts {p : Fin 2 → ℚ} {D E : PolyDer ℚ}
    (h : AlgebraicLocalWitness p D E) :
    ∃ F G : HomogeneousField, ∃ l : Option ℂ,
      RationalChart F ∧ RationalChart G ∧
      HasLeadingAt (complexPoint p) (complexField D) (F.val.mu+1) F.val.toDerivation ∧
      HasLeadingAt (complexPoint p) (complexField E) (G.val.mu+1) G.val.toDerivation ∧
      WitnessAt F G l ∧ AlgebraicLine l := by
  obtain ⟨F,G,l,hD,hE,hw,hl⟩ := h
  exact ⟨F,G,l,rationalChart_of_leading p D F hD,
    rationalChart_of_leading p E G hE,hD,hE,hw,hl⟩

def AlgebraicTripleWitness (p : Fin 2 → ℚ) (D E : PolyDer ℚ) : Prop :=
  AlgebraicLocalWitness p D E ∨ AlgebraicLocalWitness p E D ∨
  AlgebraicLocalWitness p D ⁅D,E⁆ ∨ AlgebraicLocalWitness p ⁅D,E⁆ D ∨
  AlgebraicLocalWitness p E ⁅D,E⁆ ∨ AlgebraicLocalWitness p ⁅D,E⁆ E

def AlgebraicHighOrderWitnesses (p : Fin 2 → ℚ) (D E : PolyDer ℚ) (B : ℚ) : Prop :=
  ∀ H : PolyDer ℚ, H ≠ 0 → B+1 < (orderAt (complexPoint p) (complexField H) : ℚ) →
    AlgebraicLocalWitness p D H ∨ AlgebraicLocalWitness p H D ∨
    AlgebraicLocalWitness p E H ∨ AlgebraicLocalWitness p H E

theorem AlgebraicHighOrderWitnesses.symm {p : Fin 2 → ℚ} {D E : PolyDer ℚ} {B : ℚ}
    (h : AlgebraicHighOrderWitnesses p D E B) : AlgebraicHighOrderWitnesses p E D B := by
  intro H hH hhigh
  rcases h H hH hhigh with hw | hw | hw | hw
  · exact Or.inr (Or.inr (Or.inl hw))
  · exact Or.inr (Or.inr (Or.inr hw))
  · exact Or.inl hw
  · exact Or.inr (Or.inl hw)

theorem degreeBound_algebraic_highOrderWitnesses (p : Fin 2 → ℚ) (D E : PolyDer ℚ)
    (F G : HomogeneousField) (l : Option ℂ) (B : ℚ)
    (hD : HasLeadingAt (complexPoint p) (complexField D) (F.val.mu+1) F.val.toDerivation)
    (hE : HasLeadingAt (complexPoint p) (complexField E) (G.val.mu+1) G.val.toDerivation)
    (hl : AlgebraicLine l) (hB : DegreeBoundAt F G l B) :
    AlgebraicHighOrderWitnesses p D E B := by
  intro H hH hhigh
  have hHc : complexField H ≠ 0 := by
    intro hz
    exact hH (Closure.Plane.C1.complexField_injective (by simpa using hz))
  have horder : 2 ≤ orderAt (complexPoint p) (complexField H) := by
    have hh : (1 : ℚ) < (orderAt (complexPoint p) (complexField H) : ℚ) := by
      linarith [hB.1]
    have hh' : 1 < orderAt (complexPoint p) (complexField H) := by exact_mod_cast hh
    omega
  have hHt : Plane.pointTranslate (complexPoint p) (complexField H) ≠ 0 :=
    HasLeading.ne_zero (hasLeadingAt_order (complexPoint p) hHc)
  obtain ⟨K,hKm,hK⟩ := exists_homogeneousField_leadingPart hHt horder
  have hHL : HasLeadingAt (complexPoint p) (complexField H)
      (K.val.mu+1) K.val.toDerivation := by
    change HasLeading (Plane.pointTranslate (complexPoint p) (complexField H)) _ _
    rw [hKm,hK]
    exact hasLeading_order hHt
  have hmu : B < (K.val.mu : ℚ) := by
    have he : (K.val.mu : ℚ)+1 = (orderAt (complexPoint p) (complexField H) : ℚ) := by
      exact_mod_cast hKm
    linarith
  rcases hB.2.2.2 K hmu with hw | hw | hw | hw
  · exact Or.inl ⟨F,K,l,hD,hHL,hw,hl⟩
  · exact Or.inr (Or.inl ⟨K,F,l,hHL,hD,hw,hl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨G,K,l,hE,hHL,hw,hl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨K,G,l,hHL,hE,hw,hl⟩))

theorem algebraic_triple_lifts (p : Fin 2 → ℚ) (D E : PolyDer ℚ)
    (F G Z : HomogeneousField) (l : Option ℂ)
    (hD : HasLeadingAt (complexPoint p) (complexField D) (F.val.mu+1) F.val.toDerivation)
    (hE : HasLeadingAt (complexPoint p) (complexField E) (G.val.mu+1) G.val.toDerivation)
    (hZ : HasLeadingAt (complexPoint p) (complexField ⁅D,E⁆) (Z.val.mu+1) Z.val.toDerivation)
    (hl : AlgebraicLine l) (hw : TripleWitnessAt F G Z l) :
    AlgebraicTripleWitness p D E := by
  rcases hw with hw | hw | hw | hw | hw | hw
  · exact Or.inl ⟨F,G,l,hD,hE,hw,hl⟩
  · exact Or.inr (Or.inl ⟨G,F,l,hE,hD,hw,hl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨F,Z,l,hD,hZ,hw,hl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Z,F,l,hZ,hD,hw,hl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨G,Z,l,hE,hZ,hw,hl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Z,G,l,hZ,hE,hw,hl⟩))))

/-- The complete local order alternative, with an algebraic projective
line retained on every witness branch. -/
theorem algebraic_local_order_alternative (p : Fin 2 → ℚ) (D E : PolyDer ℚ)
    (hDorder : 2 ≤ orderAt (complexPoint p) (complexField D))
    (hEorder : 2 ≤ orderAt (complexPoint p) (complexField E))
    (hcomm : ⁅lowestPartAt (complexPoint p) (complexField D),
      lowestPartAt (complexPoint p) (complexField E)⁆ ≠ 0) :
    AlgebraicTripleWitness p D E ∨ ∃ B : ℚ, 0 < B ∧ AlgebraicHighOrderWitnesses p D E B := by
  have hD0 : complexField D ≠ 0 := by
    intro hz
    simp [hz,orderAt,leadingOrder] at hDorder
  have hE0 : complexField E ≠ 0 := by
    intro hz
    simp [hz,orderAt,leadingOrder] at hEorder
  have hDt := hasLeadingAt_order (complexPoint p) hD0
  have hEt := hasLeadingAt_order (complexPoint p) hE0
  obtain ⟨F,hFm,hF⟩ := exists_homogeneousField_leadingPart
    (HasLeading.ne_zero hDt) hDorder
  obtain ⟨G,hGm,hG⟩ := exists_homogeneousField_leadingPart
    (HasLeading.ne_zero hEt) hEorder
  have hD : HasLeadingAt (complexPoint p) (complexField D) (F.val.mu+1) F.val.toDerivation := by
    change HasLeading (Plane.pointTranslate (complexPoint p) (complexField D)) _ _
    rw [hFm,hF]
    exact hDt
  have hE : HasLeadingAt (complexPoint p) (complexField E) (G.val.mu+1) G.val.toDerivation := by
    change HasLeading (Plane.pointTranslate (complexPoint p) (complexField E)) _ _
    rw [hGm,hG]
    exact hEt
  have hFr := rationalChart_of_leading p D F hD
  have hGr := rationalChart_of_leading p E G hE
  have hbr : ⁅F.val.toDerivation,G.val.toDerivation⁆ ≠ 0 := by
    rw [hF,hG]
    exact hcomm
  have hn := ChartField.bracket_nonzero_of_commutator_ne_zero F.val G.val F.property G.property hbr
  let Z := commutator F G hn
  have hZder : Z.val.toDerivation = ⁅F.val.toDerivation,G.val.toDerivation⁆ :=
    ChartField.toDerivation_bracket F.val G.val Z.val F.property G.property Z.property rfl rfl rfl
  have hmap : complexField ⁅D,E⁆ = ⁅complexField D,complexField E⁆ :=
    Generic.coefficientMap_lie (algebraMap ℚ ℂ) D E
  have hZ : HasLeadingAt (complexPoint p) (complexField ⁅D,E⁆)
      (Z.val.mu+1) Z.val.toDerivation := by
    rw [hmap,hZder]
    have hh := leading_bracket_at hD hE (by omega) (by omega) hbr
    have he : (F.val.mu+1)+(G.val.mu+1)-1 = Z.val.mu+1 := by
      change _ = F.val.mu+G.val.mu+1
      omega
    rwa [he] at hh
  rcases local_dichotomy_alternative F G hn with hall | ⟨l,hline,hcase⟩
  · exact Or.inl (algebraic_triple_lifts p D E F G Z none hD hE hZ trivial (hall none))
  · have hl : AlgebraicLine l := hline.elim
      (tangencyLine_algebraic F hFr l) (tangencyLine_algebraic G hGr l)
    rcases hcase with hw | hb | hb
    · exact Or.inl (algebraic_triple_lifts p D E F G Z l hD hE hZ hl hw)
    · obtain ⟨B,hB⟩ := hb.2
      exact Or.inr ⟨B,hB.1,degreeBound_algebraic_highOrderWitnesses p D E F G l B hD hE hl hB⟩
    · obtain ⟨B,hB⟩ := hb.2
      exact Or.inr ⟨B,hB.1,
        (degreeBound_algebraic_highOrderWitnesses p E D G F l B hE hD hl hB).symm⟩

/-- The rational high-jet argument produces an actual pair with an algebraic
projective witness, including when a high-order auxiliary field is needed. -/
theorem algebraic_pair_of_noncommuting (A : LieSubalgebra ℚ (PolyDer ℚ))
    (hinf : ¬ FiniteDimensional ℚ A) (p : Fin 2 → ℚ)
    (h : NoncommutingHighJetsAt A p) :
    ∃ D ∈ A, ∃ E ∈ A, AlgebraicLocalWitness p D E := by
  obtain ⟨D,hD,E,hE,d,e,hd,he,hDl,hEl,hbr⟩ := h
  have hDn : component d (Generic.pointTranslate p D) ≠ 0 := by
    intro hz
    apply hbr
    rw [hz]
    ext f
    simp [Derivation.commutator_apply]
  have hEn : component e (Generic.pointTranslate p E) ≠ 0 := by
    intro hz
    apply hbr
    rw [hz]
    ext f
    simp [Derivation.commutator_apply]
  have hDlead : RawLeading p D (component d (Generic.pointTranslate p D)) d :=
    ⟨hDl,rfl,hDn⟩
  have hElead : RawLeading p E (component e (Generic.pointTranslate p E)) e :=
    ⟨hEl,rfl,hEn⟩
  have hdo : 2 ≤ Closure.Plane.orderAt (complexPoint p) (complexField D) := by
    rw [hDlead.toComplex.order_eq]; exact hd
  have heo : 2 ≤ Closure.Plane.orderAt (complexPoint p) (complexField E) := by
    rw [hElead.toComplex.order_eq]; exact he
  have hDlow : Closure.Plane.lowestPartAt (complexPoint p) (complexField D) =
      complexField (component d (Generic.pointTranslate p D)) := by
    change Closure.Plane.taylorComponent
      (Closure.Plane.orderAt (complexPoint p) (complexField D))
      (Closure.Plane.pointTranslate (complexPoint p) (complexField D)) = _
    rw [hDlead.toComplex.order_eq]
    exact hDlead.toComplex.2.1
  have hElow : Closure.Plane.lowestPartAt (complexPoint p) (complexField E) =
      complexField (component e (Generic.pointTranslate p E)) := by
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
  rcases algebraic_local_order_alternative p D E hdo heo hcb with hw | ⟨B,hBpos,hB⟩
  · have hZ := A.lie_mem hD hE
    rcases hw with hw | hw | hw | hw | hw | hw
    · exact ⟨D,hD,E,hE,hw⟩
    · exact ⟨E,hE,D,hD,hw⟩
    · exact ⟨D,hD,⁅D,E⁆,hZ,hw⟩
    · exact ⟨⁅D,E⁆,hZ,D,hD,hw⟩
    · exact ⟨E,hE,⁅D,E⁆,hZ,hw⟩
    · exact ⟨⁅D,E⁆,hZ,E,hE,hw⟩
  · obtain ⟨H,hH,hn,hh⟩ :=
      PlanarRationalLocalExistence.rational_high_order A hinf p (Nat.floor B+1)
    have hhigh : B+1 < (orderAt (complexPoint p) (complexField H) : ℚ) := by
      apply lt_of_not_ge
      intro hle
      exact (not_le_of_gt hh) ((Plane.rational_order_bound_iff B hBpos.le _).mp hle)
    rcases hB H hn hhigh with hw | hw | hw | hw
    · exact ⟨D,hD,H,hH,hw⟩
    · exact ⟨H,hH,D,hD,hw⟩
    · exact ⟨E,hE,H,hH,hw⟩
    · exact ⟨H,hH,E,hE,hw⟩

/-- Structural C1 coverage uses rational point/source fields and an algebraic
projective direction. No unrestricted complex choice is needed by the checker. -/
theorem algebraic_pair_of_nonabelian_generic (ds : List FieldData)
    (hinf : ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds))
    (hna : ¬ HigherAbelian (genericAlgebra (PlanarPolynomialClosure.generated ds))) :
    ∃ (p : Fin 2 → ℚ) (D E : PolyDer ℚ),
      D ∈ PlanarPolynomialClosure.generated ds ∧
      E ∈ PlanarPolynomialClosure.generated ds ∧ AlgebraicLocalWitness p D E := by
  obtain ⟨f,hf,hs⟩ := nonabelian_generic_specializes (PlanarPolynomialClosure.generated ds) hna
  obtain ⟨p,hp⟩ := nonzero_polynomial_has_point hf
  obtain ⟨D,hD,E,hE,hw⟩ := algebraic_pair_of_noncommuting _ hinf p (hs p hp)
  exact ⟨p,D,E,hD,hE,hw⟩

theorem AlgebraicLocalWitness.nonzero {p : Fin 2 → ℚ} {D E : PolyDer ℚ}
    (h : AlgebraicLocalWitness p D E) : D ≠ 0 ∧ E ≠ 0 := by
  obtain ⟨F,G,l,hD,hE,hw,hl⟩ := h
  constructor
  · intro hz
    exact hD.ne_zero (by simp [hz])
  · intro hz
    exact hE.ne_zero (by simp [hz])

end
end Closure.PlanarC1AlgebraicExistence
