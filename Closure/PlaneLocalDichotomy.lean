module

public import Closure.PlaneChartDegree
public import Closure.PlaneChartChange
public import Closure.PlaneChartSwap
public import Closure.PlaneMultiplicity
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-!
# The local dichotomy for concrete homogeneous planar polynomial fields

A homogeneous degree-(mu+1) field is represented by its two polynomials
in the chart t=y/z, each of degree at most mu+1. Both projective charts,
the Lie bracket and the tangency multiplicities are computed from these
coefficients. The final theorem has no abstract symbol-law assumptions.
-/

namespace Closure.Plane

open Polynomial

noncomputable section

abbrev HomogeneousField := { F : ChartField // F.PolynomialChart }

namespace HomogeneousField

def chartAt (F : HomogeneousField) : Option ℂ → ChartField
  | none => F.val.swap
  | some a => F.val.translate a

@[simp] theorem chartAt_mu (F : HomogeneousField) (l : Option ℂ) :
    (chartAt F l).mu = F.val.mu := by cases l <;> rfl

@[simp] theorem chartAt_symbol_mu (F : HomogeneousField) (l : Option ℂ) :
    (chartAt F l).symbol.mu = F.val.mu := by cases l <;> rfl

def PurelyRadial (F : HomogeneousField) : Prop := F.val.tangency = 0

/-- Multiplicity of the nonzero tangency form. Its value on the zero form
is immaterial: all uses of the multiplicity theorem assume nonzero form. -/
def multiplicity (F : HomogeneousField) : Option ℂ → ℕ
  | none => F.val.mu + 2 - F.val.tangency.natDegree
  | some a => F.val.tangency.rootMultiplicity a

def TangencyLine (F : HomogeneousField) (l : Option ℂ) : Prop :=
  F.val.tangency ≠ 0 ∧ 0 < multiplicity F l

def WitnessAt (F G : HomogeneousField) (l : Option ℂ) : Prop :=
  Symbol.Witness (chartAt F l).symbol (chartAt G l).symbol

def TripleWitnessAt (F G Z : HomogeneousField) (l : Option ℂ) : Prop :=
  WitnessAt F G l ∨ WitnessAt G F l ∨ WitnessAt F Z l ∨
    WitnessAt Z F l ∨ WitnessAt G Z l ∨ WitnessAt Z G l

def BoundedPairAt (F G : HomogeneousField) (l : Option ℂ) : Prop :=
  Symbol.BoundedPair (chartAt F l).symbol (chartAt G l).symbol

def DegreeBoundAt (F G : HomogeneousField) (l : Option ℂ) (N : ℚ) : Prop :=
  0 < N ∧ (F.val.mu : ℚ) ≤ N ∧ (G.val.mu : ℚ) ≤ N ∧
    ∀ H : HomogeneousField, N < (H.val.mu : ℚ) →
      WitnessAt F H l ∨ WitnessAt H F l ∨ WitnessAt G H l ∨ WitnessAt H G l

def BoundedAlternativeAt (F G : HomogeneousField) (l : Option ℂ) : Prop :=
  BoundedPairAt F G l ∧ ∃ N : ℚ, DegreeBoundAt F G l N

/-- The actual nonzero polynomial commutator, including its degree bounds. -/
def commutator (F G : HomogeneousField)
    (hn : ChartField.bracketP F.val G.val ≠ 0 ∨
      ChartField.bracketQ F.val G.val ≠ 0) : HomogeneousField :=
  ⟨{ mu := F.val.mu + G.val.mu
     mu_pos := by have := F.val.mu_pos; omega
     p := ChartField.bracketP F.val G.val
     q := ChartField.bracketQ F.val G.val
     ne_zero := hn },
   ChartField.bracket_degree F.val G.val F.property G.property⟩

@[simp] theorem commutator_mu (F G : HomogeneousField)
    (hn : ChartField.bracketP F.val G.val ≠ 0 ∨
      ChartField.bracketQ F.val G.val ≠ 0) :
    (commutator F G hn).val.mu = F.val.mu + G.val.mu := rfl

def tangencyForm (F : HomogeneousField) (h : F.val.tangency ≠ 0) :
    BinaryFormData ℂ where
  degree := F.val.mu + 2
  affine := F.val.tangency
  affine_ne_zero := h
  degree_le := ChartField.tangency_degree_le F.val F.property

theorem tangencyForm_multiplicity (F : HomogeneousField)
    (h : F.val.tangency ≠ 0) (l : Option ℂ) :
    (tangencyForm F h).multiplicity l = multiplicity F l := by
  cases l with
  | none => exact BinaryFormData.multiplicity_none (tangencyForm F h)
  | some a => exact BinaryFormData.multiplicity_some (tangencyForm F h) a

theorem chartAt_tangency_zero (F : HomogeneousField) (l : Option ℂ)
    (h : PurelyRadial F) : (chartAt F l).tangency = 0 := by
  change F.val.tangency = 0 at h
  cases l with
  | none =>
      change F.val.swap.tangency = 0
      rw [ChartField.swap_tangency F.val F.property.1 F.property.2, h]
      simp
  | some a =>
      change (F.val.translate a).tangency = 0
      rw [ChartField.translate_tangency, h]
      simp

theorem multiplicity_eq_symbol_weight (F : HomogeneousField) (l : Option ℂ)
    (h0 : F.val.tangency ≠ 0)
    (h : Symbol.Nonradial (chartAt F l).symbol) :
    (multiplicity F l : ℤ) = (chartAt F l).symbol.w + 1 := by
  have hh := (chartAt F l).tangency_multiplicity h
  cases l with
  | none =>
      change (F.val.swap.tangency.rootMultiplicity 0 : ℤ) =
        F.val.swap.symbol.w + 1 at hh
      rw [ChartField.swap_tangency_rootMultiplicity F.val
        F.property.1 F.property.2 h0] at hh
      exact hh
  | some a =>
      change ((F.val.translate a).tangency.rootMultiplicity 0 : ℤ) =
        (F.val.translate a).symbol.w + 1 at hh
      rw [ChartField.translate_tangency_multiplicity] at hh
      exact hh

theorem boundedPair_degree_bound (F G : HomogeneousField) (l : Option ℂ)
    (h : BoundedPairAt F G l) : ∃ N : ℚ, DegreeBoundAt F G l N := by
  obtain ⟨N, hN, hF, hG, hbound⟩ := Symbol.boundedPair_degree_bound h
  refine ⟨N, hN, ?_, ?_, ?_⟩
  · simpa only [chartAt_symbol_mu] using hF
  · simpa only [chartAt_symbol_mu] using hG
  · intro H hH
    exact hbound (chartAt H l).symbol (by simpa only [chartAt_symbol_mu] using hH)

theorem sixFailures_of_not_triple {F G Z : HomogeneousField} {l : Option ℂ}
    (h : ¬ TripleWitnessAt F G Z l) :
    Symbol.SixFailures (chartAt F l).symbol (chartAt G l).symbol
      (chartAt Z l).symbol := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hw; exact h (Or.inl hw)
  · intro hw; exact h (Or.inr (Or.inl hw))
  · intro hw; exact h (Or.inr (Or.inr (Or.inl hw)))
  · intro hw; exact h (Or.inr (Or.inr (Or.inr (Or.inl hw))))
  · intro hw; exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))))
  · intro hw; exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hw)))))

theorem radial_triple_witness (F G Z : HomogeneousField)
    (hm : Z.val.mu = F.val.mu + G.val.mu)
    (h : PurelyRadial F ∨ PurelyRadial G ∨ PurelyRadial Z) :
    ∀ l : Option ℂ, TripleWitnessAt F G Z l := by
  intro l
  have hFZ : F.val.mu ≠ Z.val.mu := by have := G.val.mu_pos; omega
  have hGZ : G.val.mu ≠ Z.val.mu := by have := F.val.mu_pos; omega
  rcases h with hF | hG | hZ
  · have hr := (chartAt F l).radial_of_tangency_zero (chartAt_tangency_zero F l hF)
    have hw := Symbol.radial_witness_of_mu_ne hr
      (show (chartAt F l).symbol.mu ≠ (chartAt Z l).symbol.mu by simpa using hFZ)
    exact Or.inr (Or.inr (Or.inl hw))
  · have hr := (chartAt G l).radial_of_tangency_zero (chartAt_tangency_zero G l hG)
    have hw := Symbol.radial_witness_of_mu_ne hr
      (show (chartAt G l).symbol.mu ≠ (chartAt Z l).symbol.mu by simpa using hGZ)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw))))
  · have hr := (chartAt Z l).radial_of_tangency_zero (chartAt_tangency_zero Z l hZ)
    have hw := Symbol.radial_witness_of_mu_ne hr
      (show (chartAt Z l).symbol.mu ≠ (chartAt F l).symbol.mu by
        simpa using Ne.symm hFZ)
    exact Or.inr (Or.inr (Or.inr (Or.inl hw)))

theorem exists_tangency_defect (F G Z : HomogeneousField)
    (hm : Z.val.mu = F.val.mu + G.val.mu)
    (hF : F.val.tangency ≠ 0) (hG : G.val.tangency ≠ 0)
    (hZ : Z.val.tangency ≠ 0) :
    ∃ l : Option ℂ, (TangencyLine F l ∨ TangencyLine G l) ∧
      multiplicity Z l < multiplicity F l + multiplicity G l := by
  obtain ⟨l, hp, hd⟩ := BinaryFormData.exists_multiplicity_defect_of_reduced_degrees
    (tangencyForm F hF) (tangencyForm G hG) (tangencyForm Z hZ)
    F.val.mu G.val.mu rfl rfl (by change Z.val.mu + 2 = _; omega)
  simp only [tangencyForm_multiplicity] at hp hd
  refine ⟨l, ?_, hd⟩
  rcases hp with hp | hp
  · exact Or.inl ⟨hF, hp⟩
  · exact Or.inr ⟨hG, hp⟩

theorem chartAt_bracketData (F G Z : HomogeneousField) (l : Option ℂ)
    (hm : Z.val.mu = F.val.mu + G.val.mu)
    (hp : Z.val.p = ChartField.bracketP F.val G.val)
    (hq : Z.val.q = ChartField.bracketQ F.val G.val) :
    Symbol.BracketData (chartAt F l).symbol (chartAt G l).symbol
      (chartAt Z l).symbol := by
  cases l with
  | none =>
      have he := ChartField.swap_bracket F.val G.val Z.val
        F.property.1 F.property.2 G.property.1 G.property.2
        Z.property.1 Z.property.2 hm hp hq
      exact ChartField.symbol_bracketData F.val.swap G.val.swap Z.val.swap hm he.1 he.2
  | some a =>
      have he := ChartField.translated_bracket F.val G.val Z.val a hp hq
      exact ChartField.symbol_bracketData (F.val.translate a)
        (G.val.translate a) (Z.val.translate a) hm he.1 he.2

theorem nonradial_local_alternative (F G Z : HomogeneousField)
    (hm : Z.val.mu = F.val.mu + G.val.mu)
    (hp : Z.val.p = ChartField.bracketP F.val G.val)
    (hq : Z.val.q = ChartField.bracketQ F.val G.val)
    (hF : F.val.tangency ≠ 0) (hG : G.val.tangency ≠ 0)
    (hZ : Z.val.tangency ≠ 0) :
    ∃ l : Option ℂ, (TangencyLine F l ∨ TangencyLine G l) ∧
      (TripleWitnessAt F G Z l ∨ BoundedAlternativeAt F G l ∨
        BoundedAlternativeAt G F l) := by
  classical
  obtain ⟨l, hline, hdefect⟩ := exists_tangency_defect F G Z hm hF hG hZ
  refine ⟨l, hline, ?_⟩
  by_cases hw : TripleWitnessAt F G Z l
  · exact Or.inl hw
  have hf := sixFailures_of_not_triple hw
  obtain ⟨hFa, hGa, hZa, hcases⟩ :=
    Symbol.one_line_alternative (chartAt_bracketData F G Z l hm hp hq) hf
  rcases hcases with hb | hb | hj
  · exact Or.inr (Or.inl ⟨hb, boundedPair_degree_bound F G l hb⟩)
  · exact Or.inr (Or.inr ⟨hb, boundedPair_degree_bound G F l hb⟩)
  · have hfmult := multiplicity_eq_symbol_weight F l hF hFa
    have hgmult := multiplicity_eq_symbol_weight G l hG hGa
    have hzmult := multiplicity_eq_symbol_weight Z l hZ hZa
    have hsum : (multiplicity F l : ℤ) + (multiplicity G l : ℤ) ≤
        (multiplicity Z l : ℤ) := by linarith [hj.2]
    have hsumN : multiplicity F l + multiplicity G l ≤ multiplicity Z l := by
      exact_mod_cast hsum
    omega

/-- Local dichotomy, including the explicit bounded-pair conclusion.
The two inputs are actual nonzero homogeneous polynomial fields with
nonzero commutator. No symbol-law, rationality or factor-counting premise
is assumed: these facts have all been proved from the coefficients. -/
theorem local_dichotomy (F G : HomogeneousField)
    (hn : ChartField.bracketP F.val G.val ≠ 0 ∨
      ChartField.bracketQ F.val G.val ≠ 0) :
    let Z := commutator F G hn
    ((PurelyRadial F ∨ PurelyRadial G ∨ PurelyRadial Z) →
      ∀ l : Option ℂ, TripleWitnessAt F G Z l) ∧
    (¬ PurelyRadial F → ¬ PurelyRadial G → ¬ PurelyRadial Z →
      ∃ l : Option ℂ, (TangencyLine F l ∨ TangencyLine G l) ∧
        (TripleWitnessAt F G Z l ∨ BoundedAlternativeAt F G l ∨
          BoundedAlternativeAt G F l)) := by
  dsimp only
  constructor
  · exact radial_triple_witness F G (commutator F G hn) rfl
  · intro hF hG hZ
    exact nonradial_local_alternative F G (commutator F G hn) rfl rfl rfl hF hG hZ

/-- Unconditional disjunction form of the same dichotomy. -/
theorem local_dichotomy_alternative (F G : HomogeneousField)
    (hn : ChartField.bracketP F.val G.val ≠ 0 ∨
      ChartField.bracketQ F.val G.val ≠ 0) :
    let Z := commutator F G hn
    (∀ l : Option ℂ, TripleWitnessAt F G Z l) ∨
      ∃ l : Option ℂ, (TangencyLine F l ∨ TangencyLine G l) ∧
        (TripleWitnessAt F G Z l ∨ BoundedAlternativeAt F G l ∨
          BoundedAlternativeAt G F l) := by
  classical
  have hh := local_dichotomy F G hn
  by_cases h : PurelyRadial F ∨ PurelyRadial G ∨ PurelyRadial (commutator F G hn)
  · exact Or.inl (hh.1 h)
  · right
    apply hh.2
    · intro hF; exact h (Or.inl hF)
    · intro hG; exact h (Or.inr (Or.inl hG))
    · intro hZ; exact h (Or.inr (Or.inr hZ))

end HomogeneousField

end
end Closure.Plane
