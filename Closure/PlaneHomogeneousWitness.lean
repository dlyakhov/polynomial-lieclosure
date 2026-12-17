module

public import Closure.PlaneDerivationDichotomy
public import Closure.PlaneSymbolChain

@[expose] public section

/-!
# Actual homogeneous commutator chains from a symbol witness

The symbol witness is connected here to genuine homogeneous polynomial
derivations. Both projective charts are included in the construction.
-/

namespace Closure.Plane

open Polynomial

noncomputable section

namespace Symbol

theorem chain_step_of_symbol (A B C : Symbol) (n : ℕ)
    (hm : C.mu = n * A.mu + B.mu)
    (hw : C.w = (n : ℤ) * A.w + B.w)
    (hd : direction C = chain A B n) :
    bracketVector A C = chain A B (n + 1) := by
  have hk : kappa A C = kappa A B + (n : ℂ) * lambda A := by
    simp only [kappa, hm, hw, lambda]
    push_cast
    ring
  rw [chain_succ, ← hd]
  simp only [pairing_direction]
  ext <;> simp [bracketVector, direction, hk, smul_eq_mul]

end Symbol

namespace ChartField

theorem bracket_nonzero_of_symbol (F G : ChartField)
    (h : ¬ Symbol.BracketZero F.symbol G.symbol) :
    bracketP F G ≠ 0 ∨ bracketQ F G ≠ 0 := by
  by_contra hn
  push Not at hn
  apply h
  apply (Symbol.bracketZero_iff _ _).mpr
  have hlead := numerator_leading F G
  rw [numeratorP_eq, numeratorQ_eq, hn.1, hn.2] at hlead
  change Symbol.bracketVector F.symbol G.symbol = (0, 0)
  simpa using hlead.symm

end ChartField

namespace HomogeneousField

theorem bracket_nonzero_of_chartAt (F G : HomogeneousField) (l : Option ℂ)
    (h : ¬ Symbol.BracketZero (chartAt F l).symbol (chartAt G l).symbol) :
    ChartField.bracketP F.val G.val ≠ 0 ∨
      ChartField.bracketQ F.val G.val ≠ 0 := by
  have hc := ChartField.bracket_nonzero_of_symbol (chartAt F l) (chartAt G l) h
  by_contra hn
  push Not at hn
  cases l with
  | some a =>
      have hp : ChartField.bracketP (chartAt F (some a)) (chartAt G (some a)) = 0 := by
        change ChartField.bracketP (F.val.translate a) (G.val.translate a) = 0
        rw [ChartField.translate_bracketP, hn.1, hn.2]
        simp
      have hq : ChartField.bracketQ (chartAt F (some a)) (chartAt G (some a)) = 0 := by
        change ChartField.bracketQ (F.val.translate a) (G.val.translate a) = 0
        rw [ChartField.translate_bracketQ, hn.2]
        simp
      exact hc.elim (fun hn => hn hp) (fun hn => hn hq)
  | none =>
      have hp := ChartField.reflect_bracketP F.val G.val
        F.property.1 F.property.2 G.property.1 G.property.2
      have hq := ChartField.reflect_bracketQ F.val G.val
        F.property.1 F.property.2 G.property.1 G.property.2
      rw [hn.1] at hp
      rw [hn.2] at hq
      have hx : (X : Polynomial ℂ)^2 ≠ 0 := pow_ne_zero 2 X_ne_zero
      have hp0 : ChartField.bracketP F.val.swap G.val.swap = 0 := by
        apply (mul_eq_zero.mp (by simpa using hq.symm)).resolve_left hx
      have hq0 : ChartField.bracketQ F.val.swap G.val.swap = 0 := by
        apply (mul_eq_zero.mp (by simpa using hp.symm)).resolve_left hx
      exact hc.elim (fun hn => hn hp0) (fun hn => hn hq0)

theorem chartAt_commutator_symbols (F G : HomogeneousField) (l : Option ℂ)
    (hn : ChartField.bracketP F.val G.val ≠ 0 ∨
      ChartField.bracketQ F.val G.val ≠ 0)
    (hs : ¬ Symbol.BracketZero (chartAt F l).symbol (chartAt G l).symbol) :
    (chartAt (commutator F G hn) l).symbol.w =
      (chartAt F l).symbol.w + (chartAt G l).symbol.w ∧
    Symbol.direction (chartAt (commutator F G hn) l).symbol =
      Symbol.bracketVector (chartAt F l).symbol (chartAt G l).symbol := by
  let Z := commutator F G hn
  have he : (chartAt Z l).p = ChartField.bracketP (chartAt F l) (chartAt G l) ∧
      (chartAt Z l).q = ChartField.bracketQ (chartAt F l) (chartAt G l) := by
    cases l with
    | none =>
        exact ChartField.swap_bracket F.val G.val Z.val F.property.1 F.property.2
          G.property.1 G.property.2 Z.property.1 Z.property.2 rfl rfl rfl
    | some a =>
        exact ChartField.translated_bracket F.val G.val Z.val a rfl rfl
  exact (ChartField.bracket_symbol_laws (chartAt F l) (chartAt G l) (chartAt Z l)
    he.1 he.2).2 hs

/-- Actual iterated Lie brackets, starting with the second input. -/
def adIterate (D E : PlaneDerivation) : ℕ → PlaneDerivation
  | 0 => E
  | n + 1 => ⁅D, adIterate D E n⁆

@[simp] theorem adIterate_zero (D E : PlaneDerivation) : adIterate D E 0 = E := rfl

@[simp] theorem adIterate_succ (D E : PlaneDerivation) (n : ℕ) :
    adIterate D E (n + 1) = ⁅D, adIterate D E n⁆ := rfl

theorem adIterate_mem (L : LieSubalgebra ℂ PlaneDerivation)
    {D E : PlaneDerivation} (hD : D ∈ L) (hE : E ∈ L) (n : ℕ) :
    adIterate D E n ∈ L := by
  induction n with
  | zero => exact hE
  | succ n ih => exact L.lie_mem hD ih

theorem toDerivation_isHomogeneous (F : HomogeneousField) (i : Fin 2) :
    (F.val.toDerivation (MvPolynomial.X i)).IsHomogeneous (F.val.mu + 1) := by
  fin_cases i
  · change (F.val.toDerivation (MvPolynomial.X 0)).IsHomogeneous (F.val.mu + 1)
    rw [ChartField.toDerivation_X0]
    exact Polynomial.isHomogeneous_homogenize _
  · change (F.val.toDerivation (MvPolynomial.X 1)).IsHomogeneous (F.val.mu + 1)
    rw [ChartField.toDerivation_X1]
    exact Polynomial.isHomogeneous_homogenize _

/-- Each actual iterate has the symbol predicted by the rank-one recurrence. -/
theorem witnessAt_iterate_representatives (F G : HomogeneousField) (l : Option ℂ)
    (h : WitnessAt F G l) (n : ℕ) :
    ∃ H : HomogeneousField,
      H.val.toDerivation = adIterate F.val.toDerivation G.val.toDerivation n ∧
      H.val.mu = n * F.val.mu + G.val.mu ∧
      (chartAt H l).symbol.w = (n : ℤ) * (chartAt F l).symbol.w +
        (chartAt G l).symbol.w ∧
      Symbol.direction (chartAt H l).symbol =
        Symbol.chain (chartAt F l).symbol (chartAt G l).symbol n := by
  induction n with
  | zero =>
      refine ⟨G, rfl, by simp, ?_, ?_⟩
      · simp
      · exact (Symbol.chain_zero _ _).symm
  | succ n ih =>
      obtain ⟨H, hH, hm, hw, hd⟩ := ih
      have hstep := Symbol.chain_step_of_symbol (chartAt F l).symbol (chartAt G l).symbol
        (chartAt H l).symbol n (by simpa only [chartAt_symbol_mu] using hm) hw hd
      have hchain : Symbol.chain (chartAt F l).symbol (chartAt G l).symbol (n+1) ≠ 0 :=
        Symbol.Witness.chain_ne_zero h n
      have hs : ¬ Symbol.BracketZero (chartAt F l).symbol (chartAt H l).symbol := by
        intro hz
        apply hchain
        rw [← hstep]
        exact (Symbol.bracketZero_iff _ _).mp hz
      have hn := bracket_nonzero_of_chartAt F H l hs
      let Z := commutator F H hn
      have hZ := ChartField.toDerivation_bracket F.val H.val Z.val
        F.property H.property Z.property rfl rfl rfl
      have hsym := chartAt_commutator_symbols F H l hn hs
      refine ⟨Z, ?_, ?_, ?_, ?_⟩
      · rw [hZ, hH]
        rfl
      · change F.val.mu + H.val.mu = (n+1)*F.val.mu + G.val.mu
        rw [hm]
        ring
      · rw [hsym.1, hw]
        push_cast
        ring
      · exact hsym.2.trans hstep

/-- A projective symbol witness yields an entire sequence of nonzero genuine
homogeneous polynomial derivations with the required Lie-bracket recurrence. -/
theorem witnessAt_iterates (F G : HomogeneousField) (l : Option ℂ)
    (h : WitnessAt F G l) :
    ∃ H : ℕ → HomogeneousField,
      (H 0).val.toDerivation = G.val.toDerivation ∧
      (∀ n, (H (n+1)).val.toDerivation = ⁅F.val.toDerivation, (H n).val.toDerivation⁆) ∧
      (∀ n, (H n).val.mu = n * F.val.mu + G.val.mu) := by
  choose H hH hmu hw hd using witnessAt_iterate_representatives F G l h
  refine ⟨H, hH 0, ?_, hmu⟩
  intro n
  rw [hH (n+1), hH n]
  rfl

/-- In particular, no actual iterated commutator associated to a witness vanishes. -/
theorem WitnessAt.adIterate_ne_zero {F G : HomogeneousField} {l : Option ℂ}
    (h : WitnessAt F G l) (n : ℕ) :
    adIterate F.val.toDerivation G.val.toDerivation n ≠ 0 := by
  obtain ⟨H, hH, _⟩ := witnessAt_iterate_representatives F G l h n
  rw [← hH]
  exact H.val.toDerivation_ne_zero H.property

theorem WitnessAt.adIterate_isHomogeneous {F G : HomogeneousField} {l : Option ℂ}
    (h : WitnessAt F G l) (n : ℕ) (i : Fin 2) :
    ((adIterate F.val.toDerivation G.val.toDerivation n) (MvPolynomial.X i)).IsHomogeneous
      (n * F.val.mu + G.val.mu + 1) := by
  obtain ⟨H, hH, hm, _⟩ := witnessAt_iterate_representatives F G l h n
  rw [← hH, ← hm]
  exact H.toDerivation_isHomogeneous i

end HomogeneousField

end
end Closure.Plane
