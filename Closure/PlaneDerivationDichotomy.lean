module

public import Closure.PlaneLocalDichotomy
public import Closure.PlaneHomogenization

@[expose] public section

/-!
# Local dichotomy for Mathlib polynomial derivations

This is the interface to the same `Derivation` representation as the
one-dimensional formalization. All chart representatives are constructed
from the coefficients of the given derivations, and their commutator is
proved equal to the actual Mathlib Lie bracket.
-/

namespace Closure.Plane

noncomputable section

open HomogeneousField

/-- The two branches of the article's local dichotomy, with its degree bound. -/
def LocalDichotomyConclusion (F G Z : HomogeneousField) : Prop :=
  ((PurelyRadial F ∨ PurelyRadial G ∨ PurelyRadial Z) →
    ∀ l : Option ℂ, TripleWitnessAt F G Z l) ∧
  (¬ PurelyRadial F → ¬ PurelyRadial G → ¬ PurelyRadial Z →
    ∃ l : Option ℂ, (TangencyLine F l ∨ TangencyLine G l) ∧
      (TripleWitnessAt F G Z l ∨ BoundedAlternativeAt F G l ∨
        BoundedAlternativeAt G F l))

/-- Every pair of actual homogeneous polynomial derivations of degrees
at least two with nonzero commutator satisfies the local dichotomy.
The witnesses are computed in faithful homogeneous coefficient charts;
no assumptions about lowest symbols or tangency multiplicities occur. -/
theorem polynomialDerivation_local_dichotomy
    (D E : PlaneDerivation) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hD0 : (D (MvPolynomial.X 0)).IsHomogeneous (m + 1))
    (hD1 : (D (MvPolynomial.X 1)).IsHomogeneous (m + 1))
    (hE0 : (E (MvPolynomial.X 0)).IsHomogeneous (n + 1))
    (hE1 : (E (MvPolynomial.X 1)).IsHomogeneous (n + 1))
    (hcomm : ⁅D, E⁆ ≠ 0) :
    ∃ F G Z : HomogeneousField,
      F.val.mu = m ∧ G.val.mu = n ∧ Z.val.mu = m + n ∧
      F.val.toDerivation = D ∧ G.val.toDerivation = E ∧
      Z.val.toDerivation = ⁅D, E⁆ ∧ LocalDichotomyConclusion F G Z := by
  have hD : D ≠ 0 := by
    intro hz
    apply hcomm
    apply Derivation.ext
    intro p
    simp [Derivation.commutator_apply, hz]
  have hE : E ≠ 0 := by
    intro hz
    apply hcomm
    apply Derivation.ext
    intro p
    simp [Derivation.commutator_apply, hz]
  let F : HomogeneousField :=
    ⟨ChartField.fromDerivation D m hm hD hD0 hD1,
      ChartField.fromDerivation_polynomial D m hm hD hD0 hD1⟩
  let G : HomogeneousField :=
    ⟨ChartField.fromDerivation E n hn hE hE0 hE1,
      ChartField.fromDerivation_polynomial E n hn hE hE0 hE1⟩
  have hF : F.val.toDerivation = D :=
    ChartField.fromDerivation_toDerivation D m hm hD hD0 hD1
  have hG : G.val.toDerivation = E :=
    ChartField.fromDerivation_toDerivation E n hn hE hE0 hE1
  have hbr : ChartField.bracketP F.val G.val ≠ 0 ∨
      ChartField.bracketQ F.val G.val ≠ 0 := by
    apply ChartField.bracket_nonzero_of_commutator_ne_zero
      F.val G.val F.property G.property
    rwa [hF, hG]
  let Z := commutator F G hbr
  refine ⟨F, G, Z, rfl, rfl, rfl, hF, hG, ?_, ?_⟩
  · have he := ChartField.toDerivation_bracket F.val G.val Z.val
      F.property G.property Z.property rfl rfl rfl
    simpa only [hF, hG] using he
  · exact HomogeneousField.local_dichotomy F G hbr

end
end Closure.Plane
