module

public import Closure.RankThreeSimple
public import Closure.TraceAlgebraicity
public import Closure.FiniteInvariantSpan
public import Closure.PairingDescent

@[expose] public section

/-!
# Descent of a Lie algebra through its Killing form

A finite-dimensional ground-field subspace closed under brackets makes every
product of its adjoint operators algebraic over the ground field. Its Killing
values are consequently algebraic. When the ground field is relatively
algebraically closed, a nondegenerate Killing form descends the entire space.
-/

namespace Closure.LieDescent

noncomputable section

variable {k K L : Type*} [Field k] [Field K] [Algebra k K]
  [LieRing L] [LieAlgebra K L] [Module k L] [IsScalarTower k K L]

def BracketClosed (U : Submodule k L) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ⁅x,y⁆ ∈ U

theorem killing_value_isAlgebraic [FiniteDimensional K L]
    (U : Submodule k L) [FiniteDimensional k U]
    (hspan : Submodule.span K (U : Set L) = ⊤) (hU : BracketClosed U)
    (x y : U) : IsAlgebraic k (killingForm K L (x : L) (y : L)) := by
  rw [killingForm_apply_apply]
  apply Closure.TraceDescent.trace_isAlgebraic
  apply Closure.FiniteInvariantSpan.isAlgebraic_of_invariant_span U hspan
  intro z hz
  exact hU x x.property _ (hU y y.property z hz)

/-- Descent of dimension from a nondegenerate Killing form. -/
theorem finrank_eq_of_killing [FiniteDimensional K L]
    (U : Submodule k L) [FiniteDimensional k U]
    (hspan : Submodule.span K (U : Set L) = ⊤) (hU : BracketClosed U)
    (hκ : (killingForm K L).Nondegenerate)
    (hclosed : ∀ u : K, IsAlgebraic k u → ∃ c : k, algebraMap k K c = u) :
    Module.finrank k U = Module.finrank K L := by
  apply Closure.PairingDescent.finrank_eq_of_pairing U (killingForm K L) hspan hκ
  intro x y
  exact hclosed _ (killing_value_isAlgebraic U hspan hU x y)

/-- Centralizer lines and dimension at least three suffice for descent. -/
theorem finrank_eq_of_centralizerLines [CharZero K] [FiniteDimensional K L]
    (U : Submodule k L) [FiniteDimensional k U]
    (hspan : Submodule.span K (U : Set L) = ⊤) (hU : BracketClosed U)
    (hdim : 3 ≤ Module.finrank K L)
    (hcent : Closure.RankThree.CentralizerLines (K := K) (L := L))
    (hclosed : ∀ u : K, IsAlgebraic k u → ∃ c : k, algebraMap k K c = u) :
    Module.finrank k U = Module.finrank K L :=
  finrank_eq_of_killing U hspan hU
    (Closure.RankThree.killingForm_nondegenerate_of_centralizerLines hdim hcent) hclosed

end
end Closure.LieDescent
