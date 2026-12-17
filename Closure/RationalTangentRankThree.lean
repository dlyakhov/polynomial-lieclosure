module

public import Closure.RationalAlgebraicConstants
public import Closure.LieScalarDescent
public import Closure.TangentConstantsSpan

@[expose] public section

/-!
# Descent at constants-field tangent rank three

This is the rank-three step for the actual rational field k(x,y), over any
ground field of characteristic zero. Relative algebraic closedness is proved
for that field; it is not an extra hypothesis of the final statements.
-/

namespace Closure.TangentRankThree

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

open Closure.Generic Closure.Tangent Closure.DifferentialTangent Closure.TangentSpan

variable {k : Type*} [Field k] [CharZero k]

/-- At constants-field rank at least three, finite tangent coefficient spaces
have equal dimensions over their two respective scalar fields. -/
theorem rational_finrank_eq_constants_rank_of_ge_three
    (δ : Derivation k (ParamField k) (ParamField k)) (hδ : δ ≠ 0)
    (W : Submodule k (ParamField k)) [FiniteDimensional k W]
    (hW : BracketClosed δ W)
    (hdim : 3 ≤ Module.finrank (constantsField δ) (constantsSpan δ W)) :
    Module.finrank k W = Module.finrank (constantsField δ) (constantsSpan δ W) := by
  let L := constantsLieSpan δ W hW
  let U := baseSubspace δ W hW
  let : FiniteDimensional (constantsField δ) L :=
    constantsLieSpan_finiteDimensional δ W hW
  let : FiniteDimensional k U := baseSubspace_finiteDimensional δ W hW
  have hdimL : 3 ≤ Module.finrank (constantsField δ) L := by
    change 3 ≤ Module.finrank (constantsField δ) (constantsLieSpan δ W hW)
    rw [constantsLieSpan_finrank hδ W hW]
    exact hdim
  have hcent : Closure.RankThree.CentralizerLines (K := constantsField δ) (L := L) := by
    intro x hx y hxy
    exact constantsLieSpan_centralizer hδ W hW x y hx hxy
  have hU : Closure.LieDescent.BracketClosed U := by
    intro x hx y hy
    exact baseSubspace_bracketClosed δ W hW hx hy
  have hclosed : ∀ u : constantsField δ, IsAlgebraic k u →
      ∃ c : k, algebraMap k (constantsField δ) c = u :=
    intermediate_rational_eq_algebraMap_of_isAlgebraic (constantsField δ)
  have heq := Closure.LieDescent.finrank_eq_of_centralizerLines U
    (baseSubspace_span_eq_top δ W hW) hU hdimL hcent hclosed
  change Module.finrank k (baseSubspace δ W hW) =
    Module.finrank (constantsField δ) (constantsLieSpan δ W hW) at heq
  rw [baseSubspace_finrank hδ W hW, constantsLieSpan_finrank hδ W hW] at heq
  exact heq

/-- The rank-three rigidity theorem needed by the full tangent certificate. -/
theorem rational_finrank_eq_three_of_constants_rank_ge_three
    (δ : Derivation k (ParamField k) (ParamField k)) (hδ : δ ≠ 0)
    (W : Submodule k (ParamField k)) [FiniteDimensional k W]
    (hW : BracketClosed δ W)
    (hdim : 3 ≤ Module.finrank (constantsField δ) (constantsSpan δ W)) :
    Module.finrank k W = 3 := by
  have heq := rational_finrank_eq_constants_rank_of_ge_three δ hδ W hW hdim
  have hupper := constantsSpan_finrank_le_three δ W hW
  omega

theorem rational_finrank_eq_three_of_constants_rank_eq_three
    (δ : Derivation k (ParamField k) (ParamField k)) (hδ : δ ≠ 0)
    (W : Submodule k (ParamField k)) [FiniteDimensional k W]
    (hW : BracketClosed δ W)
    (hdim : Module.finrank (constantsField δ) (constantsSpan δ W) = 3) :
    Module.finrank k W = 3 :=
  rational_finrank_eq_three_of_constants_rank_ge_three δ hδ W hW hdim.ge

end
end Closure.TangentRankThree
