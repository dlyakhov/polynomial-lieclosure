module

public import Closure.DifferentialTangentBound

@[expose] public section

/-!
# A dimension bound when the differential constants are the base field

For a finite family, independence over the base field implies independence
over the actual constants field if every differential constant is a base
scalar. Applying the established constants-field bound to a basis therefore
bounds the original base-field dimension by three.
-/

namespace Closure.DifferentialTangent

noncomputable section

open Closure.Tangent

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- When every differential constant is a base scalar, a base-field
independent finite family is independent over the actual constants field. -/
theorem linearIndependent_constants_of_base
    (δ : Derivation k F F)
    (hconst : ∀ u : F, δ u = 0 → ∃ c : k, algebraMap k F c = u)
    {ι : Type*} [Fintype ι] (f : ι → F) (hf : LinearIndependent k f) :
    LinearIndependent (constantsField δ) f := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  choose a ha using fun j => hconst (c j : F) (c j).property
  have hsmul (j : ι) : a j • f j = c j • f j := by
    simp only [Algebra.smul_def]
    change algebraMap k F (a j) * f j = (c j : F) * f j
    rw [ha j]
  have hsum : ∑ j, a j • f j = 0 := by
    simpa only [hsmul] using hc
  have hi : a i = 0 := Fintype.linearIndependent_iff.mp hf a hsum i
  apply Subtype.ext
  change (c i : F) = 0
  rw [← ha i, hi, map_zero]

/-- A finite tangent coefficient Lie algebra has dimension at most three
over its base field when the differential constants are exactly base scalars. -/
theorem finrank_le_three_of_only_base_constants [CharZero F]
    (δ : Derivation k F F) (W : Submodule k F) [FiniteDimensional k W]
    (hW : BracketClosed δ W)
    (hconst : ∀ u : F, δ u = 0 → ∃ c : k, algebraMap k F c = u) :
    Module.finrank k W ≤ 3 := by
  let b := Module.finBasis k W
  let f : Fin (Module.finrank k W) → F := fun j => (b j : F)
  have hf : LinearIndependent k f :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  exact constantsIndependent_card_le_three δ W hW f (fun j => (b j).property)
    (linearIndependent_constants_of_base δ hconst f hf)

end
end Closure.DifferentialTangent
