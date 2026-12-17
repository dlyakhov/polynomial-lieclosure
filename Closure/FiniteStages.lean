module

public import Closure.LineCriterion

@[expose] public section

/-!
# Finite-dimensionality of every finite closure stage

For finitely many generators the `n`-th span is finite dimensional.
This bridges the general stabilization proof to an actual finite family
`Fin r → L`.  This file is awaiting Lean 4.35.0 compilation.
-/

namespace Closure

section General

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

private noncomputable def finiteAdjointSum (S : Set L) (hS : S.Finite)
    (W : Submodule k L) : Submodule k L :=
  hS.toFinset.sup (fun x => Submodule.map ((LieAlgebra.ad k L) x) W)

/-- An adjoint closure step preserves finite dimensionality when its
set of generators is finite. -/
theorem closureStep_finiteDimensional (S : Set L) (hS : S.Finite)
    (W : Submodule k L) [FiniteDimensional k W] :
    FiniteDimensional k (closureStep S W) := by
  classical
  let B := finiteAdjointSum (k := k) S hS W
  -- Supply the pointwise finite-dimensionality required by the
  -- finite-supremum instance explicitly.  Leaving it to an unqualified
  -- `infer_instance` failed on Lean 4.35.0.
  letI : ∀ x : L,
      FiniteDimensional k (Submodule.map ((LieAlgebra.ad k L) x) W) :=
    fun _ => inferInstance
  haveI hB : FiniteDimensional k B := by
    -- The map images are finite dimensional, and the sup is over a FINITE set.
    -- Invoke the specific mathlib instance explicitly; `infer_instance`
    -- alone did not reconstruct the type of the indexed supremum.
    change FiniteDimensional k
      ↥(hS.toFinset.sup
        (fun x : L => Submodule.map ((LieAlgebra.ad k L) x) W))
    exact Submodule.finiteDimensional_finset_sup
      hS.toFinset (fun x : L => Submodule.map ((LieAlgebra.ad k L) x) W)
  -- `FiniteDimensional` expects a TYPE.  Make the subtype coercion
  -- explicit so `⊔` is elaborated as a supremum of submodules, not types.
  haveI hsum : FiniteDimensional k ↥(W ⊔ B) := by
    infer_instance
  have hle : closureStep S W ≤ W ⊔ B := by
    unfold closureStep
    refine sup_le le_sup_left ?_
    apply Submodule.span_le.mpr
    rintro z ⟨x, hx, y, hy, rfl⟩
    apply (le_sup_right : B ≤ W ⊔ B)
    have hxs : x ∈ hS.toFinset := by simpa using hx
    have hmem : ⁅x, y⁆ ∈ Submodule.map ((LieAlgebra.ad k L) x) W := by
      refine ⟨y, hy, ?_⟩
      simp
    exact (Finset.le_sup (f := fun x => Submodule.map ((LieAlgebra.ad k L) x) W) hxs) hmem
  exact Submodule.finiteDimensional_of_le hle

/-- Every closure stage from a *finite* set has finite dimension.
The case `n=2` supplies the missing instance for the line criterion. -/
theorem stages_finiteDimensional (S : Set L) (hS : S.Finite) (n : ℕ) :
    FiniteDimensional k (stages (k := k) S n) := by
  classical
  induction n with
  | zero =>
      change FiniteDimensional k (Submodule.span k S)
      have hfg : (Submodule.span k S).FG := by
        apply Submodule.fg_def.mpr
        exact ⟨S, hS, rfl⟩
      exact (Submodule.fg_iff_finiteDimensional _).mp hfg
  | succ n ih =>
      letI : FiniteDimensional k (stages S n) := ih
      change FiniteDimensional k (closureStep S (stages S n))
      exact closureStep_finiteDimensional S hS (stages S n)

end General
end Closure
