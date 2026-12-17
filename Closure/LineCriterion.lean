module

public import Closure.Stages

@[expose] public section

/-!
# First dimension-three reduction (partial formalization of r4 Theorem 2)

This module does NOT yet establish the one-dimensional theorem.
It isolates the purely linear-algebraic argument once the analytic/algebraic
bound on finite-dimensional Lie algebras of line vector fields is available.

A mathematical hypothesis is declared explicitly, NOT as an axiom:
that `L₁` has dimension at least two. The one-generator case and the
necessary dimension ≤ 3 theorem are independent proof obligations.
-/

namespace Closure

section Core

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

/-- If the first stage has dimension ≥ 2 and the third has dimension ≤ 3,
then one of the first two adjoint closure steps must have stabilized.
This contains no unproved claim about polynomial vector fields. -/
theorem low_dimension_forces_early_stabilization (S : Set L)
    [FiniteDimensional k (stages (k := k) S 2)]
    (hfirst : 2 ≤ Module.finrank k (stages (k := k) S 0))
    (hthird : Module.finrank k (stages (k := k) S 2) ≤ 3) :
    stages (k := k) S 1 = stages S 0 ∨
      stages (k := k) S 2 = stages S 1 := by
  classical
  by_contra h
  push_neg at h
  obtain ⟨h₁, h₂⟩ := h
  have h01 : stages (k := k) S 0 < stages S 1 :=
    lt_of_le_of_ne (stages_mono S 0) (Ne.symm h₁)
  have h12 : stages (k := k) S 1 < stages S 2 :=
    lt_of_le_of_ne (stages_mono S 1) (Ne.symm h₂)
  have hf1 : FiniteDimensional k (stages (k := k) S 1) :=
    Submodule.finiteDimensional_of_le (le_of_lt h12)
  have d01 := Submodule.finrank_lt_finrank_of_lt h01
  have d12 := Submodule.finrank_lt_finrank_of_lt h12
  omega

/-- Sufficient condition in the nondegenerate case of Theorem 2:
Theorem 1's one-dimensional dimension bound is NOT invoked here. -/
theorem line_criterion_sufficient_rank_ge_two (S : Set L)
    [FiniteDimensional k (stages (k := k) S 2)]
    (hfirst : 2 ≤ Module.finrank k (stages (k := k) S 0))
    (hthird : Module.finrank k (stages (k := k) S 2) ≤ 3) :
    FiniteDimensional k (LieSubalgebra.lieSpan k L S) := by
  have hfin1 : FiniteDimensional k (stages (k := k) S 1) :=
    Submodule.finiteDimensional_of_le (stages_mono S 1)
  have hfin0 : FiniteDimensional k (stages (k := k) S 0) :=
    Submodule.finiteDimensional_of_le
      (le_trans (stages_mono S 0) (stages_mono S 1))
  rcases low_dimension_forces_early_stabilization S hfirst hthird with h | h
  · change FiniteDimensional k
      ↥((LieSubalgebra.lieSpan k L S).toSubmodule)
    rw [stages_stabilize_exact S 0 h]
    exact hfin0
  · change FiniteDimensional k
      ↥((LieSubalgebra.lieSpan k L S).toSubmodule)
    rw [stages_stabilize_exact S 1 h]
    exact hfin1

end Core
end Closure
