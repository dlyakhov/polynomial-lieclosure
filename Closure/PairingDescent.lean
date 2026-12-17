module

public import Mathlib.LinearAlgebra.PerfectPairing.Restrict
public import Mathlib.LinearAlgebra.BilinearForm.Properties

@[expose] public section

/-!
# Descent of dimension through a nondegenerate pairing

A k-subspace spanning an ambient K-space has the same dimension over k
whenever a nondegenerate K-bilinear form takes values in k on that subspace.
The underlying descent theorem is the perfect-pairing restriction theorem
in mathlib. Finite dimensionality of the smaller-field subspace is a
conclusion, not an additional premise.
-/

namespace Closure.PairingDescent

noncomputable section

variable {k K L : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup L] [Module K L] [Module k L] [IsScalarTower k K L]
  [FiniteDimensional K L]

theorem isPerfPair_of_nondegenerate (β : LinearMap.BilinForm K L)
    (hβ : β.Nondegenerate) : β.IsPerfPair :=
  LinearMap.IsPerfPair.of_injective
    (LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hβ.1))
    (LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hβ.2))

/-- A nondegenerate form with values in k produces a common k/K basis. -/
theorem exists_common_basis (U : Submodule k L) (β : LinearMap.BilinForm K L)
    (hspan : Submodule.span K (U : Set L) = ⊤) (hβ : β.Nondegenerate)
    (hvals : ∀ u v : U, β (u : L) (v : L) ∈ LinearMap.range (Algebra.linearMap k K)) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) K L) (b' : Module.Basis (Fin n) k U),
      ∀ i, b i = (b' i : L) := by
  let : β.IsPerfPair := isPerfPair_of_nondegenerate β hβ
  exact LinearMap.exists_basis_basis_of_span_eq_top_of_mem_algebraMap
    β U U hspan hspan (fun x hx y hy => hvals ⟨x,hx⟩ ⟨y,hy⟩)

theorem finiteDimensional_of_pairing (U : Submodule k L) (β : LinearMap.BilinForm K L)
    (hspan : Submodule.span K (U : Set L) = ⊤) (hβ : β.Nondegenerate)
    (hvals : ∀ u v : U, β (u : L) (v : L) ∈ LinearMap.range (Algebra.linearMap k K)) :
    FiniteDimensional k U := by
  obtain ⟨n, b, b', h⟩ := exists_common_basis U β hspan hβ hvals
  exact b'.finiteDimensional_of_finite

/-- Equality of dimensions over the two respective coefficient fields. -/
theorem finrank_eq_of_pairing (U : Submodule k L) (β : LinearMap.BilinForm K L)
    (hspan : Submodule.span K (U : Set L) = ⊤) (hβ : β.Nondegenerate)
    (hvals : ∀ u v : U, β (u : L) (v : L) ∈ LinearMap.range (Algebra.linearMap k K)) :
    Module.finrank k U = Module.finrank K L := by
  let : β.IsPerfPair := isPerfPair_of_nondegenerate β hβ
  exact LinearMap.finrank_eq_of_isPerfPair β U U hspan hspan
    (fun x hx y hy => hvals ⟨x,hx⟩ ⟨y,hy⟩)

end
end Closure.PairingDescent
