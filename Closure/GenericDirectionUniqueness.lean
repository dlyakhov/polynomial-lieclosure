module

public import Closure.GenericNormalization
public import Closure.GenericDirectionTest

@[expose] public section

/-!
# Uniqueness and basis independence of the generic direction

The invariant object is the one-dimensional coefficient subspace. Any two
nonzero vectors giving a common direction for all higher jets differ by a
nonzero scalar. Every nonzero high jet image of a subspace recovers that same
line, so the answer does not depend on a basis or on the subspace selected
for the finite generic-direction test.
-/

namespace Closure.Generic

noncomputable section

open MvPolynomial

variable {K : Type*} [Field K]

/-- The common high-jet line in an infinite-dimensional algebra is unique. -/
theorem high_direction_span_unique (A : LieSubalgebra K (PolyDer K))
    (hA : ¬ FiniteDimensional K A) (T S : Fin 2 → K) (hT : T ≠ 0) (hS : S ≠ 0)
    (hdirT : ∀ d : ℕ, 2 ≤ d → ∀ H ∈ jetPiece A d,
      ∃ q : Poly K, ∀ i : Fin 2, H (X i) = q * C (T i))
    (hdirS : ∀ d : ℕ, 2 ≤ d → ∀ H ∈ jetPiece A d,
      ∃ q : Poly K, ∀ i : Fin 2, H (X i) = q * C (S i)) :
    Submodule.span K {T} = Submodule.span K {S} := by
  obtain ⟨d, hd, H, hH, hH0⟩ :=
    exists_high_jetPiece_of_not_finiteDimensional A hA 1
  have hW : jetPiece A d ≠ ⊥ := by
    intro hz
    rw [hz, Submodule.mem_bot] at hH
    exact hH0 hH
  have hd2 : 2 ≤ d := by omega
  exact (coefficientSpace_eq_line _ hW T hT (hdirT d hd2)).symm.trans
    (coefficientSpace_eq_line _ hW S hS (hdirS d hd2))

/-- Two vectors representing the common high-jet direction differ by a
nonzero scalar. -/
theorem high_direction_unique (A : LieSubalgebra K (PolyDer K))
    (hA : ¬ FiniteDimensional K A) (T S : Fin 2 → K) (hT : T ≠ 0) (hS : S ≠ 0)
    (hdirT : ∀ d : ℕ, 2 ≤ d → ∀ H ∈ jetPiece A d,
      ∃ q : Poly K, ∀ i : Fin 2, H (X i) = q * C (T i))
    (hdirS : ∀ d : ℕ, 2 ≤ d → ∀ H ∈ jetPiece A d,
      ∃ q : Poly K, ∀ i : Fin 2, H (X i) = q * C (S i)) :
    ∃ c : K, c ≠ 0 ∧ S = c • T := by
  have he := high_direction_span_unique A hA T S hT hS hdirT hdirS
  have hmem : S ∈ Submodule.span K {T} := by
    rw [he]
    exact Submodule.mem_span_singleton_self S
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨c, ?_, hc.symm⟩
  intro hz
  apply hS
  simpa [hz] using hc.symm

/-- Any nonzero jet image of order at least two detects the whole common
direction, without any choice of a basis for the image. -/
theorem high_subspaceJetPiece_coefficientSpace
    (W : Submodule K (PolyDer K)) (A : LieSubalgebra K (PolyDer K))
    (hWA : W ≤ A.toSubmodule) {d : ℕ} (hd : 2 ≤ d)
    (hW : subspaceJetPiece W d ≠ ⊥) (T : Fin 2 → K) (hT : T ≠ 0)
    (hdir : ∀ n : ℕ, 2 ≤ n → ∀ H ∈ jetPiece A n,
      ∃ q : Poly K, ∀ i : Fin 2, H (X i) = q * C (T i)) :
    coefficientSpace (subspaceJetPiece W d) = Submodule.span K {T} := by
  apply coefficientSpace_eq_line _ hW T hT
  intro H hH
  exact hdir d hd H (subspaceJetPiece_le_jetPiece W A hWA d hH)

/-- The coefficient line is independent even of the chosen subspace and
nonzero high order, and therefore also independent of their recorded bases. -/
theorem high_subspaceJetPiece_coefficientSpace_independent
    (W W' : Submodule K (PolyDer K)) (A : LieSubalgebra K (PolyDer K))
    (hWA : W ≤ A.toSubmodule) (hW'A : W' ≤ A.toSubmodule)
    {d e : ℕ} (hd : 2 ≤ d) (he : 2 ≤ e)
    (hW : subspaceJetPiece W d ≠ ⊥) (hW' : subspaceJetPiece W' e ≠ ⊥)
    (T : Fin 2 → K) (hT : T ≠ 0)
    (hdir : ∀ n : ℕ, 2 ≤ n → ∀ H ∈ jetPiece A n,
      ∃ q : Poly K, ∀ i : Fin 2, H (X i) = q * C (T i)) :
    coefficientSpace (subspaceJetPiece W d) =
      coefficientSpace (subspaceJetPiece W' e) := by
  rw [high_subspaceJetPiece_coefficientSpace W A hWA hd hW T hT hdir,
    high_subspaceJetPiece_coefficientSpace W' A hW'A he hW' T hT hdir]

variable {k : Type*} [Field k]

/-- At the actual generic point, the common rational direction is canonical
up to multiplication by a nonzero rational function of the parameters. -/
theorem generic_direction_unique (A : LieSubalgebra k (PolyDer k))
    (hA : ¬ FiniteDimensional k A)
    (T S : Fin 2 → ParamField k) (hT : T ≠ 0) (hS : S ≠ 0)
    (hdirT : ∀ d : ℕ, 2 ≤ d → ∀ H ∈ jetPiece (genericAlgebra A) d,
      ∃ q : Poly (ParamField k), ∀ i : Fin 2, H (X i) = q * C (T i))
    (hdirS : ∀ d : ℕ, 2 ≤ d → ∀ H ∈ jetPiece (genericAlgebra A) d,
      ∃ q : Poly (ParamField k), ∀ i : Fin 2, H (X i) = q * C (S i)) :
    ∃ c : ParamField k, c ≠ 0 ∧ S = c • T :=
  high_direction_unique (genericAlgebra A)
    (genericAlgebra_not_finiteDimensional A hA) T S hT hS hdirT hdirS

end
end Closure.Generic
