module

public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Algebraic.Integral
public import Closure.FiniteInvariantSpan
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

@[expose] public section

/-!
# Algebraicity of traces of algebraic endomorphisms

An endomorphism annihilated by a polynomial over a smaller field has trace
algebraic over that field. The proof passes to an algebraic closure of the
coefficient field: eigenvalues satisfy the same annihilator, and the trace
is their sum with multiplicities.
-/

namespace Closure.TraceDescent

noncomputable section

open Polynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem matrix_trace_isIntegral {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (hA : IsIntegral k A) : IsIntegral k A.trace := by
  let C := AlgebraicClosure K
  let e : K →ₐ[k] C := IsScalarTower.toAlgHom k K C
  let B : Matrix n n C := e.mapMatrix A
  have hB : IsIntegral k B := hA.map e.mapMatrix
  have hT : IsIntegral k B.toLin' := hB.map (Matrix.toLinAlgEquiv' (R := C)).toAlgHom
  obtain ⟨p, hpmon, hpzero⟩ := hT
  have hpzero' : aeval B.toLin' (p.map (algebraMap k C)) = 0 := by
    rw [← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq k C (Module.End C (n → C))).symm]
    exact hpzero
  have hroot (μ : C) (hμ : B.charpoly.IsRoot μ) : IsIntegral k μ := by
    have heigen : Module.End.HasEigenvalue B.toLin' μ :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly B.toLin' μ).mpr
        (by simpa only [Matrix.charpoly_toLin'] using hμ)
    obtain ⟨v, hv⟩ := heigen.exists_hasEigenvector
    have hval : (p.map (algebraMap k C)).eval μ = 0 := by
      apply (smul_eq_zero.mp ?_).resolve_right hv.2
      rw [← Module.End.aeval_apply_of_hasEigenvector hv, hpzero']
      rfl
    refine ⟨p, hpmon, ?_⟩
    simpa only [eval_map] using hval
  have htrace : IsIntegral k B.trace := by
    rw [Matrix.trace_eq_sum_roots_charpoly]
    apply IsIntegral.multiset_sum
    intro μ hμ
    exact hroot μ ((mem_roots B.charpoly_monic.ne_zero).mp hμ)
  apply (isIntegral_algHom_iff e e.injective).mp
  simpa only [B, AlgHom.mapMatrix_apply, AddMonoidHom.map_trace] using htrace

theorem matrix_trace_isAlgebraic {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (hA : IsAlgebraic k A) : IsAlgebraic k A.trace :=
  (matrix_trace_isIntegral A hA.isIntegral).isAlgebraic

variable {L : Type*} [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  [Module k L] [IsScalarTower k K L]

theorem trace_isIntegral (T : Module.End K L) (hT : IsIntegral k T) :
    IsIntegral k (LinearMap.trace K L T) := by
  let b := Module.finBasis K L
  rw [LinearMap.trace_eq_matrix_trace K b]
  exact matrix_trace_isIntegral _ (hT.map (LinearMap.toMatrixAlgEquiv b).toAlgHom)

theorem trace_isAlgebraic (T : Module.End K L) (hT : IsAlgebraic k T) :
    IsAlgebraic k (LinearMap.trace K L T) :=
  (trace_isIntegral T hT.isIntegral).isAlgebraic

/-- A nonzero scalar annihilator over the ground field forces algebraicity
of the trace over that same ground field. -/
theorem trace_isAlgebraic_of_annihilator (T : Module.End K L)
    (p : k[X]) (hp : p ≠ 0) (hT : aeval T p = 0) :
    IsAlgebraic k (LinearMap.trace K L T) :=
  trace_isAlgebraic T ⟨p, hp, hT⟩

/-- Direct form used for a product of adjoint operators preserving a finite
ground-field Lie algebra that spans the larger coefficient-field algebra. -/
theorem trace_isAlgebraic_of_invariant_span
    (U : Submodule k L) [FiniteDimensional k U]
    (hspan : Submodule.span K (U : Set L) = ⊤)
    (T : Module.End K L) (hT : ∀ u ∈ U, T u ∈ U) :
    IsAlgebraic k (LinearMap.trace K L T) :=
  trace_isAlgebraic T
    (Closure.FiniteInvariantSpan.isAlgebraic_of_invariant_span U hspan T hT)

end
end Closure.TraceDescent
