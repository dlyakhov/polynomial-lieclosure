module

public import Closure.TangentRationalExtension
public import Closure.RationalAlgebraicConstants
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

/-!
# A constant-along-the-flow rational eigenvalue certificate

If `[X,Y] = a Y`, `X(a) = 0`, and `a` is transcendental over the ground
field, the entire adjoint orbit is linearly independent. In the rational
function field of the plane, characteristic zero makes nonconstant `a`
equivalent to transcendental `a`. The final theorem applies directly to
the actual polynomial Lie algebra and its rational extensions.
-/

namespace Closure.EigenOrbit

noncomputable section

open Closure.Generic Closure.Tangent

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- A first-integral eigenvalue gives the exact adjoint orbit. -/
theorem adjoint_iterates (X Y : Derivation k F F) (a : F)
    (hbr : ⁅X,Y⁆ = a • Y) (ha : X a = 0) (n : ℕ) :
    (fun Z : Derivation k F F => ⁅X,Z⁆)^[n] Y = a ^ n • Y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [derivation_bracket_smul_right, Derivation.leibniz_pow,
      ha, hbr, smul_smul, pow_succ]

/-- All powers of a transcendental field element are independent. -/
theorem powers_linearIndependent (a : F) (ha : Transcendental k a) :
    LinearIndependent k (fun n : ℕ => a ^ n) := by
  have h := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval a).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp ha))
  simpa [Function.comp_def, Polynomial.coe_basisMonomials,
    Polynomial.aeval_monomial] using h

/-- A nonzero derivation preserves the independence of scalar powers. -/
theorem power_multiples_linearIndependent (Y : Derivation k F F) (hY : Y ≠ 0)
    (a : F) (ha : Transcendental k a) :
    LinearIndependent k (fun n : ℕ => a ^ n • Y) := by
  let f : F →ₗ[k] Derivation k F F :=
    (LinearMap.toSpanSingleton F (Derivation k F F) Y).restrictScalars k
  have hf : Function.Injective f := tangent_multiplier_injective hY
  exact (powers_linearIndependent a ha).map' f (LinearMap.ker_eq_bot.mpr hf)

/-- The adjoint orbit is independent when its invariant eigenvalue is
transcendental over the ground field. -/
theorem adjoint_iterates_linearIndependent
    (X Y : Derivation k F F) (hY : Y ≠ 0) (a : F)
    (hbr : ⁅X,Y⁆ = a • Y) (ha : X a = 0) (ht : Transcendental k a) :
    LinearIndependent k
      (fun n : ℕ => (fun Z : Derivation k F F => ⁅X,Z⁆)^[n] Y) := by
  simpa only [adjoint_iterates X Y a hbr ha] using
    power_multiples_linearIndependent Y hY a ht

/-- Any Lie algebra containing this adjoint orbit is infinite dimensional. -/
theorem not_finiteDimensional_of_transcendental_eigenvalue
    (A : LieSubalgebra k (Derivation k F F))
    (X Y : Derivation k F F) (hX : X ∈ A) (hYmem : Y ∈ A) (hY : Y ≠ 0)
    (a : F) (hbr : ⁅X,Y⁆ = a • Y) (ha : X a = 0) (ht : Transcendental k a) :
    ¬ FiniteDimensional k A := by
  intro hfin
  let := hfin
  have hm (n : ℕ) : (fun Z : Derivation k F F => ⁅X,Z⁆)^[n] Y ∈ A := by
    induction n with
    | zero => exact hYmem
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact A.lie_mem hX ih
  have hlin : LinearIndependent k
      (fun n : ℕ => (⟨(fun Z : Derivation k F F => ⁅X,Z⁆)^[n] Y,hm n⟩ : A)) := by
    apply LinearIndependent.of_comp A.toSubmodule.subtype
    exact adjoint_iterates_linearIndependent X Y hY a hbr ha ht
  exact Module.Finite.not_linearIndependent_of_infinite _ hlin

/-- The linear span of one adjoint orbit, over the original ground field. -/
def adjointOrbitSpan (X Y : Derivation k F F) : Submodule k (Derivation k F F) :=
  Submodule.span k (Set.range (fun n : ℕ =>
    (fun Z : Derivation k F F => ⁅X,Z⁆)^[n] Y))

theorem adjointOrbitSpan_not_finiteDimensional
    (X Y : Derivation k F F) (hY : Y ≠ 0) (a : F)
    (hbr : ⁅X,Y⁆ = a • Y) (ha : X a = 0) (ht : Transcendental k a) :
    ¬ FiniteDimensional k (adjointOrbitSpan X Y) := by
  intro hfin
  let := hfin
  have hm (n : ℕ) : (fun Z : Derivation k F F => ⁅X,Z⁆)^[n] Y ∈
      adjointOrbitSpan X Y := Submodule.subset_span ⟨n,rfl⟩
  have hlin : LinearIndependent k
      (fun n : ℕ => (⟨(fun Z : Derivation k F F => ⁅X,Z⁆)^[n] Y,hm n⟩ :
        adjointOrbitSpan X Y)) := by
    apply LinearIndependent.of_comp (adjointOrbitSpan X Y).subtype
    exact adjoint_iterates_linearIndependent X Y hY a hbr ha ht
  exact Module.Finite.not_linearIndependent_of_infinite _ hlin

/-- For an eigenvalue in the ground field the entire orbit spans just Y. -/
theorem adjointOrbitSpan_eq_span_of_base (X Y : Derivation k F F) (c : k)
    (hbr : ⁅X,Y⁆ = algebraMap k F c • Y) :
    adjointOrbitSpan X Y = Submodule.span k {Y} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro Z ⟨n,rfl⟩
    change (fun Z : Derivation k F F => ⁅X,Z⁆)^[n] Y ∈ Submodule.span k {Y}
    rw [adjoint_iterates X Y (algebraMap k F c) hbr (X.map_algebraMap c),
      ← map_pow, algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton Y))
  · apply Submodule.span_le.mpr
    intro Z hZ
    have hZ' : Z = Y := Set.mem_singleton_iff.mp hZ
    subst Z
    exact Submodule.subset_span ⟨0,rfl⟩

variable [CharZero k]

/-- For a planar rational function, not belonging to the ground field is
exactly the transcendence needed in the orbit certificate. -/
theorem rational_transcendental_of_not_base (a : ParamField k)
    (ha : ¬ ∃ c : k, algebraMap k (ParamField k) c = a) :
    Transcendental k a := by
  exact fun h => ha ((rational_isAlgebraic_iff a).mp h)

theorem rational_not_finiteDimensional
    (A : LieSubalgebra k (RationalDerivation k))
    (X Y : RationalDerivation k) (hX : X ∈ A) (hYmem : Y ∈ A) (hY : Y ≠ 0)
    (a : ParamField k) (hbr : ⁅X,Y⁆ = a • Y) (ha : X a = 0)
    (hnonconstant : ¬ ∃ c : k, algebraMap k (ParamField k) c = a) :
    ¬ FiniteDimensional k A :=
  not_finiteDimensional_of_transcendental_eigenvalue A X Y hX hYmem hY
    a hbr ha (rational_transcendental_of_not_base a hnonconstant)

/-- This special rational orbit problem has a complete finite criterion:
the nonzero orbit is finite dimensional exactly when its invariant
eigenvalue is in the ground field. -/
theorem rational_adjointOrbitSpan_finiteDimensional_iff
    (X Y : RationalDerivation k) (hY : Y ≠ 0)
    (a : ParamField k) (hbr : ⁅X,Y⁆ = a • Y) (ha : X a = 0) :
    FiniteDimensional k (adjointOrbitSpan X Y) ↔
      ∃ c : k, algebraMap k (ParamField k) c = a := by
  constructor
  · intro hfin
    by_contra hnonconstant
    exact adjointOrbitSpan_not_finiteDimensional X Y hY a hbr ha
      (rational_transcendental_of_not_base a hnonconstant) hfin
  · rintro ⟨c,hc⟩
    rw [← hc] at hbr
    rw [adjointOrbitSpan_eq_span_of_base X Y c hbr]
    infer_instance

omit [CharZero k] in
/-- Rational extension intertwines every polynomial adjoint iterate. -/
theorem rationalExtension_adjoint_iterates (X Y : PolyDer k) (n : ℕ) :
    rationalExtension ((fun Z : PolyDer k => ⁅X,Z⁆)^[n] Y) =
      (fun Z : RationalDerivation k => ⁅rationalExtension X,Z⁆)^[n]
        (rationalExtension Y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      rationalExtension_lie, ih]

/-- A completely concrete certificate for polynomial vector fields; the
eigenvalue itself may be rational. No normalized auxiliary direction or
rank assumption is required. -/
theorem polynomial_not_finiteDimensional
    (A : LieSubalgebra k (PolyDer k))
    (X Y : PolyDer k) (hX : X ∈ A) (hYmem : Y ∈ A) (hY : Y ≠ 0)
    (a : ParamField k)
    (hbr : ⁅rationalExtension X,rationalExtension Y⁆ = a • rationalExtension Y)
    (ha : rationalExtension X a = 0)
    (hnonconstant : ¬ ∃ c : k, algebraMap k (ParamField k) c = a) :
    ¬ FiniteDimensional k A := by
  intro hfin
  let := hfin
  have hm (n : ℕ) : (fun Z : PolyDer k => ⁅X,Z⁆)^[n] Y ∈ A := by
    induction n with
    | zero => exact hYmem
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact A.lie_mem hX ih
  let f : ℕ → A := fun n => ⟨(fun Z : PolyDer k => ⁅X,Z⁆)^[n] Y,hm n⟩
  have hlin : LinearIndependent k f := by
    apply LinearIndependent.of_comp
      (rationalExtensionHom.toLinearMap.comp A.toSubmodule.subtype)
    simpa only [Function.comp_def, LinearMap.comp_apply, LieHom.coe_toLinearMap,
      Submodule.subtype_apply, rationalExtensionHom, LieHom.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, f, rationalExtension_adjoint_iterates] using
      adjoint_iterates_linearIndependent (rationalExtension X) (rationalExtension Y)
        (rationalExtension_ne_zero hY) a hbr ha
        (rational_transcendental_of_not_base a hnonconstant)
  exact Module.Finite.not_linearIndependent_of_infinite f hlin

/-- The same certificate for a Lie algebra given by its polynomial
generators, with membership of both witnesses stated explicitly. -/
theorem generated_polynomial_not_finiteDimensional
    (S : Set (PolyDer k)) (X Y : PolyDer k)
    (hX : X ∈ LieSubalgebra.lieSpan k (PolyDer k) S)
    (hYmem : Y ∈ LieSubalgebra.lieSpan k (PolyDer k) S) (hY : Y ≠ 0)
    (a : ParamField k)
    (hbr : ⁅rationalExtension X,rationalExtension Y⁆ = a • rationalExtension Y)
    (ha : rationalExtension X a = 0)
    (hnonconstant : ¬ ∃ c : k, algebraMap k (ParamField k) c = a) :
    ¬ FiniteDimensional k (LieSubalgebra.lieSpan k (PolyDer k) S) :=
  polynomial_not_finiteDimensional _ X Y hX hYmem hY a hbr ha hnonconstant

end
end Closure.EigenOrbit
