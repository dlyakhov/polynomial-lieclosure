module

public import Closure.TangentIdeal
public import Closure.TangentIdealGeneration
public import Mathlib.Algebra.Lie.OfAssociative

@[expose] public section

/-!
# The induced action on tangent coefficient functions

For a nonzero normalized V the normalizing coefficient is unique. The
operators f ↦ X(f)+a_X f form an actual Lie algebra representation, and
intertwine multiplication by V with the adjoint action on tangent fields.
-/

namespace Closure.Tangent

noncomputable section

open Closure.Generic

variable {k : Type*} [Field k]

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

def normalizingCoefficient (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (D : A) : Poly k := (hnorm D D.property).choose

theorem normalizingCoefficient_spec (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (D : A) :
    ⁅(D : PolyDer k),V⁆ = normalizingCoefficient A V hnorm D • V :=
  (hnorm D D.property).choose_spec

theorem normalizingCoefficient_add (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V) (D E : A) :
    normalizingCoefficient A V hnorm (D+E) =
      normalizingCoefficient A V hnorm D + normalizingCoefficient A V hnorm E := by
  apply normalizer_coefficient_unique hV (normalizingCoefficient_spec A V hnorm (D+E))
  have he : ⁅(D : PolyDer k)+(E : PolyDer k),V⁆ =
      ⁅(D : PolyDer k),V⁆ + ⁅(E : PolyDer k),V⁆ := by
    apply Derivation.ext
    intro f
    simp only [Derivation.commutator_apply, Derivation.add_apply, map_add]
    ring
  change ⁅(D : PolyDer k)+(E : PolyDer k),V⁆ = _
  rw [he, normalizingCoefficient_spec A V hnorm D,
    normalizingCoefficient_spec A V hnorm E, add_smul]

theorem normalizingCoefficient_smul (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V) (c : k) (D : A) :
    normalizingCoefficient A V hnorm (c • D) = c • normalizingCoefficient A V hnorm D := by
  apply normalizer_coefficient_unique hV (normalizingCoefficient_spec A V hnorm (c • D))
  have he : ⁅c • (D : PolyDer k),V⁆ = c • ⁅(D : PolyDer k),V⁆ := by
    apply Derivation.ext
    intro f
    simp [Derivation.commutator_apply, Derivation.smul_apply, smul_sub]
  change ⁅c • (D : PolyDer k),V⁆ = _
  rw [he, normalizingCoefficient_spec A V hnorm D, smul_assoc]

theorem normalizingCoefficient_lie (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V) (D E : A) :
    normalizingCoefficient A V hnorm ⁅D,E⁆ =
      D.val (normalizingCoefficient A V hnorm E) -
        E.val (normalizingCoefficient A V hnorm D) :=
  normalizer_coefficient_unique hV (normalizingCoefficient_spec A V hnorm ⁅D,E⁆)
    (normalizer_bracket (normalizingCoefficient_spec A V hnorm D)
      (normalizingCoefficient_spec A V hnorm E))

def coefficientAction (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (D : A) : Module.End k (Poly k) :=
  D.val.toLinearMap + LinearMap.mulLeft k (normalizingCoefficient A V hnorm D)

@[simp] theorem coefficientAction_apply (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (D : A) (f : Poly k) :
    coefficientAction A V hnorm D f = D.val f + normalizingCoefficient A V hnorm D * f := rfl

theorem coefficientAction_intertwines (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (D : A) (f : Poly k) :
    ⁅(D : PolyDer k), f • V⁆ = coefficientAction A V hnorm D f • V :=
  normalizer_action (normalizingCoefficient_spec A V hnorm D) f

/-- The coefficient operators form a genuine representation of A. -/
def coefficientRepresentation (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V) : A →ₗ⁅k⁆ Module.End k (Poly k) where
  toFun := coefficientAction A V hnorm
  map_add' D E := by
    apply LinearMap.ext
    intro f
    change (D.val + E.val) f + normalizingCoefficient A V hnorm (D+E) * f =
      (D.val f + normalizingCoefficient A V hnorm D * f) +
        (E.val f + normalizingCoefficient A V hnorm E * f)
    rw [normalizingCoefficient_add A V hV hnorm]
    simp only [Derivation.add_apply]
    ring
  map_smul' c D := by
    apply LinearMap.ext
    intro f
    change (c • D.val) f + normalizingCoefficient A V hnorm (c • D) * f =
      c • (D.val f + normalizingCoefficient A V hnorm D * f)
    rw [normalizingCoefficient_smul A V hV hnorm]
    simp only [Derivation.smul_apply, smul_add, smul_mul_assoc]
  map_lie' {D E} := by
    apply LinearMap.ext
    intro f
    change coefficientAction A V hnorm ⁅D,E⁆ f =
      coefficientAction A V hnorm D (coefficientAction A V hnorm E f) -
        coefficientAction A V hnorm E (coefficientAction A V hnorm D f)
    simp only [coefficientAction_apply, normalizingCoefficient_lie A V hV hnorm,
      LieSubalgebra.coe_bracket, Derivation.commutator_apply, map_add,
      Derivation.leibniz, smul_eq_mul]
    ring

theorem coefficientAction_preserves_tangentCoefficients
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) (hnorm : NormalizedBy A V)
    (D : A) {f : Poly k} (hf : f ∈ tangentCoefficients A V) :
    coefficientAction A V hnorm D f ∈ tangentCoefficients A V :=
  tangentCoefficients_stable A V D.property (normalizingCoefficient_spec A V hnorm D) hf

theorem coefficientAction_iterates (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (D : A) (n : ℕ) (f : Poly k) :
    (fun Y : PolyDer k => ⁅(D : PolyDer k),Y⁆)^[n] (f • V) =
      ((coefficientAction A V hnorm D)^[n] f) • V := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact coefficientAction_intertwines A V hnorm D _

/-- Mixed coefficient-operator words use the same order as the adjoint words. -/
def coefficientWord (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) : List A → Poly k → Poly k
  | [], f => f
  | D :: Ds, f => coefficientAction A V hnorm D (coefficientWord A V hnorm Ds f)

theorem coefficientWord_intertwines (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (Ds : List A) (f : Poly k) :
    adWord (Ds.map (fun D : A => (D : PolyDer k))) (f • V) =
      coefficientWord A V hnorm Ds f • V := by
  induction Ds with
  | nil => rfl
  | cons D Ds ih =>
      simp only [List.map_cons, adWord, coefficientWord, ih]
      exact coefficientAction_intertwines A V hnorm D _

end
end Closure.Tangent
