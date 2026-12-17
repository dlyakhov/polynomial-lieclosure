module

public import Closure.GenericTaylor
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section

/-!
# Independent rational parameters and their partial derivatives

The parameter field is the actual fraction field of a bivariate polynomial
ring.  Partial derivatives are constructed by the universal property of
localization, using the algebra of dual numbers.
-/

namespace Closure.Generic

noncomputable section

variable (k : Type*) [Field k]

abbrev ParamRing := Poly k
abbrev ParamField := FractionRing (ParamRing k)

def genericPoint (i : Fin 2) : ParamField k :=
  algebraMap (ParamRing k) (ParamField k) (MvPolynomial.X i)

def parameterEmbedding : ParamRing k →ₐ[k] ParamField k :=
  IsScalarTower.toAlgHom k (ParamRing k) (ParamField k)

theorem parameterEmbedding_injective : Function.Injective (parameterEmbedding k) :=
  IsFractionRing.injective (ParamRing k) (ParamField k)

def parameterDual (i : Fin 2) : ParamRing k →ₐ[k]
    TrivSqZeroExt (ParamField k) (ParamField k) :=
  MvPolynomial.aeval (fun j => TrivSqZeroExt.inl (genericPoint k j) +
    TrivSqZeroExt.inr (if j = i then 1 else 0))

theorem parameterDual_fst (i : Fin 2) (f : ParamRing k) :
    (parameterDual k i f).fst = parameterEmbedding k f := by
  have he : (TrivSqZeroExt.fstHom k (ParamField k) (ParamField k)).comp
      (parameterDual k i) = parameterEmbedding k := by
    apply MvPolynomial.algHom_ext
    intro j
    change (parameterDual k i (MvPolynomial.X j)).fst = _
    unfold parameterDual
    rw [MvPolynomial.aeval_X]
    simp [genericPoint, parameterEmbedding]
  exact AlgHom.congr_fun he f

theorem parameterDual_units (i : Fin 2) (f : nonZeroDivisors (ParamRing k)) :
    IsUnit (parameterDual k i f) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, parameterDual_fst]
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hf : (f : ParamRing k) = 0 := (parameterEmbedding_injective k)
    (by simpa using hz)
  exact (nonZeroDivisors.ne_zero f.property) hf

def parameterDualLift (i : Fin 2) : ParamField k →ₐ[k]
    TrivSqZeroExt (ParamField k) (ParamField k) :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors (ParamRing k)) (S := ParamField k)
    (f := parameterDual k i) (parameterDual_units k i)

@[simp] theorem parameterDualLift_embedding (i : Fin 2) (f : ParamRing k) :
    parameterDualLift k i (parameterEmbedding k f) = parameterDual k i f := by
  exact IsLocalization.lift_eq (M := nonZeroDivisors (ParamRing k)) (S := ParamField k) (parameterDual_units k i) f

theorem parameterDualLift_fst (i : Fin 2) (a : ParamField k) :
    (parameterDualLift k i a).fst = a := by
  have he : (TrivSqZeroExt.fstHom k (ParamField k) (ParamField k)).toRingHom.comp
      (parameterDualLift k i).toRingHom = RingHom.id (ParamField k) := by
    apply IsLocalization.ringHom_ext (M := nonZeroDivisors (ParamRing k))
    apply RingHom.ext
    intro f
    change (parameterDualLift k i (parameterEmbedding k f)).fst = parameterEmbedding k f
    rw [parameterDualLift_embedding, parameterDual_fst]
  exact RingHom.congr_fun he a

/-- Differentiation with respect to the independent parameter `p_i`. -/
def parameterPartial (i : Fin 2) : Derivation k (ParamField k) (ParamField k) where
  toFun a := (parameterDualLift k i a).snd
  map_add' a b := by simp
  map_smul' c a := by simp
  map_one_eq_zero' := by simp
  leibniz' a b := by
    simp [TrivSqZeroExt.snd_mul, parameterDualLift_fst, smul_eq_mul, mul_comm]

@[simp] theorem parameterPartial_genericPoint (i j : Fin 2) :
    parameterPartial k i (genericPoint k j) = if j = i then 1 else 0 := by
  change (parameterDualLift k i (parameterEmbedding k (MvPolynomial.X j))).snd = _
  rw [parameterDualLift_embedding]
  unfold parameterDual
  rw [MvPolynomial.aeval_X]
  simp

theorem parameterPartial_embedding (i : Fin 2) (f : ParamRing k) :
    parameterPartial k i (parameterEmbedding k f) =
      parameterEmbedding k (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
      have hc : parameterEmbedding k (MvPolynomial.C a) = algebraMap k (ParamField k) a :=
        (parameterEmbedding k).commutes a
      rw [hc]
      simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f j hf =>
      have hx : parameterPartial k i (parameterEmbedding k (MvPolynomial.X j)) =
          parameterEmbedding k (MvPolynomial.pderiv i (MvPolynomial.X j)) := by
        change parameterPartial k i (genericPoint k j) = _
        rw [parameterPartial_genericPoint]
        fin_cases i <;> fin_cases j <;> simp
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, hf, hx, map_add]

end
end Closure.Generic
