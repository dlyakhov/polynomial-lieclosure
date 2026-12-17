module

public import Closure.PlanarUnifiedCertificate
public import Closure.RationalExecutableDecision
public import Closure.TangentRationalExtension
public import Closure.PlanarCoordinateSwap

@[expose] public section

/-! Stage38C: transverse restriction of a commuting collinear adjoint orbit.
This module is a proposed kernel layer. It deliberately uses a rational
function solver that was already accepted, instead of postulating a
computable generator of the full first-integral field. -/
namespace Closure.PlanarTransversalOrbit
open Closure.Generic (PolyDer ParamField parameterEmbedding rationalCoefficients genericPoint)
open Closure.Tangent (rationalExtension rationalExtension_lie rationalExtension_genericPoint)
open Closure.PlanarPolynomial (FieldData BivariateData polynomialValue)
open Closure.PlanarC1 (Word eval)
open Closure.RationalInfinityInput (FractionData)
open MvPolynomial (X pderiv)
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

/-- The second coordinate complementary to the normal coordinate. -/
def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

noncomputable section
local instance sliceRatFuncAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ
abbrev parameterFieldAlgebra (k : Type*) [Field k] : Algebra k (ParamField k) := inferInstance
local instance paramAlgebra : Algebra ℚ (ParamField ℚ) := parameterFieldAlgebra ℚ

abbrev P2 := Closure.Generic.Poly ℚ
abbrev D2 := PolyDer ℚ
abbrev RF := RatFunc ℚ

/-- Substitution along the line x_i=c, with the other coordinate t. -/
def slice (i : Fin 2) (c : ℚ) : P2 →ₐ[ℚ] RF :=
  MvPolynomial.aeval (fun j : Fin 2 => if j = i then algebraMap ℚ RF c else RatFunc.X)

@[simp] theorem slice_X_normal (i : Fin 2) (c : ℚ) :
    slice i c (X i) = algebraMap ℚ RF c := by simp [slice]
@[simp] theorem other_ne (i : Fin 2) : other i ≠ i := by fin_cases i <;> decide
@[simp] theorem slice_X_tangent (i : Fin 2) (c : ℚ) :
    slice i c (X (other i)) = RatFunc.X := by simp [slice]

/-- Restriction of a polynomial field coefficient is still polynomial in the
remaining variable, even though the target is the rational function field. -/
theorem slice_polynomial (i : Fin 2) (c : ℚ) (p : P2) :
    ∃ q : Polynomial ℚ, algebraMap (Polynomial ℚ) RF q = slice i c p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, by simp [slice, RatFunc.algebraMap_eq_C]⟩
  | add p q hp hq =>
      obtain ⟨p', hp'⟩ := hp
      obtain ⟨q', hq'⟩ := hq
      exact ⟨p' + q', by simp [hp', hq']⟩
  | mul_X p j hp =>
      obtain ⟨p', hp'⟩ := hp
      by_cases hj : j = i
      · subst j
        exact ⟨p' * Polynomial.C c, by simp [hp', RatFunc.algebraMap_eq_C]⟩
      · refine ⟨p' * Polynomial.X, ?_⟩
        rw [map_mul, RatFunc.algebraMap_X, hp', map_mul]
        congr 1
        simp [slice, hj]

theorem slice_derivative (i : Fin 2) (c : ℚ) (p : P2) :
    slice i c (pderiv (other i) p) =
      RationalDifferential.derivative ℚ (slice i c p) := by
  have hconst (a : ℚ) : RationalDifferential.derivative ℚ (a : RF) = 0 := by
    simpa using (RationalDifferential.derivative ℚ).map_algebraMap a
  induction p using MvPolynomial.induction_on with
  | C a => simp [slice,hconst]
  | add f g hf hg => simp [hf,hg]
  | mul_X f j hf =>
      simp only [MvPolynomial.pderiv_mul, map_mul, map_add,
        Derivation.leibniz, smul_eq_mul, hf]
      fin_cases i <;> fin_cases j <;>
        simp [other,slice,hconst]

/-- A polynomial derivation evaluated in the two coordinate orientations. -/
theorem action_axes (i : Fin 2) (D : D2) (f : P2) :
    D f = D (X i) * pderiv i f + D (X (other i)) * pderiv (other i) f := by
  fin_cases i <;> simpa [other,add_comm] using (Closure.Generic.derivation_apply_two D f)

/-- The projection used in the finite certificate is linear, not an assumed
embedding of the whole two-variable rational function field. -/
def projection (i : Fin 2) (c : ℚ) : D2 →ₗ[ℚ] RF where
  toFun W := slice i c (W (X i))
  map_add' U W := by simp
  map_smul' r W := by simp

/-- Collinearity is the polynomial cross product, with either orientation. -/
def Parallel (Z W : D2) : Prop := Closure.Generic.polynomialDeterminant Z W = 0

theorem parallel_axes (i : Fin 2) {Z W : D2} (h : Parallel Z W) :
    Z (X i) * W (X (other i)) = Z (X (other i)) * W (X i) := by
  change Z (X 0) * W (X 1) - Z (X 1) * W (X 0) = 0 at h
  have he := sub_eq_zero.mp h
  fin_cases i
  · simpa [other] using he
  · simpa [other] using he.symm

/-- Collinearity can be interpreted in the actual rational function field. -/
theorem parallel_scalar (i : Fin 2) (Z W : D2) (hp : Z (X i) ≠ 0)
    (h : Parallel Z W) :
    ∃ f : ParamField ℚ, rationalExtension W = f • rationalExtension Z := by
  let p := rationalCoefficients Z i
  let g := rationalCoefficients W i
  have hp' : p ≠ 0 := by
    intro h0
    apply hp
    apply Closure.Generic.parameterEmbedding_injective ℚ
    simpa [p,rationalCoefficients] using h0
  let f := g / p
  refine ⟨f,?_⟩
  have hcomp (j : Fin 2) : rationalCoefficients W j = f * rationalCoefficients Z j := by
    by_cases hj : j = i
    · subst j
      exact (div_mul_cancel₀ g hp').symm
    · have hj' : j = other i := by
        fin_cases i <;> fin_cases j <;> simp [other] at hj ⊢
      subst j
      have he := congrArg (parameterEmbedding ℚ) (parallel_axes i h)
      simp only [map_mul] at he
      change p * rationalCoefficients W (other i) =
        rationalCoefficients Z (other i) * g at he
      change rationalCoefficients W (other i) = (g / p) * rationalCoefficients Z (other i)
      field_simp [hp']
      linear_combination he
  unfold rationalExtension
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hcomp j,mul_smul]

/-- An orbit vector in the scalar constants space is parallel and commutes
with its seed direction. -/
theorem scalar_properties (Z W : D2) (f : ParamField ℚ)
    (hf : rationalExtension W = f • rationalExtension Z)
    (hz : rationalExtension Z f = 0) : Parallel Z W ∧ ⁅Z,W⁆ = 0 := by
  constructor
  · unfold Parallel Closure.Generic.polynomialDeterminant
    apply Closure.Generic.parameterEmbedding_injective ℚ
    have h0 := congrArg (fun T : Closure.Tangent.RationalDerivation ℚ => T (genericPoint ℚ 0)) hf
    have h1 := congrArg (fun T : Closure.Tangent.RationalDerivation ℚ => T (genericPoint ℚ 1)) hf
    simp only [rationalExtension_genericPoint, Derivation.smul_apply,smul_eq_mul,
      rationalCoefficients] at h0 h1
    simp only [map_sub,map_mul,map_zero,h0,h1]
    ring
  · apply Closure.Tangent.rationalExtension_injective
    rw [rationalExtension_lie, hf, Closure.Tangent.derivation_bracket_smul_right,hz]
    simp

/-- The two finite bracket tests force invariance of the scalar constants
space. No infinite commutation assumption is supplied as certificate data. -/
theorem orbit_properties (i : Fin 2) (D Z : D2) (hp : Z (X i) ≠ 0)
    (hpar : Parallel Z ⁅D,Z⁆) (hcom : ⁅Z,⁅D,Z⁆⁆ = 0) (m : ℕ) :
    Parallel Z ((fun W : D2 => ⁅D,W⁆)^[m] Z) ∧
      ⁅Z,(fun W : D2 => ⁅D,W⁆)^[m] Z⁆ = 0 := by
  obtain ⟨a,ha⟩ := parallel_scalar i Z ⁅D,Z⁆ hp hpar
  have hn : ⁅rationalExtension D,rationalExtension Z⁆ = a • rationalExtension Z := by
    rw [← rationalExtension_lie,ha]
  have hZ : Z ≠ 0 := by intro h; exact hp (by simp [h])
  have hz0 : rationalExtension Z a = 0 := by
    have h := congrArg (rationalExtension (k := ℚ)) hcom
    rw [rationalExtension_lie,ha,Closure.Tangent.derivation_bracket_smul_right] at h
    have hh : rationalExtension Z a • rationalExtension Z = 0 := by simpa using h
    exact (smul_eq_zero.mp hh).resolve_right (Closure.Tangent.rationalExtension_ne_zero hZ)
  have hex (n : ℕ) : ∃ f : ParamField ℚ,
      rationalExtension ((fun W : D2 => ⁅D,W⁆)^[n] Z) = f • rationalExtension Z ∧
      rationalExtension Z f = 0 := by
    induction n with
    | zero => exact ⟨1,by simp,by simp⟩
    | succ n ih =>
        obtain ⟨f,hf,hzf⟩ := ih
        refine ⟨rationalExtension D f + a*f,?_,?_⟩
        · rw [Function.iterate_succ_apply', rationalExtension_lie,hf,
            Closure.Tangent.normalizer_tangent_action _ _ _ _ hn]
        · have hh := Closure.Tangent.normalizer_preserves_constants
            (rationalExtension Z) (rationalExtension D) a hn
            (u := f) hzf
          change rationalExtension Z (rationalExtension D f) = 0 at hh
          simp [Derivation.leibniz,hh,hz0,hzf]
  obtain ⟨f,hf,hzf⟩ := hex m
  exact scalar_properties Z _ f hf hzf

/-- Numerators before restriction; they depend only on the original pair. -/
def denominator (i : Fin 2) (Z : D2) : P2 := Z (X i)^2

def lambdaNumerator (i : Fin 2) (D Z : D2) : P2 :=
  Z (X i) * (Z (X i) * D (X (other i)) - D (X i) * Z (X (other i)))

def alphaNumerator (i : Fin 2) (D Z : D2) : P2 :=
  D (X i) * Z (Z (X i)) - Z (X i) * Z (D (X i))

/-- Eliminate the derivative in the normal direction using the two exact
identities. This polynomial identity is valid even at zeros of the seed. -/
theorem polynomial_recurrence (i : Fin 2) (D Z W : D2)
    (hp : Parallel Z W) (hc : ⁅Z,W⁆ = 0) :
    denominator i Z * (⁅D,W⁆ : D2) (X i) =
      lambdaNumerator i D Z * pderiv (other i) (W (X i)) +
      alphaNumerator i D Z * W (X i) := by
  have hpar := parallel_axes i hp
  have hcom := congrArg (fun E : D2 => E (X i)) hc
  simp only [Derivation.commutator_apply,Derivation.zero_apply] at hcom
  rw [action_axes i Z (W (X i)),action_axes i W (Z (X i))] at hcom
  unfold denominator lambdaNumerator alphaNumerator
  rw [Derivation.commutator_apply,action_axes i D (W (X i)),
    action_axes i W (D (X i)),action_axes i Z (Z (X i)),action_axes i Z (D (X i))]
  linear_combination Z (X i) * D (X i) * hcom +
    (D (X i) * pderiv (other i) (Z (X i)) -
      Z (X i) * pderiv (other i) (D (X i))) * hpar

/-- The actual rational action after specialization. -/
def lam (i : Fin 2) (c : ℚ) (D Z : D2) : RF :=
  slice i c (lambdaNumerator i D Z) / slice i c (denominator i Z)
def alpha (i : Fin 2) (c : ℚ) (D Z : D2) : RF :=
  slice i c (alphaNumerator i D Z) / slice i c (denominator i Z)

theorem projection_step (i : Fin 2) (c : ℚ) (D Z W : D2)
    (hs : slice i c (Z (X i)) ≠ 0)
    (hp : Parallel Z W) (hc : ⁅Z,W⁆ = 0) :
    projection i c ⁅D,W⁆ = RationalDifferential.differentialOperator ℚ
      (lam i c D Z) (alpha i c D Z) (projection i c W) := by
  have he := congrArg (slice i c) (polynomial_recurrence i D Z W hp hc)
  simp only [map_mul,map_add,slice_derivative] at he
  have hb : slice i c (denominator i Z) ≠ 0 := by
    simp [denominator,hs]
  change slice i c ((⁅D,W⁆ : D2) (X i)) = _
  simp only [RationalDifferential.differentialOperator_apply,lam,alpha,projection,
    LinearMap.coe_mk,AddHom.coe_mk]
  calc
    slice i c ((⁅D,W⁆ : D2) (X i)) =
        (slice i c (lambdaNumerator i D Z) * RationalDifferential.derivative ℚ (slice i c (W (X i))) +
          slice i c (alphaNumerator i D Z) * slice i c (W (X i))) / slice i c (denominator i Z) :=
      (eq_div_iff hb).2 (by simpa only [mul_comm] using he)
    _ = _ := by ring

/-- Projection intertwines the entire orbit, derived from just the two
finite initial bracket conditions. -/
theorem projection_powers (i : Fin 2) (c : ℚ) (D Z : D2)
    (hs : slice i c (Z (X i)) ≠ 0)
    (hp : Parallel Z ⁅D,Z⁆) (hc : ⁅Z,⁅D,Z⁆⁆ = 0) (m : ℕ) :
    projection i c ((fun W : D2 => ⁅D,W⁆)^[m] Z) =
      (RationalDifferential.differentialOperator ℚ (lam i c D Z) (alpha i c D Z)^m)
        (projection i c Z) := by
  have hz : Z (X i) ≠ 0 := by intro h; exact hs (by simp [h])
  induction m with
  | zero => rfl
  | succ m ih =>
      obtain ⟨hpar,hcomm⟩ := orbit_properties i D Z hz hp hc m
      rw [Function.iterate_succ_apply',projection_step i c D Z _ hs hpar hcomm,
        ih,pow_succ',Module.End.mul_apply]

/-- Every iterate of the transverse rational operator is polynomial.
The operator need not preserve the whole polynomial ring. -/
theorem orbit_polynomial (i : Fin 2) (c : ℚ) (D Z : D2)
    (hs : slice i c (Z (X i)) ≠ 0)
    (hp : Parallel Z ⁅D,Z⁆) (hc : ⁅Z,⁅D,Z⁆⁆ = 0) (m : ℕ) :
    ∃ q : Polynomial ℚ, algebraMap (Polynomial ℚ) RF q =
      (RationalDifferential.differentialOperator ℚ (lam i c D Z) (alpha i c D Z)^m)
        (projection i c Z) := by
  obtain ⟨q,hq⟩ := slice_polynomial i c (((fun W : D2 => ⁅D,W⁆)^[m] Z) (X i))
  exact ⟨q,hq.trans (projection_powers i c D Z hs hp hc m)⟩

/-- Accepted univariate negative decision supplies a source-bound C3.
The supplied fraction equalities can be proved by coefficient arithmetic;
no independence of an infinite sequence is required from the caller. -/
theorem rationalSlice_sound (ds : List FieldData) (u w : Word (Fin ds.length))
    (i : Fin 2) (c : ℚ) (qs : List Closure.RationalFiniteInput.Place)
    (l a f : FractionData)
    (hs : slice i c ((eval ds w).value (X i)) ≠ 0)
    (hp : Parallel (eval ds w).value ⁅(eval ds u).value,(eval ds w).value⁆)
    (hc : ⁅(eval ds w).value,⁅(eval ds u).value,(eval ds w).value⁆⁆ = 0)
    (hl : l.value = lam i c (eval ds u).value (eval ds w).value)
    (ha : a.value = alpha i c (eval ds u).value (eval ds w).value)
    (hf : f.value = projection i c (eval ds w).value)
    (hcheck : RationalExecutable.check qs l a f = .infiniteOrbit) :
    PlanarUnifiedCertificate.Valid ds .c3 := by
  have hi := (Closure.CyclicOperators.cyclicSpan_not_finiteDimensional_iff_linearIndependent _ _).mp
    (RationalExecutable.check_eq_infiniteOrbit_sound qs l a f hcheck)
  rw [hl,ha,hf] at hi
  refine .orbitWitness (eval ds u) (eval ds w) (Closure.PlanarC1.eval_mem_generated ds u)
    (Closure.PlanarC1.eval_mem_generated ds w) ?_
  apply LinearIndependent.of_comp (projection i c)
  simpa only [Function.comp_def,projection_powers i c _ _ hs hp hc] using hi

end
end Closure.PlanarTransversalOrbit
