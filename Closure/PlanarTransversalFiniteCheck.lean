module

public import Closure.PlanarTransversalOrbit
public import Closure.PlanarCertificateVerification
public import Closure.PlanarPolynomialOrbitBound

@[expose] public section

/-! Stage38C: finite coefficient interface for the transverse orbit.
Use the already accepted exact rational orbit solver and explicit word
provenance. No supplied proof of infinite independence is used. -/
namespace Closure.PlanarTransversalFiniteCheck
open Closure.PlanarPolynomial
open Closure.PlanarC1 (Word eval)
open Closure.PlanarTransversalOrbit
open Closure.PlanarDirectionTests
open Closure.RationalInfinityInput (FractionData polynomialOfList)
open Polynomial

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Horner evaluation on a finite list, with no noncomputable polynomial instance. -/
def evaluateList (c : ℚ) : List ℚ → ℚ
  | [] => 0
  | a::as => a+c*evaluateList c as

def evaluatePolynomial (c : ℚ) (f : ℚ[X]) : ℚ :=
  evaluateList c (TriangularPolynomialSolver.coefficients f)

/-- For the x-normal chart, each row becomes a coefficient in t=y. -/
def restrictX (c : ℚ) (p : BivariateData) : ℚ[X] :=
  polynomialOfList (p.map (evaluatePolynomial c))

def restrict (i : Fin 2) (c : ℚ) (p : BivariateData) : ℚ[X] :=
  restrictX c (if i=0 then p else swapPolynomial p)

def coord (i : Fin 2) (d : FieldData) : BivariateData := if i=0 then d.p else d.q

def data (i : Fin 2) (c : ℚ) (d z : FieldData) : FractionData × FractionData × FractionData :=
  let p := coord i z
  let q := coord (other i) z
  let r := coord i d
  let s := coord (other i) d
  let b := restrict i c (mul p p)
  let l := restrict i c (mul p (sub (mul p s) (mul r q)))
  let m := restrict i c (sub (mul r (z.act p)) (mul p (z.act r)))
  (⟨l,b⟩,⟨m,b⟩,⟨restrict i c p,ExecutablePolynomial.one⟩)

def check (ds : List FieldData) (u w : Word (Fin ds.length))
    (i : Fin 2) (c : ℚ) (qs : List Closure.RationalFiniteInput.Place) : Bool :=
  let d := eval ds u
  let z := eval ds w
  let (l,a,f) := data i c d z
  normalizesTest d z && fieldZero (z.bracket (d.bracket z)) &&
    !RationalResidueRoot.zeroTest f.numerator &&
    (match RationalExecutable.check qs l a f with
     | .infiniteOrbit => true
     | _ => false)

/-- A fully finite transverse test with no irreducible-place proof in its
input. Polynomiality of the projected orbit is derived from the two bracket
tests when proving soundness. -/
def checkPolynomial (ds : List FieldData) (u w : Word (Fin ds.length))
    (i : Fin 2) (c : ℚ) : Bool :=
  let d := eval ds u
  let z := eval ds w
  let (l,a,f) := data i c d z
  normalizesTest d z && fieldZero (z.bracket (d.bracket z)) &&
    !RationalResidueRoot.zeroTest f.numerator &&
    (match PlanarPolynomialOrbitBound.check l a f with
     | .infiniteOrbit => true
     | _ => false)

noncomputable section
local instance sliceRatFuncAlgebra : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ

theorem evaluateList_eq (c : ℚ) (cs : List ℚ) :
    evaluateList c cs = (polynomialOfList cs).eval c := by
  induction cs with
  | nil => simp [evaluateList]
  | cons a as ih => simp [evaluateList,ih,PlanarCertificateVerification.polynomialOfList_cons]

theorem evaluatePolynomial_eq (c : ℚ) (f : ℚ[X]) :
    evaluatePolynomial c f = f.eval c := by
  rw [evaluatePolynomial,evaluateList_eq,TriangularPolynomialSolver.polynomialOfList_coefficients]

/-- The one-variable polynomial embedding agrees with the t coordinate. -/
theorem embed_slice (c : ℚ) (f : ℚ[X]) :
    slice 0 c (Closure.TriangularPolynomial.embedX f) = algebraMap ℚ RF (f.eval c) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf,hg]
  | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [slice,Closure.TriangularPolynomial.embedX_C,Closure.TriangularPolynomial.embedX_X]

/-- Coefficient rows give the restriction homomorphism in the x-normal chart. -/
theorem restrictX_sound (c : ℚ) (p : BivariateData) :
    algebraMap ℚ[X] RF (restrictX c p) = slice 0 c (polynomialValue p) := by
  induction p with
  | nil => simp [restrictX,polynomialValue,decode]
  | cons f p ih =>
      have he : restrictX c (f::p) = Polynomial.C (evaluatePolynomial c f) +
          Polynomial.X * restrictX c p := by
        simp [restrictX,PlanarCertificateVerification.polynomialOfList_cons]
      rw [he]
      simp only [map_add,map_mul,polynomialValue,decode_cons,
        equivMvPolynomial_C,Polynomial.Bivariate.equivMvPolynomial_X]
      rw [embed_slice,evaluatePolynomial_eq]
      change algebraMap ℚ[X] RF (Polynomial.C (Polynomial.eval c f)) + _ = _
      have hX : algebraMap ℚ[X] RF (Polynomial.X : ℚ[X]) = RatFunc.X := rfl
      simp only [polynomialValue] at ih
      rw [hX, ← ih]
      simp [slice,RatFunc.algebraMap_eq_C]

theorem swap_slice (c : ℚ) (p : Closure.Generic.Poly ℚ) :
    slice 0 c (swapHom p) = slice 1 c p := by
  have he : (slice 0 c).comp swapHom = slice 1 c := by
    ext i
    fin_cases i <;> simp [slice,swapHom]
  exact AlgHom.congr_fun he p

theorem restrict_sound (i : Fin 2) (c : ℚ) (p : BivariateData) :
    algebraMap ℚ[X] RF (restrict i c p) = slice i c (polynomialValue p) := by
  fin_cases i
  · simpa [restrict] using restrictX_sound c p
  · simp [restrict,restrictX_sound,polynomialValue_swapPolynomial,swap_slice]

@[simp] theorem coord_sound (i : Fin 2) (d : FieldData) :
    polynomialValue (coord i d) = d.value (MvPolynomial.X i) := by
  fin_cases i <;> simp [coord]

theorem data_sound (i : Fin 2) (c : ℚ) (d z : FieldData) :
    (data i c d z).1.value = lam i c d.value z.value ∧
    (data i c d z).2.1.value = alpha i c d.value z.value ∧
    (data i c d z).2.2.value = projection i c z.value := by
  simp [data,FractionData.value,lam,alpha,projection,lambdaNumerator,alphaNumerator,
    denominator,restrict_sound,pow_two]

/-- A transverse line makes all three supplied fractions valid. -/
theorem data_valid (i : Fin 2) (c : ℚ) (d z : FieldData)
    (hs : slice i c (z.value (MvPolynomial.X i)) ≠ 0) :
    (data i c d z).1.Valid ∧ (data i c d z).2.1.Valid ∧
      (data i c d z).2.2.Valid := by
  have hb : restrict i c (mul (coord i z) (coord i z)) ≠ 0 := by
    intro hz
    have he := congrArg (algebraMap ℚ[X] RF) hz
    have hh : slice i c (z.value (MvPolynomial.X i)) *
        slice i c (z.value (MvPolynomial.X i)) = 0 := by
      simpa only [restrict_sound, polynomialValue_mul, coord_sound, map_mul, map_zero] using he
    exact mul_ne_zero hs hs hh
  simpa only [data, FractionData.Valid, ExecutablePolynomial.one_eq] using
    (show restrict i c (mul (coord i z) (coord i z)) ≠ 0 ∧
      restrict i c (mul (coord i z) (coord i z)) ≠ 0 ∧ (1 : ℚ[X]) ≠ 0 from
      ⟨hb,hb,one_ne_zero⟩)

/-- The two exact bracket tests imply polynomiality of every scalar iterate. -/
theorem data_polynomialOrbit (i : Fin 2) (c : ℚ) (d z : FieldData)
    (hs : slice i c (z.value (MvPolynomial.X i)) ≠ 0)
    (hp : Parallel z.value ⁅d.value,z.value⁆)
    (hc : ⁅z.value,⁅d.value,z.value⁆⁆ = 0) :
    PlanarPolynomialOrbitBound.PolynomialOrbit
      (RationalDifferential.differentialOperator ℚ (data i c d z).1.value
        (data i c d z).2.1.value) (data i c d z).2.2.value := by
  obtain ⟨hl,ha,hf⟩ := data_sound i c d z
  rw [hl,ha,hf]
  exact orbit_polynomial i c d.value z.value hs hp hc

/-- An accepted finite calculation is bound to the exact original input. -/
theorem check_sound (ds : List FieldData) (u w : Word (Fin ds.length))
    (i : Fin 2) (c : ℚ) (qs : List Closure.RationalFiniteInput.Place)
    (h : check ds u w i c qs = true) : PlanarUnifiedCertificate.Valid ds .c3 := by
  let d := eval ds u
  let z := eval ds w
  let q := data i c d z
  have he : ((normalizesTest d z = true ∧ fieldZero (z.bracket (d.bracket z)) = true) ∧
      RationalResidueRoot.zeroTest q.2.2.numerator = false) ∧
      (match RationalExecutable.check qs q.1 q.2.1 q.2.2 with
       | .infiniteOrbit => true | _ => false) = true := by
    dsimp only [q, d, z]
    cases hr : RationalExecutable.check qs
        (data i c (eval ds u) (eval ds w)).1
        (data i c (eval ds u) (eval ds w)).2.1
        (data i c (eval ds u) (eval ds w)).2.2 <;>
      simpa only [check, Bool.and_eq_true, Bool.not_eq_true_eq_eq_false, hr] using h
  obtain ⟨⟨⟨hn,hc⟩,hs⟩,hcheck⟩ := he
  have hcheck' : RationalExecutable.check qs q.1 q.2.1 q.2.2 = .infiniteOrbit := by
    cases hq : RationalExecutable.check qs q.1 q.2.1 q.2.2 <;> simp_all
  have hnr : q.2.2.numerator ≠ 0 := by
    intro hz
    have ht := (RationalResidueRoot.zeroTest_iff q.2.2.numerator).mpr hz
    simp [ht] at hs
  have hs' : slice i c (z.value (MvPolynomial.X i)) ≠ 0 := by
    intro hz
    apply hnr
    apply RatFunc.algebraMap_injective ℚ
    simpa [q,data,restrict_sound] using hz
  obtain ⟨hl,ha,hf⟩ := data_sound i c d z
  apply rationalSlice_sound ds u w i c qs q.1 q.2.1 q.2.2 hs'
  · exact (normalizesTest_eq_true_iff_determinant d z).mp hn
  · simpa [FieldData.bracket_value] using (fieldZero_eq_true_iff _).mp hc
  · exact hl
  · exact ha
  · exact hf
  · exact hcheck'

/-- The finite polynomial-orbit checker proves a C3 witness for the original
input without any supplied infinite statement or irreducible-place proof. -/
theorem checkPolynomial_sound (ds : List FieldData) (u w : Word (Fin ds.length))
    (i : Fin 2) (c : ℚ) (h : checkPolynomial ds u w i c = true) :
    PlanarUnifiedCertificate.Valid ds .c3 := by
  let d := eval ds u
  let z := eval ds w
  let q := data i c d z
  have he : ((normalizesTest d z = true ∧ fieldZero (z.bracket (d.bracket z)) = true) ∧
      RationalResidueRoot.zeroTest q.2.2.numerator = false) ∧
      (match PlanarPolynomialOrbitBound.check q.1 q.2.1 q.2.2 with
       | .infiniteOrbit => true | _ => false) = true := by
    dsimp only [q, d, z]
    cases hr : PlanarPolynomialOrbitBound.check
        (data i c (eval ds u) (eval ds w)).1
        (data i c (eval ds u) (eval ds w)).2.1
        (data i c (eval ds u) (eval ds w)).2.2 <;>
      simpa only [checkPolynomial, Bool.and_eq_true, Bool.not_eq_true_eq_eq_false, hr] using h
  obtain ⟨⟨⟨hn,hc⟩,hs⟩,hcheck⟩ := he
  have hcheck' : PlanarPolynomialOrbitBound.check q.1 q.2.1 q.2.2 = .infiniteOrbit := by
    cases hq : PlanarPolynomialOrbitBound.check q.1 q.2.1 q.2.2 <;> simp_all
  have hnr : q.2.2.numerator ≠ 0 := by
    intro hz
    have ht := (RationalResidueRoot.zeroTest_iff q.2.2.numerator).mpr hz
    simp [ht] at hs
  have hs' : slice i c (z.value (MvPolynomial.X i)) ≠ 0 := by
    intro hz
    apply hnr
    apply RatFunc.algebraMap_injective ℚ
    simpa [q,data,restrict_sound] using hz
  have hp : Parallel z.value ⁅d.value,z.value⁆ :=
    (normalizesTest_eq_true_iff_determinant d z).mp hn
  have hc' : ⁅z.value,⁅d.value,z.value⁆⁆ = 0 := by
    simpa only [FieldData.bracket_value] using (fieldZero_eq_true_iff _).mp hc
  have hpoly := data_polynomialOrbit i c d z hs' hp hc'
  have hi := (Closure.CyclicOperators.cyclicSpan_not_finiteDimensional_iff_linearIndependent _ _).mp
    (PlanarPolynomialOrbitBound.check_infinite_sound q.1 q.2.1 q.2.2 hpoly hcheck')
  obtain ⟨hl,ha,hf⟩ := data_sound i c d z
  change LinearIndependent ℚ (fun n : ℕ =>
    (RationalDifferential.differentialOperator ℚ (data i c d z).1.value
      (data i c d z).2.1.value ^ n) (data i c d z).2.2.value) at hi
  rw [hl,ha,hf] at hi
  refine .orbitWitness (eval ds u) (eval ds w) (Closure.PlanarC1.eval_mem_generated ds u)
    (Closure.PlanarC1.eval_mem_generated ds w) ?_
  apply LinearIndependent.of_comp (projection i c)
  change LinearIndependent ℚ (fun n : ℕ =>
    projection i c ((fun E : D2 => ⁅d.value,E⁆)^[n] z.value))
  simpa only [projection_powers i c d.value z.value hs' hp hc'] using hi

end
end Closure.PlanarTransversalFiniteCheck
