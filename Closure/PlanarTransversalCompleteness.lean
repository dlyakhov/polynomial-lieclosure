module

public import Closure.PlanarStrongOrbitCompleteness
public import Closure.PlanarTransversalFiniteCheck
public import Closure.PlanarTransversalInjectivity

@[expose] public section

/-!
# Completeness of finite transverse orbit checking

A nonzero rational polynomial seed has a coordinate direction and a rational
transverse line on which its normal coefficient does not vanish. Together
with structural strong orbits and injectivity of restriction, this supplies
finite source-bound data to the factorization-free orbit checker.
-/
namespace Closure.PlanarTransversalCompleteness

noncomputable section

open Closure.Generic (PolyDer)
open Closure.PlanarPolynomial (FieldData)
open Closure.PlanarC1 (Word eval)
open Closure.PlanarTransversalOrbit
open Closure.PlanarTransversalFiniteCheck
open Closure.PlanarStrongOrbitCompleteness
open MvPolynomial (X)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

local instance completionRatFuncAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

/-- A nonzero derivation has a normal coordinate, and its normal component
is nonzero on some rational transverse line. -/
theorem exists_transverse_line (Z : PolyDer ℚ) (hZ : Z ≠ 0) :
    ∃ (i : Fin 2) (c : ℚ), slice i c (Z (X i)) ≠ 0 := by
  have hi : ∃ i : Fin 2, Z (X i) ≠ 0 := by
    by_contra h
    push Not at h
    apply hZ
    apply MvPolynomial.derivation_ext
    intro i
    simpa only [Derivation.zero_apply] using h i
  obtain ⟨i,hi⟩ := hi
  obtain ⟨c,hc⟩ := Closure.PlanarTransversalInjectivity.exists_slice_ne_zero i (Z (X i)) hi
  exact ⟨i,c,hc⟩

/-- Independence of an actual strong orbit forces the finite arithmetic
checker to accept its transverse data. -/
theorem checkPolynomial_complete_of_independent (ds : List FieldData)
    (u w : Word (Fin ds.length)) (i : Fin 2) (c : ℚ)
    (hs : slice i c ((eval ds w).value (X i)) ≠ 0)
    (hp : Parallel (eval ds w).value ⁅(eval ds u).value,(eval ds w).value⁆)
    (hc : ⁅(eval ds w).value,⁅(eval ds u).value,(eval ds w).value⁆⁆ = 0)
    (hli : LinearIndependent ℚ (fun n : ℕ =>
      (fun D : PolyDer ℚ => ⁅(eval ds u).value,D⁆)^[n] (eval ds w).value)) :
    checkPolynomial ds u w i c = true := by
  let d := eval ds u
  let z := eval ds w
  let q := data i c d z
  have hprojected :=
    (Closure.PlanarTransversalInjectivity.linearIndependent_powers_iff
      i c d.value z.value hs hp hc).mpr hli
  obtain ⟨hl,ha,hf⟩ := data_sound i c d z
  obtain ⟨hlv,hav,hfv⟩ := data_valid i c d z hs
  have hscalar : LinearIndependent ℚ (fun n : ℕ =>
      (RationalDifferential.differentialOperator ℚ q.1.value q.2.1.value ^ n)
        q.2.2.value) := by
    change LinearIndependent ℚ (fun n : ℕ =>
      (RationalDifferential.differentialOperator ℚ (data i c d z).1.value
        (data i c d z).2.1.value ^ n) (data i c d z).2.2.value)
    rw [hl,ha,hf]
    exact hprojected
  have hcheck : PlanarPolynomialOrbitBound.check q.1 q.2.1 q.2.2 = .infiniteOrbit :=
    (PlanarPolynomialOrbitBound.check_infinite_iff_linearIndependent
      q.1 q.2.1 q.2.2 hlv hav hfv (data_polynomialOrbit i c d z hs hp hc)).mpr hscalar
  have hn : Closure.PlanarDirectionTests.normalizesTest d z = true :=
    (Closure.PlanarDirectionTests.normalizesTest_eq_true_iff_determinant d z).mpr hp
  have hcomm : Closure.PlanarDirectionTests.fieldZero (z.bracket (d.bracket z)) = true := by
    apply (Closure.PlanarDirectionTests.fieldZero_eq_true_iff _).mpr
    simpa only [FieldData.bracket_value] using hc
  have hfne : q.2.2.value ≠ 0 := by
    change (data i c d z).2.2.value ≠ 0
    rw [hf]
    exact hs
  have hnum : q.2.2.numerator ≠ 0 := by
    intro hz
    exact hfne ((Closure.RationalInfinityInput.FractionData.value_eq_zero_iff q.2.2 hfv).mpr hz)
  have hzero : Closure.RationalResidueRoot.zeroTest q.2.2.numerator = false :=
    Bool.eq_false_iff.mpr (fun hz => hnum ((Closure.RationalResidueRoot.zeroTest_iff _).mp hz))
  change ((Closure.PlanarDirectionTests.normalizesTest d z &&
      Closure.PlanarDirectionTests.fieldZero (z.bracket (d.bracket z))) &&
      !Closure.RationalResidueRoot.zeroTest q.2.2.numerator &&
      (match PlanarPolynomialOrbitBound.check q.1 q.2.1 q.2.2 with
       | .infiniteOrbit => true | _ => false)) = true
  simp [hn,hcomm,hzero,hcheck]

/-- Every strong structural orbit has finite source words and a rational
transverse line accepted by the executable checker. -/
theorem strongOrbit_checkPolynomial_complete (ds : List FieldData)
    (h : StrongOrbit (Closure.PlanarPolynomialClosure.generated ds)) :
    ∃ (u w : Word (Fin ds.length)) (i : Fin 2) (c : ℚ),
      checkPolynomial ds u w i c = true := by
  obtain ⟨u,w,hw,hp,hc,hli⟩ := strongOrbit_word_witness ds h
  obtain ⟨i,c,hs⟩ := exists_transverse_line (eval ds w).value hw
  exact ⟨u,w,i,c,checkPolynomial_complete_of_independent ds u w i c hs hp hc hli⟩

/-- C3 in the full structural alternative is now a finite arithmetic
check, with no supplied infinite-independence proof or place certificate. -/
theorem infinite_has_finite_c3_alternative (ds : List FieldData)
    (hinf : ¬ FiniteDimensional ℚ (Closure.PlanarPolynomialClosure.generated ds)) :
    Closure.PlanarUnifiedCertificate.Valid ds .c1 ∨
      Closure.PlanarUnifiedCertificate.Valid ds .c2 ∨
      (∃ (u w : Word (Fin ds.length)) (i : Fin 2) (c : ℚ),
        checkPolynomial ds u w i c = true) ∨
      Closure.PlanarUnifiedCertificate.Valid ds .c4 := by
  rcases infinite_has_strong_alternative ds hinf with h1 | h2 | h3 | h4
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl (strongOrbit_checkPolynomial_complete ds h3)))
  · exact Or.inr (Or.inr (Or.inr h4))

end
end Closure.PlanarTransversalCompleteness
