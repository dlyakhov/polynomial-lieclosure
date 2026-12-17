module

public import Closure.PlanarC1ConcreteProof
public import Closure.PlanarC1AlgebraicExistence

@[expose] public section

/-!
# Executable rational Taylor data for finite C1 certificates

Every operation works on finite rational coefficient rows. The semantic
identities below connect the computed translation, homogeneous head and
chart polynomial to the actual polynomial derivations.
-/
namespace Closure.PlanarC1TaylorData

open Polynomial
open Closure.PlanarPolynomial
open Closure.Generic (Poly PolyDer)
open Closure.TriangularPolynomial (embedX)
open Closure.PlanarC1AlgebraicExistence (rationalDehom)
open MvPolynomial (homogeneousComponent)

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option Elab.async false

/-- Horner substitution of X+c in a dense coefficient list. -/
def shiftList (c : ℚ) : List ℚ → ℚ[X]
  | [] => ExecutablePolynomial.zero
  | a::as => ExecutablePolynomial.add (ExecutablePolynomial.monomial 0 a)
      (ExecutablePolynomial.mul
        (ExecutablePolynomial.add (ExecutablePolynomial.monomial 1 1)
          (ExecutablePolynomial.monomial 0 c)) (shiftList c as))

def shiftPolynomial (c : ℚ) (p : ℚ[X]) : ℚ[X] :=
  shiftList c (TriangularPolynomialSolver.coefficients p)

/-- Bivariate Horner substitution (x,y) ↦ (x+p₁,y+p₂). -/
def translatePolynomial (p : ℚ × ℚ) : BivariateData → BivariateData
  | [] => []
  | f::fs => add [shiftPolynomial p.1 f]
      (mul [ExecutablePolynomial.monomial 0 p.2,ExecutablePolynomial.one]
        (translatePolynomial p fs))

def translateField (p : ℚ × ℚ) (D : FieldData) : FieldData :=
  ⟨translatePolynomial p D.p,translatePolynomial p D.q⟩

/-- The unique possible x monomial in a fixed total degree and y row. -/
def rowHead (n j : ℕ) (f : ℚ[X]) : ℚ[X] :=
  if j ≤ n then ExecutablePolynomial.monomial (n-j) (f.coeff (n-j))
  else ExecutablePolynomial.zero

def headPolynomialAt (n : ℕ) : ℕ → BivariateData → BivariateData
  | _, [] => []
  | j, f::fs => rowHead n j f :: headPolynomialAt n (j+1) fs

def headPolynomial (n : ℕ) (p : BivariateData) : BivariateData :=
  headPolynomialAt n 0 p

def headField (n : ℕ) (D : FieldData) : FieldData :=
  ⟨headPolynomial n D.p,headPolynomial n D.q⟩

/-- Substitute (t,1), retaining an executable rational polynomial. -/
def dehom : BivariateData → ℚ[X]
  | [] => ExecutablePolynomial.zero
  | f::fs => ExecutablePolynomial.add f (dehom fs)

/-- Check every lower Taylor coefficient and the nonzero selected head. -/
def leadingCheck (point : ℚ × ℚ) (D : FieldData) (d : ℕ) : Bool :=
  ((List.range d).all fun n => PlanarDirectionTests.fieldZero
    (headField n (translateField point D))) &&
    !PlanarDirectionTests.fieldZero (headField d (translateField point D))

noncomputable section

@[simp] theorem polynomialValue_cons (f : ℚ[X]) (fs : BivariateData) :
    polynomialValue (f::fs) = embedX f + MvPolynomial.X 1 * polynomialValue fs := by
  simp only [polynomialValue,decode_cons,map_add,map_mul,
    equivMvPolynomial_C,Polynomial.Bivariate.equivMvPolynomial_X]

@[simp] theorem polynomialValue_nil : polynomialValue [] = 0 := by
  simp [polynomialValue,decode]

theorem shiftList_eq (c : ℚ) (cs : List ℚ) :
    shiftList c cs = (RationalInfinityInput.polynomialOfList cs).comp (X + C c) := by
  induction cs with
  | nil => simp [shiftList]
  | cons a as ih =>
      simp [shiftList,ih,PlanarCertificateVerification.polynomialOfList_cons,
        Polynomial.monomial_zero_left,Polynomial.monomial_one_one_eq_X]

@[simp] theorem shiftPolynomial_eq (c : ℚ) (p : ℚ[X]) :
    shiftPolynomial c p = p.comp (X+C c) := by
  rw [shiftPolynomial,shiftList_eq,TriangularPolynomialSolver.polynomialOfList_coefficients]

theorem embed_shift (p : ℚ × ℚ) (f : ℚ[X]) :
    embedX (shiftPolynomial p.1 f) =
      Generic.pointShiftHom ![p.1,p.2] (embedX f) := by
  rw [shiftPolynomial_eq]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf,hg]
  | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp

@[simp] theorem translatePolynomial_value (p : ℚ × ℚ) (f : BivariateData) :
    polynomialValue (translatePolynomial p f) =
      Generic.pointShiftHom ![p.1,p.2] (polynomialValue f) := by
  induction f with
  | nil => simp [translatePolynomial]
  | cons f fs ih =>
      simp only [translatePolynomial,polynomialValue_add,polynomialValue_mul,
        polynomialValue_cons,polynomialValue_nil,mul_zero,add_zero,embed_shift,ih]
      simp [add_comm]

@[simp] theorem translateField_value (p : ℚ × ℚ) (D : FieldData) :
    (translateField p D).value = Generic.pointTranslate ![p.1,p.2] D.value := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i <;> simp [translateField]

/-- Row selection agrees with the homogeneous component of each row term. -/
theorem rowHead_value (n j : ℕ) (f : ℚ[X]) :
    embedX (rowHead n j f) * MvPolynomial.X 1 ^ j =
      homogeneousComponent n (embedX f * MvPolynomial.X 1 ^ j) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
      simp only [map_add,add_mul]
      rw [← hf,← hg]
      by_cases hj : j ≤ n <;> simp [rowHead,hj,map_add,add_mul]
  | monomial m a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      have hmapped : embedX (C a * X ^ m) =
          MvPolynomial.C a * MvPolynomial.X 0 ^ m := by simp
      rw [hmapped]
      change embedX (rowHead n j (C a * X ^ m)) * MvPolynomial.X 1 ^ j =
        homogeneousComponent n (PlanarC1.Concrete.ratMonomial m j a)
      rw [PlanarC1.Concrete.component_term]
      by_cases he : n = m+j
      · subst n
        simp [rowHead,PlanarC1.Concrete.ratMonomial]
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        exact hmapped
      · by_cases hj : j ≤ n
        · have hm : m ≠ n-j := by omega
          simp [rowHead,hj,he,Polynomial.coeff_C_mul_X_pow,hm,Ne.symm hm]
        · simp [rowHead,hj,he]

/-- The executable row selection is correct before any scalar extension. -/
theorem headPolynomialAt_value (n j : ℕ) (p : BivariateData) :
    polynomialValue (headPolynomialAt n j p) * MvPolynomial.X 1 ^ j =
      homogeneousComponent n (polynomialValue p * MvPolynomial.X 1 ^ j) := by
  induction p generalizing j with
  | nil => simp [headPolynomialAt]
  | cons f fs ih =>
      simp only [headPolynomialAt,polynomialValue_cons,add_mul,map_add]
      have hleft := rowHead_value n j f
      have hright := ih (j+1)
      rw [hleft]
      have hpow : MvPolynomial.X (1 : Fin 2) * polynomialValue fs * MvPolynomial.X 1 ^ j =
          polynomialValue fs * MvPolynomial.X 1 ^ (j+1) := by ring
      rw [hpow]
      rw [← hright]
      ring

@[simp] theorem headPolynomial_value (n : ℕ) (p : BivariateData) :
    polynomialValue (headPolynomial n p) = homogeneousComponent n (polynomialValue p) := by
  simpa [headPolynomial] using headPolynomialAt_value n 0 p

@[simp] theorem headField_value (n : ℕ) (D : FieldData) :
    (headField n D).value = Generic.component n D.value := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i <;> simp [headField]

@[simp] theorem rationalDehom_embedX (f : ℚ[X]) : rationalDehom (embedX f) = f := by
  have he : rationalDehom.comp embedX = AlgHom.id ℚ ℚ[X] := by
    ext
    simp [rationalDehom]
  exact AlgHom.congr_fun he f

@[simp] theorem dehom_eq_rationalDehom (p : BivariateData) :
    dehom p = rationalDehom (polynomialValue p) := by
  induction p with
  | nil => simp [dehom]
  | cons f fs ih =>
      simp only [dehom,ExecutablePolynomial.add_eq,polynomialValue_cons,map_add,map_mul,
        rationalDehom_embedX,ih]
      simp [rationalDehom]

/-- The executable rational chart is the actual complex dehomogenization. -/
theorem dehom_map (p : BivariateData) :
    (dehom p).map (algebraMap ℚ ℂ) =
      Plane.dehom (MvPolynomial.map (algebraMap ℚ ℂ) (polynomialValue p)) := by
  rw [dehom_eq_rationalDehom]
  exact (PlanarC1AlgebraicExistence.dehom_map (polynomialValue p)).symm

/-- Successful finite Taylor checking supplies the rational leading-head
certificate used by the existing complex local criterion. -/
theorem leadingCheck_sound (point : ℚ × ℚ) (D : FieldData) (d : ℕ)
    (hc : leadingCheck point D d = true) :
    Plane.C1.RawLeading ![point.1,point.2] D.value
      (headField d (translateField point D)).value d := by
  have h := Bool.and_eq_true_iff.mp hc
  refine ⟨?_,?_,?_⟩
  · intro n hn
    have hz := (PlanarDirectionTests.fieldZero_eq_true_iff _).mp
      ((List.all_eq_true.mp h.1) n (List.mem_range.mpr hn))
    simpa only [headField_value,translateField_value] using hz
  · simp only [headField_value,translateField_value]
  · exact (PlanarDirectionTests.fieldZero_eq_false_iff _).mp
      (by simpa only [Bool.not_eq_true_eq_eq_false] using h.2)

/-- Every actual complex Taylor head of rational input passes the finite
rational checker; injectivity supplies the descent of zero/nonzero tests. -/
theorem leadingCheck_complete (point : ℚ × ℚ) (D : FieldData) (d : ℕ)
    (H : Plane.PlaneDerivation)
    (hlead : Plane.HasLeadingAt (Plane.C1.complexPoint ![point.1,point.2])
      (Plane.C1.complexField D.value) d H) : leadingCheck point D d = true := by
  have hcomp (n : ℕ) :
      Plane.C1.complexField (headField n (translateField point D)).value =
        Plane.taylorComponent n (Plane.pointTranslate (Plane.C1.complexPoint ![point.1,point.2])
          (Plane.C1.complexField D.value)) := by
    rw [headField_value,translateField_value,Plane.C1.complexField_component,
      Plane.C1.complexField_translate]
  have he : Plane.C1.complexField (headField d (translateField point D)).value = H :=
    (hcomp d).trans hlead.2.1
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro n hn
    apply (PlanarDirectionTests.fieldZero_eq_true_iff _).mpr
    apply Plane.C1.complexField_injective
    rw [Plane.C1.complexField_zero,hcomp]
    exact hlead.1 n (List.mem_range.mp hn)
  · have hn : (headField d (translateField point D)).value ≠ 0 := by
      intro hz
      apply hlead.2.2
      rw [← he,hz,Plane.C1.complexField_zero]
    simpa only [Bool.not_eq_true_eq_eq_false] using
      (PlanarDirectionTests.fieldZero_eq_false_iff _).mpr hn

/-- Every accepted nontrivial head has an actual homogeneous chart. -/
theorem leadingCheck_charts (point : ℚ × ℚ) (D : FieldData) (d : ℕ)
    (hd : 2 ≤ d) (hc : leadingCheck point D d = true) :
    ∃ F : Plane.HomogeneousField, F.val.mu + 1 = d ∧
      F.val.toDerivation = Plane.C1.complexField (headField d (translateField point D)).value := by
  have hraw := leadingCheck_sound point D d hc
  have hdeg : d-1+1=d := by omega
  have hlead : Plane.HasLeading
      (Plane.pointTranslate (Plane.C1.complexPoint ![point.1,point.2])
        (Plane.C1.complexField D.value))
      (d-1+1) (Plane.C1.complexField (headField d (translateField point D)).value) := by
    simpa only [Plane.HasLeadingAt,hdeg] using hraw.toComplex
  obtain ⟨F,hmu,hF⟩ := Plane.HasLeading.exists_homogeneousField hlead (by omega)
  exact ⟨F,by omega,hF⟩

end
end Closure.PlanarC1TaylorData
