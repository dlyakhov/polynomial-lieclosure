module

public import Closure.PlaneC1AlgebraicDirection

@[expose] public section

/-!
# Stage 37C: exact certificates at algebraic Taylor points

The point and the coefficients of the two selected linear combinations may
be arbitrary complex numbers.  In a generated certificate they are explicit
polynomials in a root of a rational polynomial.  Every polynomial identity
and every nonzero condition is proved in that certificate.

The input generators still have rational coefficients.  Complex scalar
combinations are justified inside their scalar-extended Lie algebra, so the
conclusion concerns the original generated Lie algebra over `ℚ`.
-/

namespace Closure.PlanarC1.AlgebraicPoint

open Closure.Plane Closure.Plane.C1
open Closure.PlanarPolynomial (FieldData)
open Closure.PlanarC1.AlgebraicDirection (ComplexCoefficientCheck)

noncomputable section

/-- A polynomial derivation specified by its two coordinate polynomials. -/
def coordinateField (P Q : PlanePoly) : PlaneDerivation :=
  MvPolynomial.mkDerivation ℂ ![P, Q]

@[simp] theorem coordinateField_X0 (P Q : PlanePoly) :
    coordinateField P Q (MvPolynomial.X 0) = P := by
  simp [coordinateField]

@[simp] theorem coordinateField_X1 (P Q : PlanePoly) :
    coordinateField P Q (MvPolynomial.X 1) = Q := by
  simp [coordinateField]

/-- A finite complex linear combination of rational Lie words. -/
def evalCombination (ds : List FieldData) :
    List (ℂ × Word (Fin ds.length)) → PlaneDerivation
  | [] => 0
  | (c, w) :: terms =>
      c • complexField (eval ds w).value + evalCombination ds terms

@[simp] theorem evalCombination_nil (ds : List FieldData) :
    evalCombination ds [] = 0 := rfl

@[simp] theorem evalCombination_cons (ds : List FieldData) (c : ℂ)
    (w : Word (Fin ds.length)) (terms : List (ℂ × Word (Fin ds.length))) :
    evalCombination ds ((c, w) :: terms) =
      c • complexField (eval ds w).value + evalCombination ds terms := rfl

@[simp] theorem complexField_X (D : Closure.Generic.PolyDer ℚ) (i : Fin 2) :
    complexField D (MvPolynomial.X i) =
      MvPolynomial.map (algebraMap ℚ ℂ) (D (MvPolynomial.X i)) :=
  Closure.Generic.coefficientMap_X (algebraMap ℚ ℂ) D i

@[simp] theorem evalCombination_nil_X (ds : List FieldData) (i : Fin 2) :
    evalCombination ds [] (MvPolynomial.X i) = 0 := by
  simp

@[simp] theorem evalCombination_cons_X (ds : List FieldData) (c : ℂ)
    (w : Word (Fin ds.length)) (terms : List (ℂ × Word (Fin ds.length)))
    (i : Fin 2) :
    evalCombination ds ((c, w) :: terms) (MvPolynomial.X i) =
      MvPolynomial.C c *
        MvPolynomial.map (algebraMap ℚ ℂ) ((eval ds w).value (MvPolynomial.X i)) +
      evalCombination ds terms (MvPolynomial.X i) := by
  simp only [evalCombination_cons, Derivation.add_apply, Derivation.smul_apply,
    complexField_X, Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- Provenance is preserved under scalar extension and finite complex sums. -/
theorem evalCombination_mem_baseAlgebra (ds : List FieldData)
    (terms : List (ℂ × Word (Fin ds.length))) :
    evalCombination ds terms ∈
      Closure.Generic.baseAlgebra (K := ℂ) (PlanarPolynomialClosure.generated ds) := by
  let AC := Closure.Generic.baseAlgebra (K := ℂ) (PlanarPolynomialClosure.generated ds)
  induction terms with
  | nil => exact AC.zero_mem
  | cons cw terms ih =>
      rcases cw with ⟨c, w⟩
      have hw : complexField (eval ds w).value ∈ AC := by
        rw [complexField_eq_changeCoefficients]
        exact Closure.Generic.changeCoefficients_mem_baseAlgebra (K := ℂ)
          (PlanarPolynomialClosure.generated ds) (eval_mem_generated ds w)
      exact AC.add_mem (AC.smul_mem c hw) ih

/-- A monomial whose coefficient can be an algebraic expression in `ℂ`. -/
def complexMonomial (i j : ℕ) (c : ℂ) : PlanePoly :=
  MvPolynomial.C c * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j

theorem complexMonomial_homogeneous (i j : ℕ) (c : ℂ) :
    (complexMonomial i j c).IsHomogeneous (i + j) := by
  exact (MvPolynomial.isHomogeneous_C_mul_X_pow c (0 : Fin 2) i).mul
    (MvPolynomial.isHomogeneous_X_pow (R := ℂ) (1 : Fin 2) j)

theorem component_complexMonomial (n i j : ℕ) (c : ℂ) :
    MvPolynomial.homogeneousComponent n (complexMonomial i j c) =
      if n = i + j then complexMonomial i j c else 0 := by
  by_cases hn : n = i + j
  · rw [if_pos hn, hn]
    exact MvPolynomial.homogeneousComponent_eq_self
      (complexMonomial_homogeneous i j c)
  · simp only [MvPolynomial.homogeneousComponent_of_mem
      (complexMonomial_homogeneous i j c), if_neg hn]

theorem map_ratMonomial (i j : ℕ) (c : ℚ) :
    MvPolynomial.map (algebraMap ℚ ℂ) (Concrete.ratMonomial i j c) =
      complexMonomial i j (c : ℂ) := by
  simp only [Concrete.ratMonomial, complexMonomial, map_mul, map_pow,
    MvPolynomial.map_C, MvPolynomial.map_X, Concrete.complex_rat]

theorem dehom_complexMonomial (i j : ℕ) (c : ℂ) :
    Closure.Plane.dehom (complexMonomial i j c) =
      Polynomial.C c * Polynomial.X ^ i := by
  simp only [complexMonomial, map_mul, map_pow, dehom_C, dehom_X0, dehom_X1,
    one_pow, mul_one]

/-- One nonzero dehomogenized coefficient certifies a nonzero polynomial. -/
theorem polynomial_ne_zero_of_dehom_coeff (P : PlanePoly) (n : ℕ)
    (h : (Closure.Plane.dehom P).coeff n ≠ 0) : P ≠ 0 := by
  intro hP
  apply h
  rw [hP, map_zero, Polynomial.coeff_zero]

/-- The concrete coefficient embedding used for field normalization. -/
def complexToFraction : ℂ →+* FractionRing PlanePoly :=
  (algebraMap PlanePoly (FractionRing PlanePoly)).comp MvPolynomial.C

@[simp] theorem complex_fraction_C (c : ℂ) :
    algebraMap PlanePoly (FractionRing PlanePoly) (MvPolynomial.C c) =
      complexToFraction c := rfl

@[simp] theorem complexToFraction_rat (c : ℚ) :
    complexToFraction (c : ℂ) = (c : FractionRing PlanePoly) :=
  map_ratCast complexToFraction c

@[simp] theorem fraction_complexMonomial (i j : ℕ) (c : ℂ) :
    algebraMap PlanePoly (FractionRing PlanePoly) (complexMonomial i j c) =
      complexToFraction c *
        (algebraMap PlanePoly (FractionRing PlanePoly) (MvPolynomial.X 0)) ^ i *
        (algebraMap PlanePoly (FractionRing PlanePoly) (MvPolynomial.X 1)) ^ j := by
  simp only [complexMonomial, map_mul, map_pow, complex_fraction_C]

/-- Polynomial normalization in an injective field does not weaken equality. -/
theorem complex_poly_eq_of_fraction_eq (P Q : PlanePoly)
    (h : algebraMap PlanePoly (FractionRing PlanePoly) P =
      algebraMap PlanePoly (FractionRing PlanePoly) Q) : P = Q :=
  IsFractionRing.injective _ _ h

/-- Finite coordinate checks for an actual Taylor head at a complex point. -/
structure ComplexCoordinateHead (point : Fin 2 → ℂ)
    (D H : PlaneDerivation) (degree : ℕ) : Prop where
  below : ∀ n : ℕ, n < degree →
    (taylorComponent n (Closure.Plane.pointTranslate point D)) (MvPolynomial.X 0) = 0 ∧
    (taylorComponent n (Closure.Plane.pointTranslate point D)) (MvPolynomial.X 1) = 0
  first : (taylorComponent degree (Closure.Plane.pointTranslate point D))
    (MvPolynomial.X 0) = H (MvPolynomial.X 0)
  second : (taylorComponent degree (Closure.Plane.pointTranslate point D))
    (MvPolynomial.X 1) = H (MvPolynomial.X 1)
  nonzero : H (MvPolynomial.X 0) ≠ 0 ∨ H (MvPolynomial.X 1) ≠ 0

theorem ComplexCoordinateHead.toLeading {point : Fin 2 → ℂ}
    {D H : PlaneDerivation} {degree : ℕ}
    (h : ComplexCoordinateHead point D H degree) :
    HasLeadingAt point D degree H := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i
    · exact (h.below n hn).1
    · exact (h.below n hn).2
  · apply MvPolynomial.derivation_ext
    intro i
    fin_cases i
    · exact h.first
    · exact h.second
  · intro hH
    rcases h.nonzero with hn | hn
    · exact hn (by rw [hH]; simp)
    · exact hn (by rw [hH]; simp)

/-- A checked complex head has a genuine homogeneous chart. -/
theorem ComplexCoordinateHead.exists_chart {point : Fin 2 → ℂ}
    {D H : PlaneDerivation} {degree : ℕ}
    (h : ComplexCoordinateHead point D H degree) (hd : 2 ≤ degree) :
    ∃ F : HomogeneousField,
      F.val.mu + 1 = degree ∧ F.val.toDerivation = H := by
  have hdeg : degree - 1 + 1 = degree := by omega
  have hlead : HasLeading (Closure.Plane.pointTranslate point D)
      (degree - 1 + 1) H := by
    simpa only [HasLeadingAt, hdeg] using h.toLeading
  obtain ⟨F, hmu, hF⟩ :=
    HasLeading.exists_homogeneousField hlead (by omega)
  exact ⟨F, by omega, hF⟩

/-- A local witness in the scalar extension refutes finite dimension over `ℚ`. -/
theorem fields_infinite_of_localWitness (ds : List FieldData)
    (point : Fin 2 → ℂ) (D E : PlaneDerivation)
    (hD : D ∈ Closure.Generic.baseAlgebra (K := ℂ)
      (PlanarPolynomialClosure.generated ds))
    (hE : E ∈ Closure.Generic.baseAlgebra (K := ℂ)
      (PlanarPolynomialClosure.generated ds))
    (h : LocalWitness point D E) :
    ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) := by
  let A := PlanarPolynomialClosure.generated ds
  let AC := Closure.Generic.baseAlgebra (K := ℂ) A
  have hinf := localWitness_not_finiteDimensional point AC hD hE h
  intro hfinite
  letI : FiniteDimensional ℚ A := hfinite
  have hb : FiniteDimensional ℂ AC := by
    change FiniteDimensional ℂ (Closure.Generic.baseSubspace (K := ℂ) A.toSubmodule)
    exact Closure.Generic.baseSubspace_finiteDimensional (K := ℂ) A.toSubmodule
  exact hinf hb

/-- The coefficient-to-C1 bridge for algebraic points and algebraic lifts. -/
theorem chart_combinations_infinite
    (ds : List FieldData) (point : Fin 2 → ℂ)
    (u v : List (ℂ × Word (Fin ds.length))) (H J : PlaneDerivation)
    (d e : ℕ) (rH : ComplexCoordinateHead point (evalCombination ds u) H d)
    (rJ : ComplexCoordinateHead point (evalCombination ds v) J e)
    (F G : HomogeneousField) (hd : F.val.mu + 1 = d) (he : G.val.mu + 1 = e)
    (hF : F.val.toDerivation = H) (hG : G.val.toDerivation = J)
    (line : Option ℂ) (s t : Symbol)
    (cF : ComplexCoefficientCheck F line s) (cG : ComplexCoefficientCheck G line t)
    (hw : Symbol.Witness s t) :
    ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) := by
  apply fields_infinite_of_localWitness ds point
    (evalCombination ds u) (evalCombination ds v)
    (evalCombination_mem_baseAlgebra ds u) (evalCombination_mem_baseAlgebra ds v)
  refine ⟨F, G, line, ?_, ?_, ?_⟩
  · rw [hd, hF]
    exact rH.toLeading
  · rw [he, hG]
    exact rJ.toLeading
  · change Symbol.Witness (HomogeneousField.chartAt F line).symbol
      (HomogeneousField.chartAt G line).symbol
    rw [cF.symbol_eq, cG.symbol_eq]
    exact hw

end
end Closure.PlanarC1.AlgebraicPoint
