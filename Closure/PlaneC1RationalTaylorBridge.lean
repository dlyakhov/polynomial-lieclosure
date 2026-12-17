module

public import Closure.PlaneC1Certificate
public import Closure.GenericSpecializationComplex
public import Closure.GenericFiniteBaseChange
public import Closure.PlanarPolynomialData

@[expose] public section

/-!
# Stage 35 — exact rational-to-complex Taylor bridge

There are no asserted Taylor-head equalities over `ℂ` in this interface.
An applicant proves `RawLeading` using the *original rational polynomial
coefficients*, and the bridge transports that statement through the
coefficient embedding and translation.  The real computation remains over
`ℚ`; the target is the previously kernel-checked C1 certificate type.

All statements are unconditional mathematical theorems (subject to the
explicit data in their hypotheses). No `sorry`, `axiom`, or `native_decide`.
-/

namespace Closure.Plane.C1

noncomputable section

/-- Coefficientwise extension of a genuine rational polynomial derivation. -/
def complexField (D : Generic.PolyDer ℚ) : PlaneDerivation :=
  Generic.coefficientMap (algebraMap ℚ ℂ) D

/-- A rational affine base point, interpreted over the complexes. -/
def complexPoint (p : Fin 2 → ℚ) : Fin 2 → ℂ :=
  fun i => algebraMap ℚ ℂ (p i)

/-- The rational C1 input denotes the *same* field as the generic scalar
extension used in the existing Lie-algebra base-change theorems. -/
theorem complexField_eq_changeCoefficients (D : Generic.PolyDer ℚ) :
    complexField D = Generic.changeCoefficients (k := ℚ) (K := ℂ) D := rfl

@[simp] theorem complexField_zero : complexField 0 = 0 :=
  Generic.coefficientMap_zero (algebraMap ℚ ℂ)

/-- Scalar extension is faithful on rational polynomial vector fields. -/
theorem complexField_injective : Function.Injective complexField :=
  Generic.coefficientMap_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective

/-- For rational fields, a Taylor coefficient can be extracted *before* or
*after* extending coefficients to `ℂ`. -/
theorem complexField_component (D : Generic.PolyDer ℚ) (n : ℕ) :
    complexField (Generic.component n D) =
      taylorComponent n (complexField D) := by
  change Generic.coefficientMap (algebraMap ℚ ℂ) (Generic.component n D) =
    Generic.component n (Generic.coefficientMap (algebraMap ℚ ℂ) D)
  exact Generic.coefficientMap_component (algebraMap ℚ ℂ) D n

/-- Scalar extension commutes with actual affine translation at a rational
point. This is derived from the checked coefficient substitution theorem. -/
theorem complexField_translate (p : Fin 2 → ℚ) (D : Generic.PolyDer ℚ) :
    complexField (Generic.pointTranslate p D) =
      Closure.Plane.pointTranslate (complexPoint p) (complexField D) := by
  -- Keep the point and the coefficient extension in the same algebraMap
  -- representation. Prove the three changes of interpretation explicitly.
  unfold complexField complexPoint
  calc
    Generic.coefficientMap (algebraMap ℚ ℂ) (Generic.pointTranslate p D) =
        Generic.coefficientMap (algebraMap ℚ ℂ) (Generic.coefficientTranslate p D) :=
      congrArg (Generic.coefficientMap (algebraMap ℚ ℂ))
        (Generic.coefficientTranslate_eq_pointTranslate p D).symm
    _ = Generic.coefficientTranslate (fun i => algebraMap ℚ ℂ (p i))
          (Generic.coefficientMap (algebraMap ℚ ℂ) D) :=
      Generic.coefficientMap_translate (algebraMap ℚ ℂ) p D
    _ = Generic.pointTranslate (fun i => algebraMap ℚ ℂ (p i))
          (Generic.coefficientMap (algebraMap ℚ ℂ) D) :=
      Generic.coefficientTranslate_eq_pointTranslate _ _
    _ = Closure.Plane.pointTranslate (fun i => algebraMap ℚ ℂ (p i))
          (Generic.coefficientMap (algebraMap ℚ ℂ) D) :=
      Generic.pointTranslate_eq_plane _ _

/-- A finite *rational* coefficient certificate of the lowest Taylor head.
`below` is a finite family of checks, since `n < degree`.
The nonzero condition must also be checked over `ℚ`. -/
structure RawLeading (p : Fin 2 → ℚ) (D H : Generic.PolyDer ℚ)
    (degree : ℕ) : Prop where
  below : ∀ n : ℕ, n < degree →
    Generic.component n (Generic.pointTranslate p D) = 0
  head : Generic.component degree (Generic.pointTranslate p D) = H
  nonzero : H ≠ 0

/-- The actual bridge: exact rational homogeneous coefficient identities
suffice to prove the full analytic `HasLeadingAt` premise required by C1. -/
theorem RawLeading.toComplex {p : Fin 2 → ℚ}
    {D H : Generic.PolyDer ℚ} {degree : ℕ}
    (h : RawLeading p D H degree) :
    HasLeadingAt (complexPoint p) (complexField D) degree (complexField H) := by
  change HasLeading
    (Closure.Plane.pointTranslate (complexPoint p) (complexField D))
    degree (complexField H)
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rw [← complexField_translate, ← complexField_component, h.below n hn]
    exact complexField_zero
  · rw [← complexField_translate, ← complexField_component, h.head]
  · intro hz
    exact h.nonzero (complexField_injective (by simpa using hz))

/-- A C1 Taylor-head claim reduced to **four rational polynomial-coordinate
conditions** and finitely many lower-order coordinate conditions. No equality
of functions/derivations is supplied by the external generator. -/
structure CoordinateHead (p : Fin 2 → ℚ) (D H : Generic.PolyDer ℚ)
    (degree : ℕ) : Prop where
  below : ∀ n : ℕ, n < degree →
    (Generic.component n (Generic.pointTranslate p D)) (MvPolynomial.X 0) = 0 ∧
    (Generic.component n (Generic.pointTranslate p D)) (MvPolynomial.X 1) = 0
  first : (Generic.component degree (Generic.pointTranslate p D)) (MvPolynomial.X 0) =
    H (MvPolynomial.X 0)
  second : (Generic.component degree (Generic.pointTranslate p D)) (MvPolynomial.X 1) =
    H (MvPolynomial.X 1)
  nonzero : H (MvPolynomial.X 0) ≠ 0 ∨ H (MvPolynomial.X 1) ≠ 0

/-- A proof of finite coefficient equalities produces exactly the rational
Taylor property transported above. -/
theorem CoordinateHead.toRawLeading {p : Fin 2 → ℚ}
    {D H : Generic.PolyDer ℚ} {degree : ℕ}
    (h : CoordinateHead p D H degree) : RawLeading p D H degree := by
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
  · intro hz
    rcases h.nonzero with hn | hn
    · exact hn (by rw [hz]; simp)
    · exact hn (by rw [hz]; simp)

/-- Directly from finite coordinate data to the existing C1 Taylor premise. -/
theorem CoordinateHead.toComplex {p : Fin 2 → ℚ}
    {D H : Generic.PolyDer ℚ} {degree : ℕ}
    (h : CoordinateHead p D H degree) :
    HasLeadingAt (complexPoint p) (complexField D) degree (complexField H) :=
  h.toRawLeading.toComplex

/-- Every checked rational head of degree at least two has an actual
homogeneous projective chart. No chart is assumed or postulated. The
remaining finite task is to identify its symbol coefficients. -/
theorem CoordinateHead.exists_complex_chart {p : Fin 2 → ℚ}
    {D H : Generic.PolyDer ℚ} {degree : ℕ}
    (h : CoordinateHead p D H degree) (hd : 2 ≤ degree) :
    ∃ F : HomogeneousField,
      F.val.mu + 1 = degree ∧ F.val.toDerivation = complexField H := by
  have hdeg : degree - 1 + 1 = degree := by omega
  have hlead : HasLeading
      (Closure.Plane.pointTranslate (complexPoint p) (complexField D))
      (degree - 1 + 1) (complexField H) := by
    simpa only [HasLeadingAt, hdeg] using h.toComplex
  obtain ⟨F, hmu, hF⟩ :=
    HasLeading.exists_homogeneousField hlead (by omega)
  exact ⟨F, by omega, hF⟩

/-- An actual rational input field, supplied as the existing finite lists of
coefficients, has no new semantic interpretation. -/
def complexInput (d : PlanarPolynomial.FieldData) : PlaneDerivation :=
  complexField d.value

end
end Closure.Plane.C1
