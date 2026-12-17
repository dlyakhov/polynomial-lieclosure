module

public import Closure.PlaneC1FiniteStageGeometry
public import Closure.PlanarC1WordBridge
public import Closure.TangentC2
public import Closure.TangentC4
public import Closure.PlanarScalarInfinity
public import Closure.PlanarScalarBasisTransportOrbit
public import Closure.PlanarPolynomialCoordinatesData

@[expose] public section

/-! Stage38A: source-bound common soundness, not completeness of discovery.
C2 and C4 retain their actual geometric/rank hypotheses. C3 is the transported
independent adjoint orbit (including a checked coordinate-polynomial branch).
No constructor takes a non-finite-dimensionality assertion as its premise.
-/
namespace Closure.PlanarUnifiedCertificate

open Closure.Generic (Poly PolyDer)
open Closure.PlanarPolynomial (FieldData BivariateData polynomialValue)
open Closure.Plane (PlaneDerivation LocalWitness)
open Closure.Plane.C1.FiniteStage (complexStage complexFamily)
open Closure.PlanarC1 (Word eval)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

inductive Kind where
  | c1 | c2 | c3 | c4
  deriving DecidableEq, Repr

noncomputable section

/-- A common, proof-level interface indexed by the literal original input and
certificate kind. Existence of one of these proves infinity, not conversely
at this stage. C3 includes any independently justified actual adjoint orbit. -/
inductive Valid (ds : List FieldData) : Kind → Prop where
  | localWitness (p : Fin 2 → ℂ) (D E : PlaneDerivation)
      (hD : D ∈ Generic.baseAlgebra (K := ℂ) (Closure.PlanarPolynomialClosure.generated ds))
      (hE : E ∈ Generic.baseAlgebra (K := ℂ) (Closure.PlanarPolynomialClosure.generated ds))
      (hw : LocalWitness p D E) : Valid ds .c1
  | tangentWitness (V : PolyDer ℚ) (hV : V ≠ 0) (f : Fin 4 → Closure.Generic.Poly ℚ)
      (hf : ∀ j, f j • V ∈ Closure.PlanarPolynomialClosure.generated ds) (hi : LinearIndependent ℚ f)
      (pick : Fin 3 → Fin 4)
      (hw : Tangent.polynomialWronskian V (fun j => f (pick j)) ≠ 0) :
      Valid ds .c2
  | orbitWitness (D Z : FieldData) (hD : D.value ∈ Closure.PlanarPolynomialClosure.generated ds)
      (hZ : Z.value ∈ Closure.PlanarPolynomialClosure.generated ds)
      (hi : LinearIndependent ℚ (fun n : ℕ =>
        (fun E : PolyDer ℚ => ⁅D.value,E⁆)^[n] Z.value)) : Valid ds .c3
  | transverseWitness (V : PolyDer ℚ) (hV : Generic.PrimitiveField V)
      (hn : Tangent.NormalizedBy (Closure.PlanarPolynomialClosure.generated ds) V)
      (Q : Fin 4 → PolyDer ℚ) (hQ : ∀ j, Q j ∈ Closure.PlanarPolynomialClosure.generated ds)
      (hi : LinearIndependent ℚ (fun j => Generic.polynomialDeterminant V (Q j))) :
      Valid ds .c4

/-- A single soundness theorem for all four proof routes. -/
theorem sound (ds : List FieldData) (kind : Kind) (h : Valid ds kind) :
    ¬ FiniteDimensional ℚ (Closure.PlanarPolynomialClosure.generated ds) := by
  cases h with
  | localWitness p D E hD hE hw =>
      exact Closure.PlanarC1.AlgebraicPoint.fields_infinite_of_localWitness ds p D E hD hE hw
  | tangentWitness V hV f hf hi pick hw =>
      exact Tangent.not_finiteDimensional_of_four_independent_and_three_wronskian
        (Closure.PlanarPolynomialClosure.generated ds) hV f hf hi pick hw
  | orbitWitness D Z hD hZ hi =>
      exact PlanarScalarBasisTransport.adjoint_orbit_not_finite ds D Z hD hZ hi
  | transverseWitness V hV hn Q hQ hi =>
      let lifts : Fin 4 → Closure.PlanarPolynomialClosure.generated ds := fun j => ⟨Q j, hQ j⟩
      exact Tangent.not_finiteDimensional_of_four_transverse_determinants
        (Closure.PlanarPolynomialClosure.generated ds) V hn hV lifts hi

/-- The same answer concerns the actual complex Lie span, not merely a rational model. -/
theorem sound_complex (ds : List FieldData) (kind : Kind) (h : Valid ds kind) :
    ¬ FiniteDimensional ℂ
      (LieSubalgebra.lieSpan ℂ PlaneDerivation (Set.range (complexFamily ds))) := by
  rw [← Closure.Plane.C1.FiniteStage.baseAlgebra_generated_eq_complexLieSpan ds]
  exact Generic.baseAlgebra_not_finiteDimensional (K := ℂ) (Closure.PlanarPolynomialClosure.generated ds) (sound ds kind h)

/-- The already accepted exact-stage geometry is a C1 producer. -/
theorem of_stage_local (ds : List FieldData) (n : ℕ)
    (p : Fin 2 → ℂ) (D E : PlaneDerivation)
    (hD : D ∈ complexStage ds n) (hE : E ∈ complexStage ds n)
    (hw : LocalWitness p D E) : Valid ds .c1 :=
  .localWitness p D E
    (Closure.Plane.C1.FiniteStage.complexStage_le_baseAlgebra ds n hD)
    (Closure.Plane.C1.FiniteStage.complexStage_le_baseAlgebra ds n hE) hw

/-- Existing rational-parameter and scalar-model outputs already provide this
actual-field contract. We use membership and independence, not its conclusion. -/
theorem of_existing_orbit (ds : List FieldData) (D Z : FieldData)
    (h : PlanarAutomaticSolver.InfiniteOrbit ds D Z) : Valid ds .c3 :=
  .orbitWitness D Z h.2.1 h.2.2.1 h.2.2.2.2

/-- No valid infinity certificate can coexist with an accepted finite closure. -/
theorem excludes_closed (ds : List FieldData) (kind : Kind) (h : Valid ds kind)
    (fuel : ℕ) (bs : List FieldData) : PlanarPolynomialClosure.check ds fuel ≠ .closed bs := by
  intro hc
  exact sound ds kind h (PlanarPolynomialClosure.check_closed_sound ds fuel bs hc).2.2.1

end

/-- Exact, executable C3 proposal check for any two stored Lie words. The
auxiliary direction V is not required to belong to the generated algebra.
Only the operator and nonzero seed must belong to it. -/
def axisCheck (ds : List FieldData) (u w : Word (Fin ds.length))
    (v : FieldData) (a f : BivariateData) : Bool :=
  !PlanarDirectionTests.fieldZero v &&
    (PlanarMultiplierCertificates.normalizerCoefficientTest (eval ds u) v a &&
    (PlanarMultiplierCertificates.tangentCoefficientTest v (eval ds w) f &&
     PlanarScalarInfinity.orbitTest (eval ds u) a f))

noncomputable section

/-- An accepted coordinate-polynomial orbit gives an actual independent
adjoint orbit. Word evaluation is the membership certificate. -/
theorem axisCheck_sound (ds : List FieldData) (u w : Word (Fin ds.length))
    (v : FieldData) (a f : BivariateData)
    (h : axisCheck ds u w v a f = true) : Valid ds .c3 := by
  have hh : PlanarDirectionTests.fieldZero v = false ∧
      PlanarMultiplierCertificates.normalizerCoefficientTest (eval ds u) v a = true ∧
      PlanarMultiplierCertificates.tangentCoefficientTest v (eval ds w) f = true ∧
      PlanarScalarInfinity.orbitTest (eval ds u) a f = true := by
    simpa only [axisCheck, Bool.and_eq_true, Bool.not_eq_true_eq_eq_false] using h
  have hv := (PlanarDirectionTests.fieldZero_eq_false_iff v).mp hh.1
  have hscalar := PlanarScalarInfinity.orbitTest_sound (eval ds u) a f hh.2.2.2
  have hi : LinearIndependent ℚ (fun n : ℕ =>
      (PlanarTangentResidual.scalarOperator (eval ds u) a)^[n] (polynomialValue f)) := by
    simpa only [PlanarScalarInfinity.scalarOperator_pow_apply] using hscalar
  have horbit := PlanarScalarBasisTransport.scalar_orbit_linearIndependent
    (eval ds u) v a hv hh.2.1 f hi
  have heq : (eval ds w).value = (PlanarPrimitiveFactor.multiply f v).value := by
    rw [PlanarPrimitiveFactor.multiply_value]
    exact (PlanarMultiplierCertificates.tangentCoefficientTest_eq_true_iff v (eval ds w) f).mp hh.2.2.1
  refine .orbitWitness (eval ds u) (eval ds w) (Closure.PlanarC1.eval_mem_generated ds u)
    (Closure.PlanarC1.eval_mem_generated ds w) ?_
  simpa only [heq] using horbit

end

/-- An explicit 3 by 3 Wronskian in the polynomial coefficient representation. -/
def wronskian3 (v : FieldData) (a b c : BivariateData) : BivariateData :=
  let a₁ := v.act a
  let b₁ := v.act b
  let c₁ := v.act c
  let a₂ := v.act a₁
  let b₂ := v.act b₁
  let c₂ := v.act c₁
  PlanarPolynomial.add
    (PlanarPolynomial.sub
      (PlanarPolynomial.mul a (PlanarPolynomial.sub (PlanarPolynomial.mul b₁ c₂) (PlanarPolynomial.mul c₁ b₂)))
      (PlanarPolynomial.mul b (PlanarPolynomial.sub (PlanarPolynomial.mul a₁ c₂) (PlanarPolynomial.mul c₁ a₂))))
    (PlanarPolynomial.mul c (PlanarPolynomial.sub (PlanarPolynomial.mul a₁ b₂) (PlanarPolynomial.mul b₁ a₂)))

/-- Exact finite C2 test: four Lie words, their four scalar factors and a
chosen triple. Independence and nonzero Wronskian are separate requirements. -/
def c2Check (ds : List FieldData) (ws : Fin 4 → Word (Fin ds.length))
    (v : FieldData) (f : Fin 4 → BivariateData) (pick : Fin 3 → Fin 4) : Bool :=
  !PlanarDirectionTests.fieldZero v &&
    (decide (∀ j : Fin 4, PlanarMultiplierCertificates.tangentCoefficientTest
       v (eval ds (ws j)) (f j) = true) &&
     (PlanarPolynomialCoordinates.independent (List.ofFn f) &&
      !PlanarDirectionTests.polynomialZero
        (wronskian3 v (f (pick 0)) (f (pick 1)) (f (pick 2)))))

/-- Exact C4 test. The evidence proves that the direction is primitive;
normalization is checked against the full original input, not merely the
four displayed words. -/
def c4Check (ds : List FieldData) (ws : Fin 4 → Word (Fin ds.length))
    (v : FieldData) (e : PlanarPrimitiveCertificate.Evidence) : Bool :=
  PlanarPrimitiveCertificate.check v e &&
    (PlanarDirectionTests.candidateCheck ds v &&
      PlanarPolynomialCoordinates.independent (List.ofFn (fun j =>
        PlanarDirectionTests.determinant v (eval ds (ws j)))))

noncomputable section

theorem independent_four (f : Fin 4 → BivariateData)
    (h : PlanarPolynomialCoordinates.independent (List.ofFn f) = true) :
    LinearIndependent ℚ (fun j => polynomialValue (f j)) := by
  have hi := (PlanarPolynomialCoordinates.independent_spec (List.ofFn f)).mp h
  let e : Fin 4 → Fin (List.ofFn f).length := fun i => ⟨i.val, by simpa using i.isLt⟩
  have he : Function.Injective e := by
    intro i j hij
    exact Fin.ext (congrArg Fin.val hij)
  have hfamily : (GreedyBasis.family polynomialValue (List.ofFn f) ∘ e) =
      (fun j => polynomialValue (f j)) := by
    funext j
    change polynomialValue ((List.ofFn f).get (e j)) = polynomialValue (f j)
    rw [List.get_ofFn] <;> rfl
  simpa only [hfamily] using (hi.comp e he)

theorem wronskian3_value (v : FieldData) (f : Fin 4 → BivariateData)
    (pick : Fin 3 → Fin 4) :
    polynomialValue (wronskian3 v (f (pick 0)) (f (pick 1)) (f (pick 2))) =
      Tangent.polynomialWronskian v.value (fun j => polynomialValue (f (pick j))) := by
  simp [wronskian3, Tangent.polynomialWronskian, Tangent.polynomialWronskianMatrix,
    Matrix.det_fin_three, Function.iterate_succ_apply'] <;> ring

theorem c2Check_sound (ds : List FieldData) (ws : Fin 4 → Word (Fin ds.length))
    (v : FieldData) (f : Fin 4 → BivariateData) (pick : Fin 3 → Fin 4)
    (h : c2Check ds ws v f pick = true) : Valid ds .c2 := by
  have hh : PlanarDirectionTests.fieldZero v = false ∧
      (∀ j : Fin 4, PlanarMultiplierCertificates.tangentCoefficientTest
        v (eval ds (ws j)) (f j) = true) ∧
      PlanarPolynomialCoordinates.independent (List.ofFn f) = true ∧
      PlanarDirectionTests.polynomialZero
        (wronskian3 v (f (pick 0)) (f (pick 1)) (f (pick 2))) = false := by
    simpa only [c2Check, Bool.and_eq_true, Bool.not_eq_true_eq_eq_false,
      decide_eq_true_eq] using h
  refine .tangentWitness v.value ((PlanarDirectionTests.fieldZero_eq_false_iff v).mp hh.1)
    (fun j => polynomialValue (f j)) ?_ (independent_four f hh.2.2.1) pick ?_
  · intro j
    rw [← (PlanarMultiplierCertificates.tangentCoefficientTest_eq_true_iff
      v (eval ds (ws j)) (f j)).mp (hh.2.1 j)]
    exact Closure.PlanarC1.eval_mem_generated ds (ws j)
  · rw [← wronskian3_value v f pick]
    exact (PlanarDirectionTests.polynomialZero_eq_false_iff _).mp hh.2.2.2

theorem c4Check_sound (ds : List FieldData) (ws : Fin 4 → Word (Fin ds.length))
    (v : FieldData) (e : PlanarPrimitiveCertificate.Evidence)
    (h : c4Check ds ws v e = true) : Valid ds .c4 := by
  have hh : PlanarPrimitiveCertificate.check v e = true ∧
      PlanarDirectionTests.candidateCheck ds v = true ∧
      PlanarPolynomialCoordinates.independent (List.ofFn (fun j : Fin 4 =>
        PlanarDirectionTests.determinant v (eval ds (ws j)))) = true := by
    simpa only [c4Check, Bool.and_eq_true] using h
  have hv := PlanarPrimitiveCertificate.check_sound v e hh.1
  refine .transverseWitness v.value hv
    (PlanarDirectionTests.candidateCheck_normalizedBy ds v hv hh.2.1)
    (fun j => (eval ds (ws j)).value) (fun j => Closure.PlanarC1.eval_mem_generated ds (ws j)) ?_
  simpa only [PlanarDirectionTests.determinant_value] using
    independent_four (fun j => PlanarDirectionTests.determinant v (eval ds (ws j))) hh.2.2

/-- Common existential predicate; completeness of this predicate is NOT asserted. -/
theorem any_sound (ds : List FieldData) (h : ∃ k, Valid ds k) :
    ¬ FiniteDimensional ℚ (Closure.PlanarPolynomialClosure.generated ds) := by
  obtain ⟨k, hk⟩ := h
  exact sound ds k hk

end
end Closure.PlanarUnifiedCertificate
