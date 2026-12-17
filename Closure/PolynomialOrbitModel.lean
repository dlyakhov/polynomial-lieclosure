module

public import Closure.RationalClosureBounds
public import Closure.SequentialOrbitTransport

@[expose] public section

/-!
# The automatic rational model of polynomial scalar orbits

The polynomial action is `f ↦ p f' - a f`. Its injective map into rational
functions and the empty denominator cover are constructed from the input
coefficients, with no model or factor certificate supplied by the caller.
-/

namespace Closure.PolynomialOrbitSolver

open Polynomial
open Closure.SingleOperator
open Closure.RationalInfinityInput (FractionData)

/-- A polynomial represented with the literal unit denominator. -/
def polyFraction (f : ℚ[X]) : FractionData := ⟨f, ExecutablePolynomial.one⟩

@[simp] theorem polyFraction_numerator (f : ℚ[X]) : (polyFraction f).numerator = f := rfl
@[simp] theorem polyFraction_denominator (f : ℚ[X]) :
    (polyFraction f).denominator = 1 := ExecutablePolynomial.one_eq

/-- The empty list already certifies every polynomial denominator. -/
theorem polyFraction_ready (f : ℚ[X]) : RationalOrbitCover.Ready [] (polyFraction f) := by
  constructor
  · simp [FractionData.Valid]
  · simpa using RationalInputCover.Covered.one []

theorem polyFraction_readyList (fs : List ℚ[X]) :
    RationalOrbitCover.ReadyList [] (fs.map polyFraction) := by
  intro g hg
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp hg
  exact polyFraction_ready f

/-- The executable coefficient for the multiplication term `-a`. -/
def negativeCoefficient (a : ℚ[X]) : ℚ[X] :=
  ExecutablePolynomial.sub ExecutablePolynomial.zero a

@[simp] theorem negativeCoefficient_eq (a : ℚ[X]) : negativeCoefficient a = -a := by
  simp [negativeCoefficient]

noncomputable section

local instance polynomialOrbitRatFuncAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

/-- The scalar action induced by a triangular polynomial vector field. -/
def action (p a : ℚ[X]) : Module.End ℚ ℚ[X] :=
  (LinearMap.mulLeft ℚ p).comp Polynomial.derivative - LinearMap.mulLeft ℚ a

@[simp] theorem action_apply (p a f : ℚ[X]) : action p a f = p * f.derivative - a * f := rfl

/-- The span of a supplied polynomial list; dependencies and zeroes are allowed. -/
def listSpan (fs : List ℚ[X]) : Submodule ℚ ℚ[X] :=
  Submodule.span ℚ {f | f ∈ fs}

/-- All iterates of the input polynomials under the induced scalar action. -/
def closure (p a : ℚ[X]) (fs : List ℚ[X]) : Submodule ℚ ℚ[X] :=
  orbitClosure (action p a) (listSpan fs)

/-- The canonical polynomial-to-rational coordinate map. -/
def coordinate : ℚ[X] →ₗ[ℚ] RatFunc ℚ :=
  (RationalDifferential.polynomialEmbedding ℚ).toLinearMap

theorem coordinate_injective : Function.Injective coordinate :=
  RationalDifferential.polynomialEmbedding_injective ℚ

@[simp] theorem polyFraction_value (f : ℚ[X]) :
    (polyFraction f).value = coordinate f := by
  simp [FractionData.value, coordinate, RationalDifferential.polynomialEmbedding]

/-- The rational solver uses `p d/dx + (-a)`, exactly the polynomial action. -/
theorem coordinate_action (p a f : ℚ[X]) :
    coordinate (action p a f) =
      RationalDifferential.differentialOperator ℚ
        (polyFraction p).value (polyFraction (negativeCoefficient a)).value (coordinate f) := by
  simp only [action_apply, negativeCoefficient_eq, polyFraction_value,
    RationalDifferential.differentialOperator_apply]
  change algebraMap ℚ[X] (RatFunc ℚ) (p * f.derivative - a * f) = _
  simp [coordinate, RationalDifferential.polynomialEmbedding,
    RationalDifferential.derivative_polynomial, sub_eq_add_neg]

/-- The seed image identity is automatic for every finite input list. -/
theorem listSpan_map_coordinate (fs : List ℚ[X]) :
    (listSpan fs).map coordinate = RationalListClosure.spanValues (fs.map polyFraction) := by
  rw [listSpan, Submodule.map_span, RationalListClosure.spanValues_eq_span]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨polyFraction f, ⟨f, hf, rfl⟩, (polyFraction_value f).symm⟩
  · rintro ⟨g, ⟨f, hf, rfl⟩, hg⟩
    exact ⟨f, hf, (polyFraction_value f).symm.trans hg.symm⟩

/-- The automatically built model identifies the entire generated scalar closure. -/
theorem closure_map_coordinate (p a : ℚ[X]) (fs : List ℚ[X]) :
    (closure p a fs).map coordinate =
      orbitClosure (RationalDifferential.differentialOperator ℚ
        (polyFraction p).value (polyFraction (negativeCoefficient a)).value)
        (RationalListClosure.spanValues (fs.map polyFraction)) := by
  rw [closure, SequentialTransport.map_orbitClosure coordinate (action p a) _
    (coordinate_action p a), listSpan_map_coordinate]

end
end Closure.PolynomialOrbitSolver
