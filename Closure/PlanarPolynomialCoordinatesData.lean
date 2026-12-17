module

public import Closure.PlanarFieldIndependence

@[expose] public section

/-!
# Exact finite polynomial-family data

An arbitrary stored bivariate polynomial is embedded as the horizontal
component of a planar field. The existing faithful coefficient-column test
therefore gives an exact rational independence test for polynomial families.
Finite linear combinations retain their exact length in a stored vector.
-/

namespace Closure.PlanarPolynomialCoordinates

open Closure.PlanarPolynomial (BivariateData FieldData polynomialValue)
open scoped BigOperators

/-- Embed a polynomial as the horizontal component of a stored field. -/
def horizontal (p : BivariateData) : FieldData := ⟨p,[]⟩

/-- Exact rational independence of arbitrary bivariate polynomials. -/
def independent (bs : List BivariateData) : Bool :=
  PlanarFieldIndependence.independent (bs.map horizontal)

/-- A finite raw polynomial combination, with one coefficient per input. -/
def linearCombination : (bs : List BivariateData) → Vector ℚ bs.length → BivariateData
  | [], _ => []
  | p :: ps, c =>
      PlanarPolynomial.add (PlanarPolynomial.scale c[0] p)
        (linearCombination ps (Vector.ofFn (fun i : Fin ps.length => c[i.succ.val])))

noncomputable section

/-- The faithful semantic horizontal embedding of the complete polynomial ring. -/
def horizontalMap : Generic.Poly ℚ →ₗ[ℚ] Generic.PolyDer ℚ where
  toFun p := MvPolynomial.mkDerivation ℚ ![p,0]
  map_add' p q := by
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i <;> simp
  map_smul' c p := by
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i <;> simp

theorem horizontalMap_injective : Function.Injective horizontalMap := by
  intro p q h
  have hx := congrArg (fun D : Generic.PolyDer ℚ => D (MvPolynomial.X 0)) h
  simpa [horizontalMap] using hx

@[simp] theorem horizontal_value (p : BivariateData) :
    (horizontal p).value = horizontalMap (polynomialValue p) := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i <;>
    simp [horizontal,horizontalMap,PlanarPolynomial.polynomialValue,PlanarPolynomial.decode]

/-- The Boolean polynomial test is exactly semantic linear independence. -/
theorem independent_spec (bs : List BivariateData) : independent bs = true ↔
    LinearIndependent ℚ (GreedyBasis.family polynomialValue bs) := by
  rw [independent,PlanarFieldIndependence.independent_eq_true_iff]
  have hv := horizontalMap.linearIndependent_iff
    (v := GreedyBasis.family polynomialValue bs)
    (LinearMap.ker_eq_bot.mpr horizontalMap_injective)
  let e : Fin (bs.map horizontal).length ≃ Fin bs.length :=
    finCongr (List.length_map (f := horizontal))
  refine (linearIndependent_equiv' e
    (f := horizontalMap ∘ GreedyBasis.family polynomialValue bs) ?_).trans hv
  funext i
  simp [e,Function.comp_def,GreedyBasis.family]

theorem independent_eq_true_iff (bs : List BivariateData) : independent bs = true ↔
    LinearIndependent ℚ (GreedyBasis.family polynomialValue bs) := independent_spec bs

theorem independent_eq_false_iff (bs : List BivariateData) : independent bs = false ↔
    ¬ LinearIndependent ℚ (GreedyBasis.family polynomialValue bs) :=
  Bool.eq_false_iff.trans (not_congr (independent_spec bs))

/-- Raw linear combinations agree with the full semantic polynomial sum. -/
@[simp] theorem linearCombination_value (bs : List BivariateData) (c : Vector ℚ bs.length) :
    polynomialValue (linearCombination bs c) =
      ∑ i : Fin bs.length, c[i.val] • polynomialValue (bs.get i) := by
  induction bs with
  | nil => simp [linearCombination,PlanarPolynomial.polynomialValue]
  | cons p ps ih =>
      simp only [linearCombination,PlanarPolynomial.polynomialValue_add,
        PlanarPolynomial.polynomialValue_scale,ih,List.length_cons,Fin.sum_univ_succ]
      simp

end
end Closure.PlanarPolynomialCoordinates
