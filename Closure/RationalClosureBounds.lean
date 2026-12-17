module

public import Closure.RationalMixedClosure
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# Dimension bounds for finite spanning-list answers

Concatenated cyclic bases may overlap. Their total list length therefore
provides an upper bound on dimension, without asserting independence or
equality. These bounds refer to the exact subspaces computed by the list,
successive, and (under the stated commutator condition) mixed-word solvers.
-/

namespace Closure.RationalListClosure

open Closure.RationalInfinityInput (FractionData)
open Closure.RationalFiniteInput (Place)
open Closure.SingleOperator

noncomputable section

local instance closureBoundsRatFuncAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

/-- Repetitions and linear dependencies can only reduce the dimension below
the length of the stored list. No fraction-validity assumption is needed. -/
theorem spanValues_finrank_le_length (fs : List FractionData) :
    Module.finrank ℚ (spanValues fs) ≤ fs.length := by
  have hb := finrank_range_le_card (R := ℚ)
    (fun i : Fin fs.toArray.size => ((fs.toArray.toVector)[i.val]).value)
  change Module.finrank ℚ (Submodule.span ℚ
    (Set.range (fun i : Fin fs.toArray.size => ((fs.toArray.toVector)[i.val]).value))) ≤ _ at hb
  rw [← spanValues_vector] at hb
  simpa [Vector.toList] using hb

/-- A positive one-operator answer supplies a certified dimension bound. -/
theorem check_finite_finrank_le_length (qs : List Place) (lam a : FractionData)
    (fs gs : List FractionData) (h : check qs lam a fs = .finiteSpan gs) :
    Module.finrank ℚ
      (orbitClosure (RationalDifferential.differentialOperator ℚ lam.value a.value)
        (spanValues fs)) ≤ gs.length := by
  rw [← (check_finite_sound qs lam a fs gs h).2]
  exact spanValues_finrank_le_length gs

end
end Closure.RationalListClosure

namespace Closure.RationalSequentialClosure

open Closure.RationalInfinityInput (FractionData)
open Closure.RationalFiniteInput (Place)
open Closure.RationalListClosure (spanValues)
open Closure.SequentialOperators

noncomputable section

local instance sequentialBoundsRatFuncAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

/-- Every finite successive-closure result has dimension at most its output length. -/
theorem check_finite_finrank_le_length {ι : Type*}
    (qs : List Place) (O : ι → OperatorData) (is : List ι)
    (fs gs : List FractionData) (h : check qs O is fs = .finiteSpan gs) :
    Module.finrank ℚ (sequenceClosure (fun i => (O i).value) is (spanValues fs)) ≤
      gs.length := by
  rw [← (check_finite_sound qs O is fs gs h).2]
  exact RationalListClosure.spanValues_finrank_le_length gs

end
end Closure.RationalSequentialClosure

namespace Closure.RationalMixedClosure

open Closure.RationalInfinityInput (FractionData)
open Closure.RationalFiniteInput (Place)
open Closure.RationalSequentialClosure (OperatorData)

noncomputable section

local instance mixedBoundsRatFuncAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

/-- The full mixed-word dimension has this bound when the commutator
hypothesis identifies it with the completed sequence of closures. -/
theorem check_finite_finrank_le_length {m : ℕ}
    (qs : List Place) (O : Fin m → OperatorData) (fs gs : List FractionData)
    (hcomm : Closure.OrderedOperators.LinearCommutators (fun i => (O i).value))
    (h : RationalSequentialClosure.check qs O (List.finRange m) fs = .finiteSpan gs) :
    Module.finrank ℚ (mixedSpan O fs) ≤ gs.length := by
  rw [← (check_finite_sound qs O fs gs hcomm h).2]
  exact RationalListClosure.spanValues_finrank_le_length gs

end
end Closure.RationalMixedClosure
