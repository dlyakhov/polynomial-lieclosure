module

public import Closure.ExecutableRationalOrbit
public import Closure.RationalPrefixMatrix
public import Closure.ExecutableRationalLinearAlgebra

@[expose] public section

/-!
# Executable dependence tests for the actual rational orbit prefix

The iterates are computed from raw fraction data. A common denominator for
the actual finite family is used, independently of the conditional orbit
window from Stage 18. The finite rational matrix test is exact.
-/

namespace Closure.RationalExecutable

open Polynomial
open Closure.RationalInfinityInput (FractionData)

/-- Store the actual fraction data in an array-backed vector. Returning data,
rather than a function, keeps materialization outside repeated lookups. -/
def orbitPrefixData (lam a f : FractionData) (count : ℕ) : Vector FractionData count :=
  Vector.ofFn (fun i : Fin count => ExecutableRational.iterateFixed lam a f i.val)

/-- The indexed mathematical family represented by `orbitPrefixData`. -/
def orbitPrefix (lam a f : FractionData) (count : ℕ) : Fin count → FractionData :=
  fun i => (orbitPrefixData lam a f count)[i.val]

@[simp] theorem prefix_apply (lam a f : FractionData) (count : ℕ) (i : Fin count) :
    orbitPrefix lam a f count i = ExecutableRational.iterateFixed lam a f i.val := by
  simp [orbitPrefix, orbitPrefixData]

/-- A true result means that all `count` actual iterates are independent. -/
def prefixIndependent (lam a f : FractionData) (count : ℕ) : Bool :=
  let values := orbitPrefixData lam a f count
  let family : Fin count → FractionData := fun i => values[i.val]
  let table := RationalPrefixMatrix.coefficientMatrixData family
  ExecutableRationalLinearAlgebra.independentData table

theorem prefix_valid (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) (count : ℕ) (i : Fin count) :
    (orbitPrefix lam a f count i).Valid := by
  rw [prefix_apply]
  exact ExecutableRational.iterateFixed_valid lam a f hl ha hf i.val

noncomputable section
local instance ratFuncRationalAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

theorem prefix_value (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) (count : ℕ) (i : Fin count) :
    (orbitPrefix lam a f count i).value =
      (RationalDifferential.differentialOperator ℚ lam.value a.value ^ (i : ℕ)) f.value := by
  rw [prefix_apply]
  exact ExecutableRational.iterateFixed_value lam a f hl ha hf i.val

/-- The executable arithmetic test agrees with linear independence of the
actual rational iterates, with no finite-dimensionality hypothesis. -/
theorem prefixIndependent_eq_true_iff (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) (count : ℕ) :
    prefixIndependent lam a f count = true ↔
      LinearIndependent ℚ (fun i : Fin count =>
        (RationalDifferential.differentialOperator ℚ lam.value a.value ^ (i : ℕ)) f.value) := by
  unfold prefixIndependent
  rw [ExecutableRationalLinearAlgebra.independentData_eq_true_iff]
  simp only [RationalPrefixMatrix.coefficientMatrixData_get]
  change LinearIndependent ℚ (fun i => fun j =>
    RationalPrefixMatrix.coefficientMatrix (orbitPrefix lam a f count) j i) ↔ _
  rw [RationalPrefixMatrix.matrix_linearIndependent_iff _
    (prefix_valid lam a f hl ha hf count)]
  have heq : (fun i : Fin count => (orbitPrefix lam a f count i).value) =
      (fun i : Fin count =>
        (RationalDifferential.differentialOperator ℚ lam.value a.value ^ (i : ℕ)) f.value) :=
    funext (prefix_value lam a f hl ha hf count)
  rw [heq]

theorem prefixIndependent_eq_false_iff (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) (count : ℕ) :
    prefixIndependent lam a f count = false ↔
      ¬ LinearIndependent ℚ (fun i : Fin count =>
        (RationalDifferential.differentialOperator ℚ lam.value a.value ^ (i : ℕ)) f.value) := by
  exact Bool.eq_false_iff.trans (not_congr
    (prefixIndependent_eq_true_iff lam a f hl ha hf count))

end
end Closure.RationalExecutable
