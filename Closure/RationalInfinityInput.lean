module

public import Closure.RationalInfinityDecision
public import Closure.RationalResidueRootTest
public import Mathlib.Data.List.ToFinsupp

@[expose] public section

/-!
# Executable infinity bounds from numerator/denominator coefficient data

No fraction normalization, factorization, or polynomial arithmetic is used
by the executable routines.  The denominator may share arbitrary factors
with the numerator.  Only the semantic map to `RatFunc` is noncomputable.
-/

namespace Closure.RationalInfinityInput

open Polynomial
open Closure.RationalInfinity

/-- Dense coefficients in increasing order of exponent, with trailing zeros allowed. -/
def polynomialOfList (cs : List ℚ) : ℚ[X] :=
  Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff cs.toFinsupp)

@[simp] theorem polynomialOfList_coeff (cs : List ℚ) (i : ℕ) :
    (polynomialOfList cs).coeff i = cs.getD i 0 := rfl

/-- A fraction is supplied as two polynomials; validity is checked separately. -/
structure FractionData where
  numerator : ℚ[X]
  denominator : ℚ[X]

namespace FractionData

def ofLists (num den : List ℚ) : FractionData :=
  ⟨polynomialOfList num, polynomialOfList den⟩

def Valid (f : FractionData) : Prop := f.denominator ≠ 0

def isValid (f : FractionData) : Bool := !RationalResidueRoot.zeroTest f.denominator

def isZero (f : FractionData) : Bool := RationalResidueRoot.zeroTest f.numerator

def integerDegree (f : FractionData) : ℤ :=
  if f.isZero then 0 else (f.numerator.natDegree : ℤ) - (f.denominator.natDegree : ℤ)

def leadingRatio (f : FractionData) : ℚ :=
  f.numerator.leadingCoeff / f.denominator.leadingCoeff

/-- The mathematical rational function represented by the supplied coefficients. -/
noncomputable def value (f : FractionData) : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ) f.numerator /
    algebraMap ℚ[X] (RatFunc ℚ) f.denominator

theorem isValid_iff (f : FractionData) : f.isValid = true ↔ f.Valid := by
  simp [isValid, Valid, ← RationalResidueRoot.zeroTest_iff]

theorem isZero_iff_numerator (f : FractionData) : f.isZero = true ↔ f.numerator = 0 :=
  RationalResidueRoot.zeroTest_iff f.numerator

theorem value_eq_zero_iff (f : FractionData) (hf : f.Valid) : f.value = 0 ↔ f.numerator = 0 := by
  unfold value
  rw [div_eq_zero_iff]
  have hd : algebraMap ℚ[X] (RatFunc ℚ) f.denominator ≠ 0 := RatFunc.algebraMap_ne_zero hf
  simp only [hd, or_false]
  exact (RatFunc.algebraMap_injective ℚ).eq_iff' (map_zero _)

theorem isZero_iff_value (f : FractionData) (hf : f.Valid) : f.isZero = true ↔ f.value = 0 :=
  (isZero_iff_numerator f).trans (value_eq_zero_iff f hf).symm

theorem integerDegree_eq_value (f : FractionData) (hf : f.Valid) :
    f.integerDegree = f.value.intDegree := by
  by_cases hn : f.numerator = 0
  · have hz : f.isZero = true := (isZero_iff_numerator f).mpr hn
    simp [integerDegree, hz, value, hn]
  · have hz : f.isZero = false := Bool.eq_false_iff.mpr
      (fun h => hn ((isZero_iff_numerator f).mp h))
    simp only [integerDegree, hz, Bool.false_eq_true, ite_false, value]
    rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hn) (RatFunc.algebraMap_ne_zero hf),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]

/-- Nonreduced input fractions have the same leading ratio as their represented value. -/
theorem leadingRatio_eq_value (f : FractionData) :
    f.leadingRatio = RationalInfinityIndicial.leadingRatio f.value := by
  rw [← RationalInfinityIndicial.leadingCoeff_expansionAtInfinity]
  simp only [value, map_div₀, RationalInfinityIndicial.laurent_leadingCoeff_div,
    RationalInfinityIndicial.leadingCoeff_expansionAtInfinity_polynomial, leadingRatio]

end FractionData

/-- The singularity depth computed directly on input coefficient data. -/
def depth (lam a : FractionData) : ℤ :=
  max 0 (max (if lam.isZero then 0 else lam.integerDegree - 1)
    (if a.isZero then 0 else a.integerDegree))

def alpha (lam a : FractionData) : ℚ :=
  if lam.isZero = false ∧ lam.integerDegree = depth lam a + 1 then
    -lam.leadingRatio else 0

def beta (lam a : FractionData) : ℚ :=
  if a.isZero = false ∧ a.integerDegree = depth lam a then a.leadingRatio else 0

/-- The complete finite arithmetic at infinity; soundness assumes valid denominators. -/
def poleBound (lam a f : FractionData) : Option ℕ :=
  if depth lam a = 0 then some f.integerDegree.toNat else
    (RationalScalarIntegerRoot.find (alpha lam a) (beta lam a)).map
      (fun s => (-s).toNat)

theorem depth_eq_value (lam a : FractionData) (hl : lam.Valid) (ha : a.Valid) :
    depth lam a = depthAtInfinity lam.value a.value := by
  classical
  rw [depthAtInfinity_eq_degrees]
  simp only [depth, FractionData.isZero_iff_value lam hl, FractionData.isZero_iff_value a ha,
    FractionData.integerDegree_eq_value lam hl, FractionData.integerDegree_eq_value a ha]

theorem alpha_eq_value (lam a : FractionData) (hl : lam.Valid) (ha : a.Valid) :
    alpha lam a = RationalInfinityIndicial.alpha lam.value a.value := by
  classical
  have hz : lam.isZero = false ↔ lam.value ≠ 0 := by
    rw [Bool.eq_false_iff]
    exact not_congr (FractionData.isZero_iff_value lam hl)
  simp only [alpha, RationalInfinityIndicial.alpha, hz, depth_eq_value lam a hl ha,
    FractionData.integerDegree_eq_value lam hl, FractionData.leadingRatio_eq_value]

theorem beta_eq_value (lam a : FractionData) (hl : lam.Valid) (ha : a.Valid) :
    beta lam a = RationalInfinityIndicial.beta lam.value a.value := by
  classical
  have hz : a.isZero = false ↔ a.value ≠ 0 := by
    rw [Bool.eq_false_iff]
    exact not_congr (FractionData.isZero_iff_value a ha)
  simp only [beta, RationalInfinityIndicial.beta, hz, depth_eq_value lam a hl ha,
    FractionData.integerDegree_eq_value a ha, FractionData.leadingRatio_eq_value]

/-- The executable input routine is exactly the already verified abstract specification. -/
theorem poleBound_eq_value (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) :
    poleBound lam a f = RationalInfinityDecision.poleBound lam.value a.value f.value := by
  classical
  simp only [poleBound, RationalInfinityDecision.poleBound, depth_eq_value lam a hl ha,
    alpha_eq_value lam a hl ha, beta_eq_value lam a hl ha,
    FractionData.integerDegree_eq_value f hf]


/-- The four possible outcomes separate malformed data, the zero orbit,
a proved local obstruction, and a conditional pole bound. -/
inductive Result where
  | invalidInput
  | zeroOrbit
  | obstruction
  | bound (B : ℕ)
  deriving Repr, DecidableEq

/-- Validate the denominators and handle the zero seed before checking infinity. -/
def check (lam a f : FractionData) : Result :=
  if lam.isValid = true ∧ a.isValid = true ∧ f.isValid = true then
    if f.isZero then .zeroOrbit else
      match poleBound lam a f with
      | none => .obstruction
      | some B => .bound B
  else .invalidInput

theorem check_eq_bound_iff (lam a f : FractionData) (B : ℕ) :
    check lam a f = .bound B ↔
      lam.isValid = true ∧ a.isValid = true ∧ f.isValid = true ∧
        f.isZero = false ∧ poleBound lam a f = some B := by
  unfold check
  split_ifs with hv hz <;> cases hb : poleBound lam a f <;>
    simp_all

theorem check_eq_obstruction_iff (lam a f : FractionData) :
    check lam a f = .obstruction ↔
      lam.isValid = true ∧ a.isValid = true ∧ f.isValid = true ∧
        f.isZero = false ∧ poleBound lam a f = none := by
  unfold check
  split_ifs with hv hz <;> cases hb : poleBound lam a f <;>
    simp_all

theorem check_eq_zeroOrbit_iff (lam a f : FractionData) :
    check lam a f = .zeroOrbit ↔
      lam.isValid = true ∧ a.isValid = true ∧ f.isValid = true ∧ f.isZero = true := by
  unfold check
  split_ifs with hv hz <;> cases hb : poleBound lam a f <;> simp_all

theorem check_eq_invalidInput_iff (lam a f : FractionData) :
    check lam a f = .invalidInput ↔ ¬ (lam.Valid ∧ a.Valid ∧ f.Valid) := by
  rw [← FractionData.isValid_iff, ← FractionData.isValid_iff, ← FractionData.isValid_iff]
  unfold check
  split_ifs with hv hz <;> cases hb : poleBound lam a f <;> simp_all

/-- Every returned bound carries the already proved mathematical certificate. -/
theorem check_eq_bound_certificate (lam a f : FractionData) (B : ℕ)
    (hcheck : check lam a f = .bound B) :
    RationalInfinityCertificate.Certificate lam.value a.value f.value B := by
  obtain ⟨hl, ha, hf, _, hb⟩ := (check_eq_bound_iff lam a f B).mp hcheck
  have hlv := (FractionData.isValid_iff lam).mp hl
  have hav := (FractionData.isValid_iff a).mp ha
  have hfv := (FractionData.isValid_iff f).mp hf
  rw [poleBound_eq_value lam a f hlv hav hfv] at hb
  exact RationalInfinityDecision.poleBound_eq_some_certificate _ _ _ _ hb

theorem check_eq_zeroOrbit_value_eq_zero (lam a f : FractionData)
    (hcheck : check lam a f = .zeroOrbit) : f.value = 0 := by
  obtain ⟨_, _, hf, hz⟩ := (check_eq_zeroOrbit_iff lam a f).mp hcheck
  exact (FractionData.isZero_iff_value f ((FractionData.isValid_iff f).mp hf)).mp hz

noncomputable section
local instance ratFuncRationalAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

/-- A rejection of valid, nonzero data proves the rational cyclic space infinite. -/
theorem check_eq_obstruction_infinite (lam a f : FractionData)
    (hcheck : check lam a f = .obstruction) :
    ¬ FiniteDimensional ℚ (CyclicOperators.cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) := by
  obtain ⟨hl, ha, hf, hz, hb⟩ := (check_eq_obstruction_iff lam a f).mp hcheck
  have hlv := (FractionData.isValid_iff lam).mp hl
  have hav := (FractionData.isValid_iff a).mp ha
  have hfv := (FractionData.isValid_iff f).mp hf
  have hf0 : f.value ≠ 0 := by
    intro heq
    have htrue := (FractionData.isZero_iff_value f hfv).mpr heq
    simp [hz] at htrue
  rw [poleBound_eq_value lam a f hlv hav hfv] at hb
  exact RationalInfinityDecision.poleBound_eq_none_infinite _ _ _ hf0 hb

theorem check_eq_zeroOrbit_finite (lam a f : FractionData)
    (hcheck : check lam a f = .zeroOrbit) :
    FiniteDimensional ℚ (CyclicOperators.cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) := by
  have hz := check_eq_zeroOrbit_value_eq_zero lam a f hcheck
  apply CyclicOperators.cyclicSpan_finiteDimensional_of_aeval_eq_zero _ _ (1 : ℚ[X]) one_ne_zero
  simp [hz]

end
end Closure.RationalInfinityInput
