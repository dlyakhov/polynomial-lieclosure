module

public import Closure.RationalFiniteInputData
public import Closure.RationalFinitePoleDecision

@[expose] public section

/-!
# Executable local orbit checks at a certified finite place

The input fractions need not be reduced. The polynomial representing the
place carries proofs of monicity and irreducibility. Its powers are removed
by a terminating executable procedure; every residue coefficient is then
computed by ordinary finite polynomial arithmetic.

The executable result agrees with the complete local specification of Stage
16. A rejection proves infinite-dimensionality. A returned pole bound is
conditional on finite-dimensionality and is not by itself a finite-orbit test.
-/

namespace Closure.RationalFiniteInput

open Polynomial
open Closure.RationalInfinityInput (FractionData)

/-- The coefficient of the integer unknown, after clearing regular denominators. -/
def pencilA (q : Place) (lam a : FractionData) (r : ℕ) : ℚ[X] :=
  ExecutablePolynomial.modByMonic
    (ExecutablePolynomial.mul (scaledDerivativeData q lam r).numerator
      (scaledMultiplierData q a r).denominator) q.polynomial

/-- The constant coefficient of the reduced residue pencil. -/
def pencilB (q : Place) (lam a : FractionData) (r : ℕ) : ℚ[X] :=
  ExecutablePolynomial.modByMonic
    (ExecutablePolynomial.mul (scaledMultiplierData q a r).numerator
      (scaledDerivativeData q lam r).denominator) q.polynomial

def integerRoot (q : Place) (lam a : FractionData) (r : ℕ) : Option ℤ :=
  RationalResidueRoot.findIntegerRoot (pencilA q lam a r) (pencilB q lam a r)

/-- All arithmetic in this local pole-bound function is executable. -/
def poleBound (q : Place) (lam a f : FractionData) : Option ℕ :=
  if depth q lam a = 0 then some (seedPole q f) else
    (integerRoot q lam a (depth q lam a).toNat).map (fun s => (-s).toNat)

inductive Result where
  | invalidInput
  | zeroOrbit
  | obstruction
  | bound (B : ℕ)
  deriving Repr, DecidableEq

/-- Validate fractions and the zero seed before making a local orbit decision.
The mathematical validity of the supplied place is enforced by its type. -/
def check (q : Place) (lam a f : FractionData) : Result :=
  if lam.isValid = true ∧ a.isValid = true ∧ f.isValid = true then
    if f.isZero then .zeroOrbit else
      match poleBound q lam a f with
      | none => .obstruction
      | some B => .bound B
  else .invalidInput

noncomputable section
local instance ratFuncRationalAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

theorem pencilA_eq (q : Place) (lam a : FractionData) (r : ℕ) :
    pencilA q lam a r =
      ((scaledDerivativeData q lam r).numerator *
        (scaledMultiplierData q a r).denominator) %ₘ q.polynomial := by
  simp only [pencilA, ExecutablePolynomial.modByMonic_eq_all, ExecutablePolynomial.mul_eq]

theorem pencilB_eq (q : Place) (lam a : FractionData) (r : ℕ) :
    pencilB q lam a r =
      ((scaledMultiplierData q a r).numerator *
        (scaledDerivativeData q lam r).denominator) %ₘ q.polynomial := by
  simp only [pencilB, ExecutablePolynomial.modByMonic_eq_all, ExecutablePolynomial.mul_eq]

section Root
variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The raw fraction pencil is precisely the actual Laurent indicial equation. -/
theorem fraction_pencil_iff_indicial (q : Place) (c : K)
    (hc : Polynomial.aeval c q.polynomial = 0) (lam a : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (r : ℕ) (hr : 0 < r)
    (hdepth : (r : ℤ) = depth q lam a) (s : ℤ) :
    Polynomial.aeval c (scaledDerivativeData q lam r).numerator /
        Polynomial.aeval c (scaledDerivativeData q lam r).denominator * (s : K) +
      Polynomial.aeval c (scaledMultiplierData q a r).numerator /
        Polynomial.aeval c (scaledMultiplierData q a r).denominator = 0 ↔
      RationalPrimeLocalOrbit.indicialAtRoot c lam.value a.value s = 0 := by
  have hA : (RationalFiniteIndicial.expansion c
      (RationalFiniteIndicial.scaledDerivative q.polynomial lam.value r)).coeff 0 =
      Polynomial.aeval c (scaledDerivativeData q lam r).numerator /
        Polynomial.aeval c (scaledDerivativeData q lam r).denominator := by
    rw [← scaledDerivativeData_value q lam a r hr hdepth]
    exact RationalRawFractionLocal.coeff_zero_value q.polynomial q.irreducible c hc _ _
      (scaledDerivativeData_regular q lam hl r)
  have hB : (RationalFiniteIndicial.expansion c
      (RationalFiniteIndicial.scaledMultiplier q.polynomial a.value r)).coeff 0 =
      Polynomial.aeval c (scaledMultiplierData q a r).numerator /
        Polynomial.aeval c (scaledMultiplierData q a r).denominator := by
    rw [← scaledMultiplierData_value q lam a r hdepth]
    exact RationalRawFractionLocal.coeff_zero_value q.polynomial q.irreducible c hc _ _
      (scaledMultiplierData_regular q a ha r)
  have h := RationalFiniteIndicial.scaled_pencil_zero_iff_indicial
    q.polynomial q.irreducible c hc lam.value a.value r hr
    (hdepth.trans (depth_eq_value q lam a hl ha)) s
  rw [hA, hB] at h
  exact h

/-- Every returned integer is a root of the actual local indicial equation. -/
theorem integerRoot_eq_some_sound (q : Place) (c : K)
    (hc : Polynomial.aeval c q.polynomial = 0) (lam a : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (r : ℕ) (hr : 0 < r)
    (hdepth : (r : ℤ) = depth q lam a) (s : ℤ)
    (hs : integerRoot q lam a r = some s) :
    RationalPrimeLocalOrbit.indicialAtRoot c lam.value a.value s = 0 := by
  apply (fraction_pencil_iff_indicial q c hc lam a hl ha r hr hdepth s).mp
  apply RationalResiduePencil.findIntegerRoot_fractions_eq_some_sound
    q.polynomial q.irreducible q.monic c hc _ _ _ _
    (scaledDerivativeData_regular q lam hl r) (scaledMultiplierData_regular q a ha r) s
  simpa only [integerRoot, pencilA_eq, pencilB_eq] using hs

/-- Completeness excludes all integer roots, with no search bound. -/
theorem integerRoot_isSome_iff (q : Place) (c : K)
    (hc : Polynomial.aeval c q.polynomial = 0) (lam a : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (r : ℕ) (hr : 0 < r)
    (hdepth : (r : ℤ) = depth q lam a) :
    (integerRoot q lam a r).isSome = true ↔
      ∃ s : ℤ, RationalPrimeLocalOrbit.indicialAtRoot c lam.value a.value s = 0 := by
  simp only [integerRoot, pencilA_eq, pencilB_eq]
  rw [RationalResiduePencil.findIntegerRoot_fractions_isSome_iff
    q.polynomial q.irreducible q.monic c hc _ _ _ _
    (scaledDerivativeData_regular q lam hl r) (scaledMultiplierData_regular q a ha r)]
  exact exists_congr fun s => fraction_pencil_iff_indicial q c hc lam a hl ha r hr hdepth s

theorem integerRoot_eq_none_iff (q : Place) (c : K)
    (hc : Polynomial.aeval c q.polynomial = 0) (lam a : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (r : ℕ) (hr : 0 < r)
    (hdepth : (r : ℤ) = depth q lam a) :
    integerRoot q lam a r = none ↔
      ¬ ∃ s : ℤ, RationalPrimeLocalOrbit.indicialAtRoot c lam.value a.value s = 0 := by
  rw [← integerRoot_isSome_iff q c hc lam a hl ha r hr hdepth]
  cases integerRoot q lam a r <;> simp

end Root

/-- The executable coefficient calculation agrees with the Stage 16 specification. -/
theorem integerRoot_eq_value (q : Place) (lam a : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (r : ℕ) (hr : 0 < r)
    (hdepth : (r : ℤ) = depth q lam a) :
    integerRoot q lam a r =
      RationalFiniteIndicialDecision.findRoot q.polynomial lam.value a.value r := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ)
    q.polynomial q.irreducible.degree_pos.ne'
  have hd := hdepth.trans (depth_eq_value q lam a hl ha)
  cases hs : integerRoot q lam a r with
  | none =>
    exact ((RationalFiniteIndicialDecision.findRoot_eq_none_iff q.polynomial
      q.irreducible q.monic c hc lam.value a.value r hr hd).mpr
        ((integerRoot_eq_none_iff q c hc lam a hl ha r hr hdepth).mp hs)).symm
  | some s =>
    exact ((RationalFiniteIndicialDecision.findRoot_eq_some_iff q.polynomial
      q.irreducible q.monic c hc lam.value a.value r hr hd s).mpr
        (integerRoot_eq_some_sound q c hc lam a hl ha r hr hdepth s hs)).symm

/-- Exact semantic refinement, including the regular branch and the zero seed. -/
theorem poleBound_eq_value (q : Place) (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) :
    poleBound q lam a f =
      RationalFinitePoleDecision.poleBound q.polynomial lam.value a.value f.value := by
  classical
  simp only [poleBound, RationalFinitePoleDecision.poleBound, ← depth_eq_value q lam a hl ha]
  split_ifs with hr
  · rw [seedPole_eq_value q f hf]
  · have hpos : 0 < depth q lam a := lt_of_le_of_ne (depth_nonneg q lam a) (Ne.symm hr)
    have hcast : ((depth q lam a).toNat : ℤ) = depth q lam a :=
      Int.toNat_of_nonneg (depth_nonneg q lam a)
    rw [integerRoot_eq_value q lam a hl ha _ (by omega) hcast]

theorem check_eq_bound_iff (q : Place) (lam a f : FractionData) (B : ℕ) :
    check q lam a f = .bound B ↔
      lam.isValid = true ∧ a.isValid = true ∧ f.isValid = true ∧
        f.isZero = false ∧ poleBound q lam a f = some B := by
  unfold check
  split_ifs with hv hz <;> cases hb : poleBound q lam a f <;> simp_all

theorem check_eq_obstruction_iff (q : Place) (lam a f : FractionData) :
    check q lam a f = .obstruction ↔
      lam.isValid = true ∧ a.isValid = true ∧ f.isValid = true ∧
        f.isZero = false ∧ poleBound q lam a f = none := by
  unfold check
  split_ifs with hv hz <;> cases hb : poleBound q lam a f <;> simp_all

theorem check_eq_zeroOrbit_iff (q : Place) (lam a f : FractionData) :
    check q lam a f = .zeroOrbit ↔
      lam.isValid = true ∧ a.isValid = true ∧ f.isValid = true ∧ f.isZero = true := by
  unfold check
  split_ifs with hv hz <;> cases hb : poleBound q lam a f <;> simp_all

theorem check_eq_invalidInput_iff (q : Place) (lam a f : FractionData) :
    check q lam a f = .invalidInput ↔ ¬ (lam.Valid ∧ a.Valid ∧ f.Valid) := by
  rw [← FractionData.isValid_iff, ← FractionData.isValid_iff, ← FractionData.isValid_iff]
  unfold check
  split_ifs with hv hz <;> cases hb : poleBound q lam a f <;> simp_all

/-- A computed local bound supplies a genuine certificate for the input operator. -/
theorem check_eq_bound_certificate (q : Place) (lam a f : FractionData) (B : ℕ)
    (hcheck : check q lam a f = .bound B) :
    Nonempty (RationalFinitePoleCertificate.Certificate (K := AlgebraicClosure ℚ)
      lam.value a.value f.value q.polynomial B) := by
  obtain ⟨hl, ha, hf, _, hb⟩ := (check_eq_bound_iff q lam a f B).mp hcheck
  rw [poleBound_eq_value q lam a f ((FractionData.isValid_iff lam).mp hl)
    ((FractionData.isValid_iff a).mp ha) ((FractionData.isValid_iff f).mp hf)] at hb
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ)
    q.polynomial q.irreducible.degree_pos.ne'
  exact RationalFinitePoleDecision.poleBound_eq_some_certificate q.polynomial
    q.irreducible q.monic c hc lam.value a.value f.value B hb

/-- A rejection proves infinite-dimensionality of the original rational orbit. -/
theorem check_eq_obstruction_infinite (q : Place) (lam a f : FractionData)
    (hcheck : check q lam a f = .obstruction) :
    ¬ FiniteDimensional ℚ (CyclicOperators.cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) := by
  obtain ⟨hl, ha, hf, hz, hb⟩ := (check_eq_obstruction_iff q lam a f).mp hcheck
  have hlv := (FractionData.isValid_iff lam).mp hl
  have hav := (FractionData.isValid_iff a).mp ha
  have hfv := (FractionData.isValid_iff f).mp hf
  have hf0 : f.value ≠ 0 := by
    intro heq
    have htrue := (FractionData.isZero_iff_value f hfv).mpr heq
    simp [hz] at htrue
  rw [poleBound_eq_value q lam a f hlv hav hfv] at hb
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ)
    q.polynomial q.irreducible.degree_pos.ne'
  exact RationalFinitePoleDecision.poleBound_eq_none_infinite q.polynomial
    q.irreducible q.monic c hc lam.value a.value f.value hf0 hb

theorem check_eq_zeroOrbit_value_eq_zero (q : Place) (lam a f : FractionData)
    (hcheck : check q lam a f = .zeroOrbit) : f.value = 0 := by
  obtain ⟨_, _, hf, hz⟩ := (check_eq_zeroOrbit_iff q lam a f).mp hcheck
  exact (FractionData.isZero_iff_value f ((FractionData.isValid_iff f).mp hf)).mp hz

theorem check_eq_zeroOrbit_finite (q : Place) (lam a f : FractionData)
    (hcheck : check q lam a f = .zeroOrbit) :
    FiniteDimensional ℚ (CyclicOperators.cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) := by
  have hz := check_eq_zeroOrbit_value_eq_zero q lam a f hcheck
  apply CyclicOperators.cyclicSpan_finiteDimensional_of_aeval_eq_zero _ _ (1 : ℚ[X]) one_ne_zero
  simp [hz]

theorem check_eq_bound_denom_bound (q : Place) (lam a f : FractionData) (B : ℕ)
    (hcheck : check q lam a f = .bound B)
    [FiniteDimensional ℚ (CyclicOperators.cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value)]
    (g : RatFunc ℚ) (hg : g ∈ CyclicOperators.cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) :
    multiplicity q.polynomial g.denom ≤ B := by
  obtain ⟨cert⟩ := check_eq_bound_certificate q lam a f B hcheck
  exact cert.denom_multiplicity_bound lam.value a.value f.value
    q.polynomial q.irreducible B g hg

/-- Every valid nonzero finite orbit obtains a local bound from this executable test. -/
theorem finiteOrbit_exists_bound (q : Place) (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) (hf0 : f.value ≠ 0)
    [FiniteDimensional ℚ (CyclicOperators.cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value)] :
    ∃ B : ℕ, check q lam a f = .bound B := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ)
    q.polynomial q.irreducible.degree_pos.ne'
  obtain ⟨B, hb⟩ := RationalFinitePoleDecision.finiteOrbit_exists_some q.polynomial
    q.irreducible q.monic c hc lam.value a.value f.value hf0
  have hz : f.isZero = false := Bool.eq_false_iff.mpr
    (fun h => hf0 ((FractionData.isZero_iff_value f hf).mp h))
  refine ⟨B, (check_eq_bound_iff q lam a f B).mpr ⟨
    (FractionData.isValid_iff lam).mpr hl, (FractionData.isValid_iff a).mpr ha,
    (FractionData.isValid_iff f).mpr hf, hz, ?_⟩⟩
  rw [poleBound_eq_value q lam a f hl ha hf]
  exact hb

end
end Closure.RationalFiniteInput
