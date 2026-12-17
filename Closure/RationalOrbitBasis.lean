module

public import Closure.CyclicOrbitBasis
public import Closure.RationalOrbitDimension

@[expose] public section

/-!
# The power basis certified by a finite rational-orbit answer

The basis consists of the actual iterates of the original rational operator.
Its length is the dimension returned by the Stage 21 solver. Validity,
coverage, minimality, and independence are not additional hypotheses: the
finite answer itself supplies everything needed for the construction.
-/

namespace Closure.RationalMinimal

open Polynomial
open Closure.RationalInfinityInput (FractionData polynomialOfList)
open Closure.RationalFiniteInput (Place)
open Closure.CyclicOperators

/-- Compute the first `d` original rational iterates as stored fraction data.
The dimension is read from a finite solver answer; no further rank search
or dependence search is performed here. -/
def basisData (lam a f : FractionData) (d : ℕ) : Vector FractionData d :=
  RationalExecutable.orbitPrefixData lam a f d

/-- A finite answer implies validity of all three supplied rational fractions. -/
theorem finiteOrbit_valid_inputs (qs : List Place) (lam a f : FractionData)
    (cs : List ℚ) (d : ℕ) (h : check qs lam a f = .finiteOrbit cs d) :
    lam.Valid ∧ a.Valid ∧ f.Valid := by
  by_contra hn
  have hi := (check_eq_invalidInput_iff qs lam a f).mpr hn
  rw [h] at hi
  cases hi

/-- Every stored basis fraction has a nonzero denominator. -/
theorem basisData_valid (qs : List Place) (lam a f : FractionData)
    (cs : List ℚ) (d : ℕ) (h : check qs lam a f = .finiteOrbit cs d) (i : Fin d) :
    ((basisData lam a f d)[i.val]).Valid := by
  obtain ⟨hl, ha, hf⟩ := finiteOrbit_valid_inputs qs lam a f cs d h
  exact RationalExecutable.prefix_valid lam a f hl ha hf d i

noncomputable section

local instance orbitBasisRatFuncAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

/-- The powers before the degree of the Stage 20 output form an actual basis. -/
def annihilatorBasis (qs : List Place) (lam a f : FractionData)
    (cs : List ℚ) (h : RationalAnnihilator.check qs lam a f = .finiteOrbit cs) :
    Module.Basis (Fin (polynomialOfList cs).natDegree) ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) :=
  basisOfAnnihilator _ _ (polynomialOfList cs)
    (RationalAnnihilator.check_eq_finiteOrbit_sound qs lam a f cs h).1
    (RationalAnnihilator.check_eq_finiteOrbit_sound qs lam a f cs h).2
    (check_eq_finiteOrbit_monic_independent qs lam a f cs h).2

@[simp] theorem annihilatorBasis_apply (qs : List Place) (lam a f : FractionData)
    (cs : List ℚ) (h : RationalAnnihilator.check qs lam a f = .finiteOrbit cs)
    (i : Fin (polynomialOfList cs).natDegree) :
    (annihilatorBasis qs lam a f cs h i : RatFunc ℚ) =
      (RationalDifferential.differentialOperator ℚ lam.value a.value ^ i.val) f.value := by
  simp [annihilatorBasis]

/-- The Stage 21 reported dimension indexes the same certified power basis. -/
def finiteOrbitBasis (qs : List Place) (lam a f : FractionData)
    (cs : List ℚ) (d : ℕ) (h : check qs lam a f = .finiteOrbit cs d) :
    Module.Basis (Fin d) ℚ (cyclicSpan
      (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value) :=
  (annihilatorBasis qs lam a f cs
    ((check_eq_finiteOrbit_iff qs lam a f cs d).mp h).1).reindex
      (finCongr ((check_eq_finiteOrbit_iff qs lam a f cs d).mp h).2.symm)

/-- Entry `i` of the certified basis is exactly the `i`-th original iterate. -/
@[simp] theorem finiteOrbitBasis_apply (qs : List Place) (lam a f : FractionData)
    (cs : List ℚ) (d : ℕ) (h : check qs lam a f = .finiteOrbit cs d) (i : Fin d) :
    (finiteOrbitBasis qs lam a f cs d h i : RatFunc ℚ) =
      (RationalDifferential.differentialOperator ℚ lam.value a.value ^ i.val) f.value := by
  simp [finiteOrbitBasis, Module.Basis.reindex_apply]

/-- The executable fraction data represent exactly the certified basis,
with the same order and the same number of elements. -/
theorem basisData_value (qs : List Place) (lam a f : FractionData)
    (cs : List ℚ) (d : ℕ) (h : check qs lam a f = .finiteOrbit cs d) (i : Fin d) :
    ((basisData lam a f d)[i.val]).value =
      (finiteOrbitBasis qs lam a f cs d h i : RatFunc ℚ) := by
  obtain ⟨hl, ha, hf⟩ := finiteOrbit_valid_inputs qs lam a f cs d h
  rw [finiteOrbitBasis_apply]
  exact RationalExecutable.prefix_value lam a f hl ha hf d i

/-- The first `d` iterates span the whole rational cyclic space. -/
theorem finiteOrbit_span (qs : List Place) (lam a f : FractionData)
    (cs : List ℚ) (d : ℕ) (h : check qs lam a f = .finiteOrbit cs d) :
    cyclicSpan (RationalDifferential.differentialOperator ℚ lam.value a.value) f.value =
      Submodule.span ℚ (Set.range (fun i : Fin d =>
        (RationalDifferential.differentialOperator ℚ lam.value a.value ^ i.val) f.value)) := by
  simpa only [finiteOrbitBasis_apply] using
    (span_coe_basis _ (finiteOrbitBasis qs lam a f cs d h)).symm

end
end Closure.RationalMinimal
