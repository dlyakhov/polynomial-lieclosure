module

public import Closure.PlaneC1SymbolCoefficientBridge
public import Closure.PlanarPolynomialClosure

@[expose] public section

/-!
# Stage 35 — Lie-word provenance and the coefficient-to-C1 theorem

Every stored word is interpreted in the *original* finite list of rational
fields. The interpretation is exact: brackets use the verified coefficient
routine and all operations preserve membership in the original Lie algebra.

`Proposal` additionally supplies finite rational Taylor and symbol coefficient
checks.  `Proposal.infinite` is the desired end-to-end correctness theorem:
if all those checks are proved, the original generated Lie algebra over `ℚ`
*cannot* be finite-dimensional. There is no appeal to untrusted Python output.
-/

namespace Closure.PlanarC1

open Closure.PlanarPolynomial (FieldData)
open Closure.Plane.C1

/-- A finite exact expression in the original input generators. -/
inductive Word (ι : Type*) where
  | generator : ι → Word ι
  | bracket : Word ι → Word ι → Word ι
  | add : Word ι → Word ι → Word ι
  | scale : ℚ → Word ι → Word ι

/-- Evaluates a Lie word with *rational* polynomial arithmetic, never `ℂ`.
Using `Fin ds.length` prevents referencing nonexistent input generators. -/
def eval (ds : List FieldData) : Word (Fin ds.length) → FieldData
  | .generator i => ds.get i
  | .bracket u v => (eval ds u).bracket (eval ds v)
  | .add u v => (eval ds u).add (eval ds v)
  | .scale c u => FieldData.scale c (eval ds u)

/-- Every evaluated word belongs to the Lie algebra of the input fields. -/
theorem eval_mem_generated (ds : List FieldData)
    (w : Word (Fin ds.length)) :
    (eval ds w).value ∈ PlanarPolynomialClosure.generated ds := by
  induction w with
  | generator i =>
      exact LieSubalgebra.subset_lieSpan
        (List.mem_map.mpr ⟨ds.get i, List.get_mem ds i, rfl⟩)
  | bracket u v hu hv =>
      simpa only [eval, FieldData.bracket_value] using
        (PlanarPolynomialClosure.generated ds).lie_mem hu hv
  | add u v hu hv =>
      simpa only [eval, FieldData.add_value] using
        (PlanarPolynomialClosure.generated ds).add_mem hu hv
  | scale c u hu =>
      simpa only [eval, FieldData.scale_value] using
        (PlanarPolynomialClosure.generated ds).smul_mem c hu

/-- Full proof-carrying data. The lowest terms are certified *over ℚ*.
The symbol fields are justified by finite coefficient comparisons.
No premise asserts non-finite-dimensionality or a ready-made C1 witness. -/
structure Proposal (ds : List FieldData) where
  point : Fin 2 → ℚ
  firstWord : Word (Fin ds.length)
  secondWord : Word (Fin ds.length)
  firstHead : FieldData
  secondHead : FieldData
  firstDegree : ℕ
  secondDegree : ℕ
  firstRaw : CoordinateHead point (eval ds firstWord).value firstHead.value firstDegree
  secondRaw : CoordinateHead point (eval ds secondWord).value secondHead.value secondDegree
  firstChart : Closure.Plane.HomogeneousField
  secondChart : Closure.Plane.HomogeneousField
  firstDegree_eq : firstChart.val.mu + 1 = firstDegree
  secondDegree_eq : secondChart.val.mu + 1 = secondDegree
  firstChart_eq : firstChart.val.toDerivation = complexField firstHead.value
  secondChart_eq : secondChart.val.toDerivation = complexField secondHead.value
  line : Option ℂ
  firstSymbol : RationalData
  secondSymbol : RationalData
  firstSymbol_check : SymbolCoefficientCheck firstChart line firstSymbol
  secondSymbol_check : SymbolCoefficientCheck secondChart line secondSymbol
  accepted : firstSymbol.check secondSymbol = true

noncomputable section

/-- Build exactly the Stage-34 certificate, now from rational coefficient
facts rather than assuming Taylor-head equalities over `ℂ`. -/
def Proposal.certificate {ds : List FieldData} (q : Proposal ds) :
    Certificate (complexPoint q.point)
      (complexField (eval ds q.firstWord).value)
      (complexField (eval ds q.secondWord).value) where
  F := q.firstChart
  G := q.secondChart
  line := q.line
  leadingD := by
    rw [q.firstDegree_eq, q.firstChart_eq]
    exact q.firstRaw.toComplex
  leadingE := by
    rw [q.secondDegree_eq, q.secondChart_eq]
    exact q.secondRaw.toComplex
  arithF := q.firstSymbol
  arithG := q.secondSymbol
  symbolF := q.firstSymbol_check.symbol_eq
  symbolG := q.secondSymbol_check.symbol_eq
  accepted := q.accepted

/-- The decisive statement: exact rational fields + certified Taylor heads +
finite coefficient tests + accepted C1 arithmetic imply that the ORIGINAL
rational Lie algebra is infinite-dimensional. -/
theorem Proposal.infinite {ds : List FieldData} (q : Proposal ds) :
    ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) := by
  let A := PlanarPolynomialClosure.generated ds
  let AC := Generic.baseAlgebra (K := ℂ) A
  have hD : complexField (eval ds q.firstWord).value ∈ AC := by
    rw [complexField_eq_changeCoefficients]
    exact Generic.changeCoefficients_mem_baseAlgebra (K := ℂ) A
      (eval_mem_generated ds q.firstWord)
  have hE : complexField (eval ds q.secondWord).value ∈ AC := by
    rw [complexField_eq_changeCoefficients]
    exact Generic.changeCoefficients_mem_baseAlgebra (K := ℂ) A
      (eval_mem_generated ds q.secondWord)
  have hinf : ¬ FiniteDimensional ℂ AC := q.certificate.infinite AC hD hE
  intro hfinite
  letI : FiniteDimensional ℚ A := hfinite
  have hb : FiniteDimensional ℂ AC := by
    change FiniteDimensional ℂ (Generic.baseSubspace (K := ℂ) A.toSubmodule)
    exact Generic.baseSubspace_finiteDimensional (K := ℂ) A.toSubmodule
  exact hinf hb

end
end Closure.PlanarC1
