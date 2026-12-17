module

public import Closure.PlaneC1RationalCheck
public import Closure.PlaneLocalOrder

@[expose] public section

/-!
# Stage 34: proof-carrying local C1 certificates

This is the *soundness boundary* of a proposed concrete local witness.
A certificate contains: genuine elements of the ambient Lie algebra,
verified Taylor heads at the chosen point, exact symbols at the chosen line,
and the result of the total rational-arithmetic C1 test.  The conclusion
is non-finite-dimensionality of the original planar Lie algebra.

The proposal generator and the process of constructing the proofs of
`HasLeadingAt` and `symbolF` / `symbolG` from raw ℚ coefficient lists are
separate tasks; no JSON report is silently promoted to a Lean theorem.
-/

namespace Closure.Plane.C1

noncomputable section

/-- An exact local C1 witness tied to *actual* planar vector fields. -/
structure Certificate (p : Fin 2 → ℂ) (D E : PlaneDerivation) where
  F : Closure.Plane.HomogeneousField
  G : Closure.Plane.HomogeneousField
  line : Option ℂ
  leadingD : Closure.Plane.HasLeadingAt p D (F.val.mu + 1) F.val.toDerivation
  leadingE : Closure.Plane.HasLeadingAt p E (G.val.mu + 1) G.val.toDerivation
  arithF : RationalData
  arithG : RationalData
  symbolF : (Closure.Plane.HomogeneousField.chartAt F line).symbol = arithF.toSymbol
  symbolG : (Closure.Plane.HomogeneousField.chartAt G line).symbol = arithG.toSymbol
  accepted : arithF.check arithG = true

/-- Acceptance proves the exact local witness used in Stage 2/3/4. -/
theorem Certificate.toLocalWitness {p : Fin 2 → ℂ}
    {D E : PlaneDerivation} (c : Certificate p D E) :
    Closure.Plane.LocalWitness p D E := by
  refine ⟨c.F, c.G, c.line, c.leadingD, c.leadingE, ?_⟩
  change Closure.Plane.Symbol.Witness
    (Closure.Plane.HomogeneousField.chartAt c.F c.line).symbol
    (Closure.Plane.HomogeneousField.chartAt c.G c.line).symbol
  rw [c.symbolF, c.symbolG]
  exact RationalData.check_sound c.arithF c.arithG c.accepted

/-- Complete mathematical soundness theorem for any accepted C1 witness.
`D` and `E` need only be known members of `A` (e.g. Lie words). -/
theorem Certificate.infinite {p : Fin 2 → ℂ} {D E : PlaneDerivation}
    (c : Certificate p D E) (A : LieSubalgebra ℂ PlaneDerivation)
    (hD : D ∈ A) (hE : E ∈ A) :
    ¬ FiniteDimensional ℂ A :=
  Closure.Plane.localWitness_not_finiteDimensional p A hD hE c.toLocalWitness

/-- When a bounded pair was found, crossing its certified Taylor-order bound
produces a local C1 witness among the four orders of `(D,E,H)`. -/
theorem bounded_high_order_witness
    (p : Fin 2 → ℂ) (A : LieSubalgebra ℂ PlaneDerivation)
    (D E H : PlaneDerivation) (B : ℚ)
    (hc : Closure.Plane.LocalOrderCertificate p A D E B)
    (hH : H ≠ 0) (hhigh : B + 1 < (Closure.Plane.orderAt p H : ℚ)) :
    Closure.Plane.LocalWitness p D H ∨
    Closure.Plane.LocalWitness p H D ∨
    Closure.Plane.LocalWitness p E H ∨
    Closure.Plane.LocalWitness p H E :=
  hc.high_order_witness H hH hhigh

/-- A high-order member of the algebra makes the local bounded case
conclusively infinite-dimensional, even without extracting an explicit
ordered witness from the disjunction above. -/
theorem bounded_high_order_infinite
    (p : Fin 2 → ℂ) (A : LieSubalgebra ℂ PlaneDerivation)
    (D E H : PlaneDerivation) (B : ℚ)
    (hc : Closure.Plane.LocalOrderCertificate p A D E B)
    (hHA : H ∈ A) (hH : H ≠ 0)
    (hhigh : B + 1 < (Closure.Plane.orderAt p H : ℚ)) :
    ¬ FiniteDimensional ℂ A := by
  intro hfinite
  have hbound := hc.finite_iff.mp hfinite H hHA hH
  exact (not_lt_of_ge hbound) hhigh

/-- Existing theorem A/B is available as a one-call local alternative for
actual nonhomogeneous fields at any point.  This is the mathematical basis
for a future fully executable exhaustive point/line/jet search. -/
theorem local_alternative
    (p : Fin 2 → ℂ) (A : LieSubalgebra ℂ PlaneDerivation)
    (D E : PlaneDerivation) (hDA : D ∈ A) (hEA : E ∈ A)
    (hD : 2 ≤ Closure.Plane.orderAt p D)
    (hE : 2 ≤ Closure.Plane.orderAt p E)
    (hcomm : ⁅Closure.Plane.lowestPartAt p D,
                Closure.Plane.lowestPartAt p E⁆ ≠ 0) :
    Closure.Plane.TripleLocalWitness p D E ∨
       ∃ B : ℚ, Closure.Plane.LocalOrderCertificate p A D E B :=
  Closure.Plane.polynomialDerivation_local_order_test p A D E
    hDA hEA hD hE hcomm

end
end Closure.Plane.C1
