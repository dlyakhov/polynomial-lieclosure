module

public import Closure.PolynomialSequentialReduction
public import Closure.PolynomialScalarOrbitWitness
public import Closure.SequentialOrbitAlternative

@[expose] public section

/-!
# Single polynomial adjoint witnesses in the sequential scalar reduction

If a finitely generated actual scalar model is infinite dimensional, one
of the chosen quotient operators already has an independent cyclic orbit
on a vector in that same model. Its inverse coordinate is an actual
polynomial element of the original ideal.
-/

namespace Closure.PolynomialSequential

noncomputable section

open Closure.Generic Closure.Tangent Closure.AbelianScalar Closure.PolynomialScalar
open Closure.OrderedPowers Closure.SequentialOperators

variable {k : Type*} [Field k]

/-- Infinitude is witnessed by a single chosen quotient operator on the
same scalar space. The finite seed hypothesis is essential. -/
theorem scalar_model_infinite_iff_independent_quotient_orbit
    {A : LieSubalgebra k (PolyDer k)} {J : LieIdeal k A}
    (C : Coordinates (ambientHom A) J) {m : ℕ} (Q : Fin m → A)
    (S : Set C.space) (hS : S.Finite)
    (hgen : orderedPowerSpan (fun j => C.spaceAction (Q j)) S = ⊤)
    (hfd : FiniteDimensional k A ↔ FiniteDimensional k C.space) :
    ¬ FiniteDimensional k A ↔
      ∃ (j : Fin m) (g : C.space),
        LinearIndependent k (fun n : ℕ => (C.spaceAction (Q j) ^ n) g) := by
  constructor
  · intro hinf
    let T : Fin m → Module.End k C.space := fun j => C.spaceAction (Q j)
    let W : Submodule k C.space := Submodule.span k S
    let : FiniteDimensional k W := Module.Finite.span_of_finite k hS
    have htop : sequenceClosure T (List.finRange m) W = ⊤ :=
      (orderedPowerSpan_eq_nestedClosure T S).symm.trans hgen
    have hseq : ¬ FiniteDimensional k (sequenceClosure T (List.finRange m) W) := by
      intro h
      apply hinf
      apply hfd.mpr
      have ht : FiniteDimensional k (⊤ : Submodule k C.space) := by
        rw [← htop]
        exact h
      let := ht
      exact Module.Finite.of_surjective (⊤ : Submodule k C.space).subtype
        (fun x => ⟨⟨x,by trivial⟩,rfl⟩)
    obtain ⟨outer,inner,j,g,_,_,_,hli⟩ :=
      exists_independent_intermediate_orbit_of_not_finiteDimensional T W
        (List.finRange m) hseq
    exact ⟨j,g,hli⟩
  · rintro ⟨j,g,hli⟩
    exact polynomial_algebra_not_finiteDimensional_of_scalar_linearIndependent C (Q j) g hli

/-- The seed belongs to the original polynomial ideal, and the operator is
one of the quotient representatives already chosen in Stage 12. -/
theorem scalar_model_infinite_polynomial_ideal_witness
    {A : LieSubalgebra k (PolyDer k)} {J : LieIdeal k A}
    (C : Coordinates (ambientHom A) J) {m : ℕ} (Q : Fin m → A)
    (S : Set C.space) (hS : S.Finite)
    (hgen : orderedPowerSpan (fun j => C.spaceAction (Q j)) S = ⊤)
    (hfd : FiniteDimensional k A ↔ FiniteDimensional k C.space)
    (hinf : ¬ FiniteDimensional k A) :
    ∃ (j : Fin m) (E : J), ((E : A) : PolyDer k) ≠ 0 ∧
      LinearIndependent k
        (fun n : ℕ => (fun D : PolyDer k => ⁅(Q j : PolyDer k),D⁆)^[n]
          ((E : A) : PolyDer k)) := by
  obtain ⟨j,g,hli⟩ :=
    (scalar_model_infinite_iff_independent_quotient_orbit C Q S hS hgen hfd).mp hinf
  obtain ⟨E,_,hE,hliE⟩ := polynomial_ideal_witness_of_scalar_linearIndependent C (Q j) g hli
  exact ⟨j,E,hE,hliE⟩

/-- Ambient polynomial version of the same witness. -/
theorem scalar_model_infinite_polynomial_witness
    {A : LieSubalgebra k (PolyDer k)} {J : LieIdeal k A}
    (C : Coordinates (ambientHom A) J) {m : ℕ} (Q : Fin m → A)
    (S : Set C.space) (hS : S.Finite)
    (hgen : orderedPowerSpan (fun j => C.spaceAction (Q j)) S = ⊤)
    (hfd : FiniteDimensional k A ↔ FiniteDimensional k C.space)
    (hinf : ¬ FiniteDimensional k A) :
    ∃ (j : Fin m) (E : PolyDer k), E ∈ A ∧ E ≠ 0 ∧
      LinearIndependent k
        (fun n : ℕ => (fun D : PolyDer k => ⁅(Q j : PolyDer k),D⁆)^[n] E) := by
  obtain ⟨j,E,hE,hli⟩ := scalar_model_infinite_polynomial_ideal_witness C Q S hS hgen hfd hinf
  exact ⟨j,((E : A) : PolyDer k),E.val.property,hE,hli⟩

end
end Closure.PolynomialSequential
