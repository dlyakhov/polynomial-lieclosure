module

public import Closure.RationalSequentialClosure

@[expose] public section

/-!
# From successive rational closures to arbitrary mixed operator words

Any successive closure is contained in the mixed-word span, without a
commutator assumption. Consequently every negative executable answer is
also a negative mixed-word certificate. For a full finite family whose
commutators are scalar-and-linear combinations of the generators, the
ordered-power theorem identifies the two spaces and gives both directions
of the executable decision.
-/

namespace Closure.SequentialOperators

noncomputable section

open Closure.SingleOperator Closure.CharacterGeneration

variable {k M ι : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- Every prescribed sequence of closures is contained in the full mixed-word span. -/
theorem sequenceClosure_le_operatorSpan (T : ι → Module.End k M)
    (is : List ι) (R : Set M) :
    sequenceClosure T is (Submodule.span k R) ≤ operatorSpan T R := by
  induction is with
  | nil =>
      exact Submodule.span_le.mpr (fun _ hr => residual_mem_operatorSpan T R hr)
  | cons i is ih =>
      exact orbitClosure_le_of_stable (T i) _ _ ih (operatorSpan_stable T R i)

end
end Closure.SequentialOperators

namespace Closure.RationalMixedClosure

open Closure.RationalInfinityInput (FractionData)
open Closure.RationalFiniteInput (Place)
open Closure.RationalOrbitCover (Ready ReadyList)
open Closure.RationalListClosure (spanValues)
open Closure.RationalSequentialClosure (OperatorData)
open Closure.CharacterGeneration Closure.SequentialOperators

noncomputable section

local instance mixedRatFuncAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

/-- The represented seed set; duplicates in the data list do not change it. -/
def seedValues (fs : List FractionData) : Set (RatFunc ℚ) :=
  {z | ∃ f ∈ fs, z = f.value}

/-- The full span of arbitrary words in the supplied operator family. -/
def mixedSpan {ι : Type*} (O : ι → OperatorData) (fs : List FractionData) :
    Submodule ℚ (RatFunc ℚ) :=
  operatorSpan (fun i => (O i).value) (seedValues fs)

theorem spanValues_eq_seed_span (fs : List FractionData) :
    spanValues fs = Submodule.span ℚ (seedValues fs) :=
  RationalListClosure.spanValues_eq_span fs

theorem sequenceClosure_le_mixedSpan {ι : Type*} (O : ι → OperatorData)
    (is : List ι) (fs : List FractionData) :
    sequenceClosure (fun i => (O i).value) is (spanValues fs) ≤ mixedSpan O fs := by
  rw [spanValues_eq_seed_span]
  exact sequenceClosure_le_operatorSpan _ is (seedValues fs)

/-- A negative successive-closure answer proves mixed-word infinitude for
arbitrary operators, with the same concrete reported witness. -/
theorem check_infinite_sound {ι : Type*}
    (qs : List Place) (O : ι → OperatorData) (is : List ι)
    (fs : List FractionData) (i : ι) (f : FractionData)
    (h : RationalSequentialClosure.check qs O is fs = .infiniteOrbit i f) :
    ¬ FiniteDimensional ℚ (mixedSpan O fs) := by
  intro hfin
  let := hfin
  exact RationalSequentialClosure.check_infinite_sound qs O is fs i f h
    (Submodule.finiteDimensional_of_le (sequenceClosure_le_mixedSpan O is fs))

/-- The full indexed family has the same mixed and successive spans when
the scalar-and-linear commutator hypothesis holds. -/
theorem mixedSpan_eq_sequenceClosure {m : ℕ} (O : Fin m → OperatorData)
    (hcomm : Closure.OrderedOperators.LinearCommutators (fun i => (O i).value))
    (fs : List FractionData) :
    mixedSpan O fs =
      sequenceClosure (fun i => (O i).value) (List.finRange m) (spanValues fs) := by
  rw [mixedSpan, operatorSpan_eq_nestedClosure _ hcomm, ← spanValues_eq_seed_span]
  rfl

/-- A finite executable result spans every mixed operator word under the
explicit commutator condition. Its list need not be linearly independent. -/
theorem check_finite_sound {m : ℕ} (qs : List Place) (O : Fin m → OperatorData)
    (fs gs : List FractionData)
    (hcomm : Closure.OrderedOperators.LinearCommutators (fun i => (O i).value))
    (h : RationalSequentialClosure.check qs O (List.finRange m) fs = .finiteSpan gs) :
    (∀ g ∈ gs, g.Valid) ∧ spanValues gs = mixedSpan O fs := by
  obtain ⟨hvalid, hspan⟩ :=
    RationalSequentialClosure.check_finite_sound qs O (List.finRange m) fs gs h
  exact ⟨hvalid, hspan.trans (mixedSpan_eq_sequenceClosure O hcomm fs).symm⟩

/-- With the commutator hypothesis and a shared ready cover, the existing
successive solver exactly decides finite-dimensionality of the mixed-word span. -/
theorem exists_finiteSpan_iff_finiteDimensional {m : ℕ}
    (qs : List Place) (O : Fin m → OperatorData) (fs : List FractionData)
    (hcomm : Closure.OrderedOperators.LinearCommutators (fun i => (O i).value))
    (hO : ∀ i, Ready qs (O i).lam ∧ Ready qs (O i).a)
    (hfs : ReadyList qs fs) :
    (∃ gs, RationalSequentialClosure.check qs O (List.finRange m) fs = .finiteSpan gs) ↔
      FiniteDimensional ℚ (mixedSpan O fs) := by
  rw [mixedSpan_eq_sequenceClosure O hcomm fs]
  exact RationalSequentialClosure.exists_finiteSpan_iff_finiteDimensional
    qs O (List.finRange m) fs (fun i _ => hO i) hfs

theorem exists_infiniteOrbit_iff_not_finiteDimensional {m : ℕ}
    (qs : List Place) (O : Fin m → OperatorData) (fs : List FractionData)
    (hcomm : Closure.OrderedOperators.LinearCommutators (fun i => (O i).value))
    (hO : ∀ i, Ready qs (O i).lam ∧ Ready qs (O i).a)
    (hfs : ReadyList qs fs) :
    (∃ i f, RationalSequentialClosure.check qs O (List.finRange m) fs = .infiniteOrbit i f) ↔
      ¬ FiniteDimensional ℚ (mixedSpan O fs) := by
  rw [mixedSpan_eq_sequenceClosure O hcomm fs]
  exact RationalSequentialClosure.exists_infiniteOrbit_iff_not_finiteDimensional
    qs O (List.finRange m) fs (fun i _ => hO i) hfs

end
end Closure.RationalMixedClosure
