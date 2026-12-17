module

public import Closure.ScalarQuotientOperators
public import Closure.OrderedOperatorPowers

@[expose] public section

/-!
# Ordered generation from quotient representatives

For a representation in which an ideal acts by scalars, representatives
of the quotient replace any original Lie-generating family. The linear
commutator condition is proved from this representation and the quotient
span, so the ordered-word theorem applies to the actual module.
-/

namespace Closure.QuotientOrdered

noncomputable section

open Closure.CharacterGeneration Closure.ScalarQuotientOperators
open Closure.OrderedOperators Closure.OrderedPowers

variable {k A M ι : Type*} [Field k]
  [LieRing A] [LieAlgebra k A] [AddCommGroup M] [Module k M]

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

/-- The required commutator hypothesis is a consequence of scalar ideal
action and quotient spanning, rather than an extra assumption. -/
theorem quotientOperators_linearCommutators {κ : Type*}
    (ρ : A →ₗ⁅k⁆ Module.End k M) (I : LieIdeal k A) (Q : κ → A)
    (hspan : Submodule.span k (Set.range Q) ⊔ I.toSubmodule = ⊤)
    (hscalar : ∀ Z : I, ∃ c : k, ρ (Z : A) = c • (LinearMap.id : Module.End k M)) :
    LinearCommutators (fun j => ρ (Q j)) :=
  commutator_mem_span_one_operators ρ I Q hspan hscalar

/-- An ordered list of quotient representatives spans all original
operator words on every set of seed vectors. -/
theorem operatorSpan_eq_orderedQuotientSpan {κ : Type*} [LinearOrder κ]
    (ρ : A →ₗ⁅k⁆ Module.End k M) (I : LieIdeal k A) (Q : κ → A)
    (hspan : Submodule.span k (Set.range Q) ⊔ I.toSubmodule = ⊤)
    (hscalar : ∀ Z : I, ∃ c : k, ρ (Z : A) = c • (LinearMap.id : Module.End k M))
    (X : ι → A) (hgen : LieSubalgebra.lieSpan k A (Set.range X) = ⊤)
    (R : Set M) :
    operatorSpan (fun i => ρ (X i)) R =
      orderedOperatorSpan (fun j => ρ (Q j)) R := by
  rw [operatorSpan_eq_quotient_representatives ρ I Q hspan hscalar X hgen R]
  exact operatorSpan_eq_orderedOperatorSpan _
    (quotientOperators_linearCommutators ρ I Q hspan hscalar) R

/-- With finitely many quotient representatives the ordered words are
exactly consecutive powers in one fixed order. -/
theorem operatorSpan_eq_orderedQuotientPowers {m : ℕ}
    (ρ : A →ₗ⁅k⁆ Module.End k M) (I : LieIdeal k A) (Q : Fin m → A)
    (hspan : Submodule.span k (Set.range Q) ⊔ I.toSubmodule = ⊤)
    (hscalar : ∀ Z : I, ∃ c : k, ρ (Z : A) = c • (LinearMap.id : Module.End k M))
    (X : ι → A) (hgen : LieSubalgebra.lieSpan k A (Set.range X) = ⊤)
    (R : Set M) :
    operatorSpan (fun i => ρ (X i)) R =
      orderedPowerSpan (fun j => ρ (Q j)) R := by
  rw [operatorSpan_eq_orderedQuotientSpan ρ I Q hspan hscalar X hgen R]
  exact orderedOperatorSpan_eq_orderedPowerSpan _ R

theorem orderedQuotientPowers_eq_top {m : ℕ}
    (ρ : A →ₗ⁅k⁆ Module.End k M) (I : LieIdeal k A) (Q : Fin m → A)
    (hspan : Submodule.span k (Set.range Q) ⊔ I.toSubmodule = ⊤)
    (hscalar : ∀ Z : I, ∃ c : k, ρ (Z : A) = c • (LinearMap.id : Module.End k M))
    (X : ι → A) (hgen : LieSubalgebra.lieSpan k A (Set.range X) = ⊤)
    (R : Set M) (hR : operatorSpan (fun i => ρ (X i)) R = ⊤) :
    orderedPowerSpan (fun j => ρ (Q j)) R = ⊤ := by
  rw [← operatorSpan_eq_orderedQuotientPowers ρ I Q hspan hscalar X hgen R]
  exact hR

end
end Closure.QuotientOrdered
