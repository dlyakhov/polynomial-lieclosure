module

public import Closure.PlanarUnifiedCertificate
public import Closure.GenericAlternative
public import Closure.PlanarRankOnePreparation
public import Closure.PlanarDirectionDiscoveryComplete

@[expose] public section

/-!
# C1 or a primitive normalized direction over the original rational field

Noncommuting generic jets are first specialized over the original infinite
coefficient field. Their nonzero bracket survives the injective change of
coefficients to the complex numbers. Thus the complex local-order theorem
provides C1 without assuming a rational descent theorem for an unknown direction.
The complementary branch retains the original rational primitive direction.
-/

namespace Closure.Generic

noncomputable section

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem changeCoefficients_pointTranslate (p : Fin 2 → k) (D : PolyDer k) :
    changeCoefficients (K := K) (pointTranslate p D) =
      pointTranslate (fun i => algebraMap k K (p i)) (changeCoefficients D) := by
  simpa only [coefficientTranslate_eq_pointTranslate, coefficientMap, changeCoefficients] using
    (coefficientMap_translate (algebraMap k K) p D)

/-- A genuine noncommuting pair of high jets remains such after scalar extension. -/
theorem NoncommutingHighJetsAt.baseChange
    {A : LieSubalgebra k (PolyDer k)} {p : Fin 2 → k}
    (h : NoncommutingHighJetsAt A p) :
    NoncommutingHighJetsAt (baseAlgebra (K := K) A)
      (fun i => algebraMap k K (p i)) := by
  obtain ⟨D, hD, E, hE, d, e, hd, he, hDl, hEl, hbr⟩ := h
  refine ⟨changeCoefficients D, changeCoefficients_mem_baseAlgebra A hD,
    changeCoefficients E, changeCoefficients_mem_baseAlgebra A hE,
    d, e, hd, he, ?_, ?_, ?_⟩
  · intro n hn
    rw [← changeCoefficients_pointTranslate, ← changeCoefficients_component,
      hDl n hn, changeCoefficients_zero]
  · intro n hn
    rw [← changeCoefficients_pointTranslate, ← changeCoefficients_component,
      hEl n hn, changeCoefficients_zero]
  · intro hz
    apply hbr
    apply changeCoefficients_injective (k := k) (K := K)
    simpa only [changeCoefficients_lie, changeCoefficients_component,
      changeCoefficients_pointTranslate, changeCoefficients_zero] using hz

end
end Closure.Generic

namespace Closure.PlanarCompleteness

noncomputable section

open Closure.Generic
open Closure.PlanarPolynomial (FieldData)
open Closure.PlanarUnifiedCertificate (Valid)

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option Elab.async false

/-- Nonabelian higher generic jets force an actual C1 certificate of the input. -/
theorem c1_of_nonabelian_generic (ds : List FieldData)
    (hinf : ¬ FiniteDimensional ℚ (Closure.PlanarPolynomialClosure.generated ds))
    (hna : ¬ HigherAbelian
      (genericAlgebra (Closure.PlanarPolynomialClosure.generated ds))) :
    Valid ds .c1 := by
  obtain ⟨f, hf, hs⟩ := nonabelian_generic_specializes
    (Closure.PlanarPolynomialClosure.generated ds) hna
  obtain ⟨p, hp⟩ := nonzero_polynomial_has_point hf
  have hcomplex := (hs p hp).baseChange (K := ℂ)
  obtain ⟨D, hD, E, hE, hw⟩ := local_witness_of_noncommuting_high_jets
    (baseAlgebra (K := ℂ) (Closure.PlanarPolynomialClosure.generated ds))
    (baseAlgebra_not_finiteDimensional _ hinf)
    (fun i => algebraMap ℚ ℂ (p i)) hcomplex
  exact .localWitness (fun i => algebraMap ℚ ℂ (p i)) D E hD hE hw

/-- Every infinite input has C1 or a primitive direction over its original field.
No pre-existing direction, rank assumption, or generic-abelian hypothesis is supplied. -/
theorem c1_or_normalized_direction (ds : List FieldData)
    (hinf : ¬ FiniteDimensional ℚ (Closure.PlanarPolynomialClosure.generated ds)) :
    Valid ds .c1 ∨ ∃ V : PolyDer ℚ,
      Closure.PlanarDirectionDiscovery.ValidDirection ds V := by
  classical
  by_cases hOne : Closure.PlanarRankOnePreparation.rankOneTest ds = true
  · obtain ⟨c, hc⟩ := (Closure.PlanarRankOnePreparation.prepare_exists_iff ds).mpr hOne
    exact Or.inr ⟨c.direction.value, Closure.PlanarRankOnePreparation.prepare_sound ds c hc⟩
  · have hpair : ¬ (∀ d ∈ ds, ∀ e ∈ ds,
        polynomialDeterminant d.value e.value = 0) := by
      intro h
      exact hOne ((Closure.PlanarRankOnePreparation.rankOneTest_eq_true_iff ds).mpr h)
    push Not at hpair
    obtain ⟨d, hd, e, he, hdet⟩ := hpair
    by_cases ha : HigherAbelian
        (genericAlgebra (Closure.PlanarPolynomialClosure.generated ds))
    · apply Or.inr
      exact Closure.Tangent.abelian_generic_normalizedBy
        (Closure.PlanarPolynomialClosure.generated ds) hinf
        (LieSubalgebra.subset_lieSpan (List.mem_map.mpr ⟨d, hd, rfl⟩))
        (LieSubalgebra.subset_lieSpan (List.mem_map.mpr ⟨e, he, rfl⟩)) hdet ha
    · exact Or.inl (c1_of_nonabelian_generic ds hinf ha)

/-- Without C1, an infinite input reaches the existing fair direction search.
This proves termination of that search on this branch, not of the whole solver. -/
theorem direction_search_complete_without_c1 (ds : List FieldData)
    (hinf : ¬ FiniteDimensional ℚ (Closure.PlanarPolynomialClosure.generated ds))
    (hno : ¬ Valid ds .c1) :
    ∃ limit c, Closure.PlanarDirectionDiscovery.search ds limit = some c := by
  obtain hc | hd := c1_or_normalized_direction ds hinf
  · exact (hno hc).elim
  · exact (Closure.PlanarDirectionDiscovery.exists_search_iff_exists_direction ds).mpr hd

end
end Closure.PlanarCompleteness
