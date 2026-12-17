module

public import Closure.TangentIdeal
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Mathlib.LinearAlgebra.Dimension.RankNullity

@[expose] public section

/-!
# Reduction of finite-dimensionality to tangent scalar coefficients

The actual tangent ideal is linearly equivalent to its polynomial coefficient
space. The exact sequence of a submodule and its quotient therefore reduces
finite-dimensionality of the ambient normalized algebra to finite-dimensionality
of the coefficient space and the transverse quotient.
-/

namespace Closure.Tangent

noncomputable section

open Closure.Generic

variable {k : Type*} [Field k]

/-- Both pieces of the tangent exact sequence characterize finite-dimensionality. -/
theorem tangent_finiteDimensional_iff_coefficients_and_quotient
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V) :
    FiniteDimensional k A ↔
      FiniteDimensional k (tangentCoefficients A V) ∧
        FiniteDimensional k (A ⧸ tangentIdeal A V hnorm) := by
  constructor
  · intro hA
    let := hA
    refine ⟨(tangentCoefficients_finiteDimensional_iff A V hV hnorm).mpr ?_, ?_⟩
    · exact inferInstanceAs
        (FiniteDimensional k (tangentIdeal A V hnorm).toSubmodule)
    · exact inferInstanceAs
        (FiniteDimensional k (A ⧸ (tangentIdeal A V hnorm).toSubmodule))
  · rintro ⟨hC,hQ⟩
    have hI := (tangentCoefficients_finiteDimensional_iff A V hV hnorm).mp hC
    let : FiniteDimensional k (tangentIdeal A V hnorm).toSubmodule := hI
    let : FiniteDimensional k (A ⧸ (tangentIdeal A V hnorm).toSubmodule) := hQ
    exact Module.Finite.of_submodule_quotient (tangentIdeal A V hnorm).toSubmodule

/-- Once the transverse quotient is finite-dimensional, only the tangent
coefficient space remains to be tested for finite-dimensionality. -/
theorem tangent_finiteDimensional_iff_coefficients
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    (hQ : FiniteDimensional k (A ⧸ tangentIdeal A V hnorm)) :
    FiniteDimensional k A ↔ FiniteDimensional k (tangentCoefficients A V) := by
  rw [tangent_finiteDimensional_iff_coefficients_and_quotient A V hV hnorm]
  exact ⟨And.left, fun hC => ⟨hC,hQ⟩⟩

/-- Dimension splits into the tangent coefficient dimension and the transverse
quotient dimension whenever the original algebra is finite-dimensional. -/
theorem tangent_finrank_eq_coefficients_add_quotient
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hV : V ≠ 0) (hnorm : NormalizedBy A V)
    [FiniteDimensional k A] :
    Module.finrank k A = Module.finrank k (tangentCoefficients A V) +
      Module.finrank k (A ⧸ tangentIdeal A V hnorm) := by
  rw [tangentCoefficients_finrank A V hV hnorm]
  change Module.finrank k A = Module.finrank k (tangentIdeal A V hnorm).toSubmodule +
    Module.finrank k (A ⧸ (tangentIdeal A V hnorm).toSubmodule)
  exact (Submodule.finrank_quotient_add_finrank
    (tangentIdeal A V hnorm).toSubmodule).symm.trans (Nat.add_comm _ _)

end

end Closure.Tangent
