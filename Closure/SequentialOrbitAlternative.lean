module

public import Closure.SequentialOrbitCertificates
public import Closure.CyclicOrbitRelations

@[expose] public section

/-!
# The first infinite step in a successive orbit closure

For a finite-dimensional initial space, an infinite final closure contains
a first infinite step. That step already has an infinite cyclic orbit
starting from a vector in its finite-dimensional input. Independence of
the infinite orbit is a mathematical condition, not a finite negative test.
-/

namespace Closure.SequentialOperators

noncomputable section

open Closure.SingleOperator Closure.CyclicOperators

variable {k M ι : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- Every infinite successive closure has a single independent orbit at
an intermediate step whose input space is still finite dimensional. -/
theorem exists_independent_intermediate_orbit_of_not_finiteDimensional
    (T : ι → Module.End k M) (W : Submodule k M) [FiniteDimensional k W]
    (is : List ι) (hinf : ¬ FiniteDimensional k (sequenceClosure T is W)) :
    ∃ (outer inner : List ι) (i : ι) (v : M),
      is = outer ++ (i :: inner) ∧
      FiniteDimensional k (sequenceClosure T inner W) ∧
      v ∈ sequenceClosure T inner W ∧
      LinearIndependent k (fun n : ℕ => (T i ^ n) v) := by
  classical
  induction is with
  | nil =>
      apply False.elim
      apply hinf
      change FiniteDimensional k W
      infer_instance
  | cons i is ih =>
      by_cases htail : FiniteDimensional k (sequenceClosure T is W)
      · have hfg : (sequenceClosure T is W).FG :=
          (Submodule.fg_iff_finiteDimensional _).mpr htail
        obtain ⟨R, hR, hspan⟩ := Submodule.fg_def.mp hfg
        have hclosure : ¬ FiniteDimensional k (orbitClosure (T i) (Submodule.span k R)) := by
          rw [hspan]
          exact hinf
        obtain ⟨v, hv, hvinf⟩ :=
          exists_infinite_cyclicSpan_of_not_finiteDimensional (T i) R hR hclosure
        refine ⟨[], is, i, v, rfl, htail, ?_, ?_⟩
        · rw [← hspan]
          exact Submodule.subset_span hv
        · exact (cyclicSpan_not_finiteDimensional_iff_linearIndependent (T i) v).mp hvinf
      · obtain ⟨outer, inner, j, v, his, hinner, hv, hli⟩ := ih htail
        refine ⟨i :: outer, inner, j, v, ?_, hinner, hv, hli⟩
        simpa only [List.cons_append] using congrArg (List.cons i) his

/-- Exact alternative: a finite positive certificate or a first infinite
cyclic orbit. The negative side still quantifies over all powers. -/
theorem sequenceClosure_not_finiteDimensional_iff_independent_intermediate_orbit
    (T : ι → Module.End k M) (W : Submodule k M) [FiniteDimensional k W]
    (is : List ι) :
    ¬ FiniteDimensional k (sequenceClosure T is W) ↔
      ∃ (outer inner : List ι) (i : ι) (v : M),
        is = outer ++ (i :: inner) ∧
        FiniteDimensional k (sequenceClosure T inner W) ∧
        v ∈ sequenceClosure T inner W ∧
        LinearIndependent k (fun n : ℕ => (T i ^ n) v) := by
  constructor
  · exact exists_independent_intermediate_orbit_of_not_finiteDimensional T W is
  · rintro ⟨outer, inner, i, v, his, hinner, hv, hli⟩
    rw [his]
    exact not_finiteDimensional_of_intermediate_independent_orbit T W outer inner i v hv hli

/-- Completeness of the two mathematical branches, without assuming a
solver for independence of the infinite cyclic sequence. -/
theorem sequenceClosure_certificate_or_independent_intermediate_orbit
    (T : ι → Module.End k M) (W : Submodule k M) [FiniteDimensional k W]
    (is : List ι) :
    (∃ U : Submodule k M, OrbitCertificate T W is U) ∨
      (∃ (outer inner : List ι) (i : ι) (v : M),
        is = outer ++ (i :: inner) ∧
        FiniteDimensional k (sequenceClosure T inner W) ∧
        v ∈ sequenceClosure T inner W ∧
        LinearIndependent k (fun n : ℕ => (T i ^ n) v)) := by
  classical
  by_cases hfin : FiniteDimensional k (sequenceClosure T is W)
  · exact Or.inl (exists_orbitCertificate_of_finiteDimensional T W is hfin)
  · exact Or.inr
      (exists_independent_intermediate_orbit_of_not_finiteDimensional T W is hfin)

end
end Closure.SequentialOperators
