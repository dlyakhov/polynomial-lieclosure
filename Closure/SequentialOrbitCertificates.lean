module

public import Closure.SequentialOperatorClosures
public import Closure.SingleOperatorStages
public import Closure.CyclicOperatorClosures

@[expose] public section

/-!
# Finite certificates for successive orbit closures

A certificate records one stationary finite stage for each operator,
starting with the innermost operator. Its result is exactly the nested
orbit closure. Existence of such a certificate is equivalent to finite
dimensionality when the initial seed space is finite dimensional.

This is a positive mathematical witness. No terminating procedure for
rejecting every infinite cyclic orbit is asserted.
-/

namespace Closure.SequentialOperators

noncomputable section

open Closure.SingleOperator Closure.CyclicOperators Closure.OrderedPowers

variable {k M ι : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- One finite stabilization witness per operator, from the tail inward
to the head outward. Every intermediate subspace is determined by the
previous result and a finite natural-number stage. -/
inductive OrbitCertificate (T : ι → Module.End k M) (W : Submodule k M) :
    List ι → Submodule k M → Prop
  | nil : OrbitCertificate T W [] W
  | cons {i : ι} {is : List ι} {U : Submodule k M}
      (inner : OrbitCertificate T W is U) (n : ℕ)
      (stop : orbitStage (T i) U n = orbitStage (T i) U (n+1)) :
      OrbitCertificate T W (i :: is) (orbitStage (T i) U n)

/-- The certified result is the exact successive orbit closure. -/
theorem orbitCertificate_result_eq (T : ι → Module.End k M) (W : Submodule k M)
    {is : List ι} {U : Submodule k M} (h : OrbitCertificate T W is U) :
    U = sequenceClosure T is W := by
  induction h with
  | nil => rfl
  | @cons i is U inner n stop ih =>
      rw [sequenceClosure_cons, ← ih]
      exact (orbitClosure_eq_orbitStage_of_eq_succ (T i) U n stop).symm

/-- A certificate has a finite-dimensional result when its seeds do. -/
theorem orbitCertificate_finiteDimensional (T : ι → Module.End k M)
    (W : Submodule k M) [FiniteDimensional k W]
    {is : List ι} {U : Submodule k M} (h : OrbitCertificate T W is U) :
    FiniteDimensional k U := by
  induction h with
  | nil => infer_instance
  | @cons i is U inner n stop ih =>
      let := ih
      exact orbitStage_finiteDimensional (T i) U n

/-- A finite-dimensional final closure supplies a finite stabilization
witness at every intermediate closure. -/
theorem exists_orbitCertificate_of_finiteDimensional (T : ι → Module.End k M)
    (W : Submodule k M) (is : List ι)
    (hfin : FiniteDimensional k (sequenceClosure T is W)) :
    ∃ U : Submodule k M, OrbitCertificate T W is U := by
  induction is with
  | nil => exact ⟨W, OrbitCertificate.nil⟩
  | cons i is ih =>
      have houter : FiniteDimensional k (orbitClosure (T i) (sequenceClosure T is W)) := hfin
      let := houter
      have hinner : FiniteDimensional k (sequenceClosure T is W) :=
        Submodule.finiteDimensional_of_le (le_orbitClosure (T i) _)
      obtain ⟨U, hU⟩ := ih hinner
      have hUeq : U = sequenceClosure T is W := orbitCertificate_result_eq T W hU
      have hUfin : FiniteDimensional k (orbitClosure (T i) U) := by
        rw [hUeq]
        exact houter
      let := hUfin
      obtain ⟨n, hn⟩ := exists_orbitStage_eq_succ_of_finiteDimensional (T i) U
      exact ⟨orbitStage (T i) U n, OrbitCertificate.cons hU n hn⟩

/-- Exact finite positive certificates characterize finite dimensionality.
This equivalence does not assert an effective negative test. -/
theorem sequenceClosure_finiteDimensional_iff_certificate
    (T : ι → Module.End k M) (W : Submodule k M) [FiniteDimensional k W]
    (is : List ι) :
    FiniteDimensional k (sequenceClosure T is W) ↔
      ∃ U : Submodule k M, OrbitCertificate T W is U := by
  constructor
  · exact exists_orbitCertificate_of_finiteDimensional T W is
  · rintro ⟨U, hU⟩
    rw [← orbitCertificate_result_eq T W hU]
    exact orbitCertificate_finiteDimensional T W hU

theorem nestedClosure_finiteDimensional_iff_certificate {m : ℕ}
    (T : Fin m → Module.End k M) (W : Submodule k M) [FiniteDimensional k W] :
    FiniteDimensional k (nestedClosure T W) ↔
      ∃ U : Submodule k M, OrbitCertificate T W (List.finRange m) U :=
  sequenceClosure_finiteDimensional_iff_certificate T W (List.finRange m)

/-- The ordered-word output of Stage 12 admits precisely these certificates. -/
theorem orderedPowerSpan_finiteDimensional_iff_certificate {m : ℕ}
    (T : Fin m → Module.End k M) (R : Set M) (hR : R.Finite) :
    FiniteDimensional k (orderedPowerSpan T R) ↔
      ∃ U : Submodule k M,
        OrbitCertificate T (Submodule.span k R) (List.finRange m) U := by
  let : FiniteDimensional k (Submodule.span k R) := Module.Finite.span_of_finite k hR
  rw [orderedPowerSpan_eq_nestedClosure]
  exact nestedClosure_finiteDimensional_iff_certificate T (Submodule.span k R)

/-- Under the commutator hypothesis, the same finite certificate describes
the full mixed-word space. -/
theorem operatorSpan_finiteDimensional_iff_certificate {m : ℕ}
    (T : Fin m → Module.End k M)
    (hcomm : Closure.OrderedOperators.LinearCommutators T)
    (R : Set M) (hR : R.Finite) :
    FiniteDimensional k (Closure.CharacterGeneration.operatorSpan T R) ↔
      ∃ U : Submodule k M,
        OrbitCertificate T (Submodule.span k R) (List.finRange m) U := by
  rw [operatorSpan_eq_orderedPowerSpan T hcomm R]
  exact orderedPowerSpan_finiteDimensional_iff_certificate T R hR

/-- An infinite cyclic orbit encountered at one intermediate step certifies
infinitude of the final nested closure. -/
theorem not_finiteDimensional_of_intermediate_cyclicSpan
    (T : ι → Module.End k M) (W : Submodule k M)
    (outer inner : List ι) (i : ι) (v : M)
    (hv : v ∈ sequenceClosure T inner W)
    (hinf : ¬ FiniteDimensional k (cyclicSpan (T i) v)) :
    ¬ FiniteDimensional k (sequenceClosure T (outer ++ (i :: inner)) W) := by
  intro hfin
  let := hfin
  have hstep : FiniteDimensional k (sequenceClosure T (i :: inner) W) :=
    suffixClosure_finiteDimensional T outer (i :: inner) W
  let : FiniteDimensional k (orbitClosure (T i) (sequenceClosure T inner W)) := hstep
  exact hinf (Submodule.finiteDimensional_of_le
    (cyclicSpan_le_orbitClosure (T i) (sequenceClosure T inner W) hv))

theorem not_finiteDimensional_of_intermediate_independent_orbit
    (T : ι → Module.End k M) (W : Submodule k M)
    (outer inner : List ι) (i : ι) (v : M)
    (hv : v ∈ sequenceClosure T inner W)
    (hli : LinearIndependent k (fun n : ℕ => (T i ^ n) v)) :
    ¬ FiniteDimensional k (sequenceClosure T (outer ++ (i :: inner)) W) :=
  not_finiteDimensional_of_intermediate_cyclicSpan T W outer inner i v hv
    (cyclicSpan_not_finiteDimensional_of_linearIndependent (T i) v hli)

end
end Closure.SequentialOperators
