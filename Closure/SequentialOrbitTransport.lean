module

public import Closure.CyclicOrbitTransport
public import Closure.SequentialOperatorClosures

@[expose] public section

/-!
# Transport of successive orbit closures through a linear model

An intertwining linear map carries an entire orbit closure, and every
successive orbit closure, onto the corresponding closure of the image.
Injectivity is needed only to reflect dimension and independence. No
commutator relation, surjectivity, or finite-dimensional ambient space is
assumed. The membership equivalence also lifts an intermediate witness
back to the original model.
-/

namespace Closure.SequentialTransport

noncomputable section

open Closure.SingleOperator Closure.SequentialOperators

variable {k M N ι : Type*} [Field k] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N]

/-- Intertwining propagates to every nonnegative power. -/
theorem map_pow_apply (F : M →ₗ[k] N) (T : Module.End k M) (U : Module.End k N)
    (h : ∀ x, F (T x) = U (F x)) (n : ℕ) (x : M) :
    F ((T ^ n) x) = (U ^ n) (F x) :=
  CyclicTransport.pow_intertwines F T U h n x

/-- The image of a single orbit closure is the closure of the image. -/
theorem map_orbitClosure (F : M →ₗ[k] N) (T : Module.End k M) (U : Module.End k N)
    (h : ∀ x, F (T x) = U (F x)) (W : Submodule k M) :
    (orbitClosure T W).map F = orbitClosure U (W.map F) := by
  rw [orbitClosure, orbitClosure, Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨z, ⟨n, x, hx, rfl⟩, rfl⟩
    exact ⟨n, F x, Submodule.mem_map_of_mem hx, map_pow_apply F T U h n x⟩
  · rintro ⟨n, z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    exact ⟨(T ^ n) x, ⟨n, x, hx, rfl⟩, map_pow_apply F T U h n x⟩

/-- Arbitrary lists, including repeats, commute with taking the model image. -/
theorem map_sequenceClosure (F : M →ₗ[k] N)
    (T : ι → Module.End k M) (U : ι → Module.End k N)
    (h : ∀ i x, F (T i x) = U i (F x)) (is : List ι) (W : Submodule k M) :
    (sequenceClosure T is W).map F = sequenceClosure U is (W.map F) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
      rw [sequenceClosure_cons, sequenceClosure_cons, map_orbitClosure F (T i) (U i) (h i), ih]

/-- Every vector of the image closure comes from the original closure. -/
theorem mem_sequenceClosure_image_iff (F : M →ₗ[k] N)
    (T : ι → Module.End k M) (U : ι → Module.End k N)
    (h : ∀ i x, F (T i x) = U i (F x)) (is : List ι) (W : Submodule k M) (y : N) :
    y ∈ sequenceClosure U is (W.map F) ↔
      ∃ x ∈ sequenceClosure T is W, F x = y := by
  rw [← map_sequenceClosure F T U h is W]
  exact Submodule.mem_map

/-- Injectivity also reflects membership for a specified original vector. -/
theorem image_mem_sequenceClosure_iff (F : M →ₗ[k] N) (hF : Function.Injective F)
    (T : ι → Module.End k M) (U : ι → Module.End k N)
    (h : ∀ i x, F (T i x) = U i (F x)) (is : List ι) (W : Submodule k M) (x : M) :
    F x ∈ sequenceClosure U is (W.map F) ↔ x ∈ sequenceClosure T is W := by
  rw [mem_sequenceClosure_image_iff F T U h is W]
  constructor
  · rintro ⟨z, hz, heq⟩
    exact hF heq ▸ hz
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- A linear embedding preserves finite-dimensionality of any subspace. -/
theorem map_finiteDimensional_iff (F : M →ₗ[k] N) (hF : Function.Injective F)
    (W : Submodule k M) : FiniteDimensional k W ↔ FiniteDimensional k (W.map F) := by
  constructor
  · intro hfin
    let _ := hfin
    exact Module.Finite.map _ _
  · intro hfin
    let _ := hfin
    exact FiniteDimensional.of_injective
      (Submodule.equivMapOfInjective F hF W).toLinearMap
      (Submodule.equivMapOfInjective F hF W).injective

theorem orbitClosure_finiteDimensional_iff (F : M →ₗ[k] N) (hF : Function.Injective F)
    (T : Module.End k M) (U : Module.End k N)
    (h : ∀ x, F (T x) = U (F x)) (W : Submodule k M) :
    FiniteDimensional k (orbitClosure T W) ↔
      FiniteDimensional k (orbitClosure U (W.map F)) := by
  rw [← map_orbitClosure F T U h W]
  exact map_finiteDimensional_iff F hF _

/-- Both dimension branches transfer through an injective coordinate model. -/
theorem sequenceClosure_finiteDimensional_iff (F : M →ₗ[k] N)
    (hF : Function.Injective F) (T : ι → Module.End k M) (U : ι → Module.End k N)
    (h : ∀ i x, F (T i x) = U i (F x)) (is : List ι) (W : Submodule k M) :
    FiniteDimensional k (sequenceClosure T is W) ↔
      FiniteDimensional k (sequenceClosure U is (W.map F)) := by
  rw [← map_sequenceClosure F T U h is W]
  exact map_finiteDimensional_iff F hF _

theorem orbitClosure_finrank_eq (F : M →ₗ[k] N) (hF : Function.Injective F)
    (T : Module.End k M) (U : Module.End k N)
    (h : ∀ x, F (T x) = U (F x)) (W : Submodule k M) :
    Module.finrank k (orbitClosure T W) = Module.finrank k (orbitClosure U (W.map F)) := by
  rw [← map_orbitClosure F T U h W]
  exact (Submodule.equivMapOfInjective F hF (orbitClosure T W)).finrank_eq

/-- Equality of dimensions is unconditional, with `finrank` interpreted as usual. -/
theorem sequenceClosure_finrank_eq (F : M →ₗ[k] N) (hF : Function.Injective F)
    (T : ι → Module.End k M) (U : ι → Module.End k N)
    (h : ∀ i x, F (T i x) = U i (F x)) (is : List ι) (W : Submodule k M) :
    Module.finrank k (sequenceClosure T is W) =
      Module.finrank k (sequenceClosure U is (W.map F)) := by
  rw [← map_sequenceClosure F T U h is W]
  exact (Submodule.equivMapOfInjective F hF (sequenceClosure T is W)).finrank_eq

/-- An infinite independent orbit is preserved and reflected by the model. -/
theorem powers_linearIndependent_iff (F : M →ₗ[k] N) (hF : Function.Injective F)
    (T : Module.End k M) (U : Module.End k N)
    (h : ∀ x, F (T x) = U (F x)) (x : M) :
    LinearIndependent k (fun n : ℕ => (T ^ n) x) ↔
      LinearIndependent k (fun n : ℕ => (U ^ n) (F x)) :=
  CyclicTransport.powers_linearIndependent_iff F hF T U h x

/-- Lift a returned intermediate vector together with its independent orbit. -/
theorem exists_preimage_independent_orbit (F : M →ₗ[k] N) (hF : Function.Injective F)
    (T : ι → Module.End k M) (U : ι → Module.End k N)
    (h : ∀ i x, F (T i x) = U i (F x)) (is : List ι) (W : Submodule k M)
    (i : ι) (y : N) (hy : y ∈ sequenceClosure U is (W.map F))
    (hli : LinearIndependent k (fun n : ℕ => (U i ^ n) y)) :
    ∃ x ∈ sequenceClosure T is W, F x = y ∧
      LinearIndependent k (fun n : ℕ => (T i ^ n) x) := by
  obtain ⟨x, hx, rfl⟩ := (mem_sequenceClosure_image_iff F T U h is W y).mp hy
  exact ⟨x, hx, rfl, (powers_linearIndependent_iff F hF (T i) (U i) (h i) x).mpr hli⟩

end
end Closure.SequentialTransport
