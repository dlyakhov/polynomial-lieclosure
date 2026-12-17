module

public import Closure.CyclicOrbitRelations

@[expose] public section

/-!
# Transport of cyclic orbits through an injective linear map

This is used for the actual embedding of rational functions into Laurent
series. The intertwining identity is propagated to every iterate and to
the full cyclic span; injectivity then preserves finite-dimensionality.
-/

namespace Closure.CyclicTransport

noncomputable section

open Closure.CyclicOperators

variable {k M N : Type*} [Field k] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N]

theorem pow_intertwines (F : M →ₗ[k] N) (T : Module.End k M) (U : Module.End k N)
    (h : ∀ f, F (T f) = U (F f)) (n : ℕ) (f : M) :
    F ((T^n) f) = (U^n) (F f) := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [pow_succ', Module.End.mul_apply, h, ih]

theorem map_cyclicSpan (F : M →ₗ[k] N) (T : Module.End k M) (U : Module.End k N)
    (h : ∀ f, F (T f) = U (F f)) (f : M) :
    (cyclicSpan T f).map F = cyclicSpan U (F f) := by
  rw [cyclicSpan_eq_span_powers, cyclicSpan_eq_span_powers, Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨x,⟨n,rfl⟩,rfl⟩
    exact ⟨n,(pow_intertwines F T U h n f).symm⟩
  · rintro ⟨n,rfl⟩
    exact ⟨(T^n) f,⟨n,rfl⟩,pow_intertwines F T U h n f⟩

theorem cyclicSpan_finiteDimensional_image (F : M →ₗ[k] N)
    (T : Module.End k M) (U : Module.End k N)
    (h : ∀ f, F (T f) = U (F f)) (f : M)
    [FiniteDimensional k (cyclicSpan T f)] :
    FiniteDimensional k (cyclicSpan U (F f)) := by
  rw [← map_cyclicSpan F T U h f]
  exact Module.Finite.map _ _

/-- An injective intertwiner preserves both answers to the orbit problem. -/
theorem cyclicSpan_finiteDimensional_iff (F : M →ₗ[k] N)
    (hF : Function.Injective F) (T : Module.End k M) (U : Module.End k N)
    (h : ∀ f, F (T f) = U (F f)) (f : M) :
    FiniteDimensional k (cyclicSpan T f) ↔ FiniteDimensional k (cyclicSpan U (F f)) := by
  constructor
  · intro hfin
    let _ : FiniteDimensional k (cyclicSpan T f) := hfin
    exact cyclicSpan_finiteDimensional_image F T U h f
  · intro hfin
    have hm : FiniteDimensional k ((cyclicSpan T f).map F) := by
      rw [map_cyclicSpan F T U h f]
      exact hfin
    let _ := hm
    exact FiniteDimensional.of_injective
      (Submodule.equivMapOfInjective F hF (cyclicSpan T f)).toLinearMap
      (Submodule.equivMapOfInjective F hF (cyclicSpan T f)).injective

theorem cyclicSpan_finrank_eq (F : M →ₗ[k] N) (hF : Function.Injective F)
    (T : Module.End k M) (U : Module.End k N)
    (h : ∀ f, F (T f) = U (F f)) (f : M) :
    Module.finrank k (cyclicSpan T f) = Module.finrank k (cyclicSpan U (F f)) := by
  rw [← map_cyclicSpan F T U h f]
  exact (Submodule.equivMapOfInjective F hF (cyclicSpan T f)).finrank_eq

theorem powers_linearIndependent_iff (F : M →ₗ[k] N) (hF : Function.Injective F)
    (T : Module.End k M) (U : Module.End k N)
    (h : ∀ f, F (T f) = U (F f)) (f : M) :
    LinearIndependent k (fun n : ℕ => (T^n) f) ↔
      LinearIndependent k (fun n : ℕ => (U^n) (F f)) := by
  rw [← cyclicSpan_not_finiteDimensional_iff_linearIndependent,
    ← cyclicSpan_not_finiteDimensional_iff_linearIndependent]
  exact not_congr (cyclicSpan_finiteDimensional_iff F hF T U h f)

end
end Closure.CyclicTransport
