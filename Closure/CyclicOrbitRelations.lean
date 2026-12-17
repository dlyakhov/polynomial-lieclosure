module

public import Closure.CyclicOperatorClosures
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

/-!
# Polynomial relations for one cyclic operator orbit

A nonzero annihilating polynomial reduces every power to a remainder of
strictly smaller degree. This proves finite-dimensionality of the cyclic
space, without assuming an algorithm that can decide whether such a
polynomial exists.
-/

namespace Closure.CyclicOperators

noncomputable section

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- Evaluate a polynomial in `T` and apply the resulting operator to `v`. -/
def polynomialOrbitMap (T : Module.End k M) (v : M) : Polynomial k →ₗ[k] M :=
  (LinearMap.applyₗ v).comp (Polynomial.aeval T).toLinearMap

@[simp] theorem polynomialOrbitMap_apply (T : Module.End k M) (v : M)
    (p : Polynomial k) : polynomialOrbitMap T v p = Polynomial.aeval T p v := rfl

/-- Polynomial division preserves the value on a vector annihilated by the
    divisor. The multiplication order puts the annihilator next to `v`. -/
theorem aeval_mod_apply_eq (T : Module.End k M) (v : M)
    (p q : Polynomial k) (hpv : Polynomial.aeval T p v = 0) :
    Polynomial.aeval T (q % p) v = Polynomial.aeval T q v := by
  have hdecomp : q % p + (q / p) * p = q := by
    rw [mul_comm, EuclideanDomain.mod_add_div]
  have h := congrArg (fun r : Polynomial k => Polynomial.aeval T r v) hdecomp
  simpa only [Polynomial.aeval_add, Polynomial.aeval_mul, LinearMap.add_apply,
    Module.End.mul_apply, hpv, map_zero, add_zero] using h

/-- A polynomial relation confines the entire orbit to the image of the
    finite-dimensional space of remainders. This includes degree zero. -/
theorem cyclicSpan_le_remainder_image (T : Module.End k M) (v : M)
    (p : Polynomial k) (hp : p ≠ 0) (hpv : Polynomial.aeval T p v = 0) :
    cyclicSpan T v ≤ (Polynomial.degreeLT k p.natDegree).map (polynomialOrbitMap T v) := by
  rw [cyclicSpan_eq_span_powers]
  apply Submodule.span_le.mpr
  rintro z ⟨n,rfl⟩
  refine Submodule.mem_map.mpr ⟨Polynomial.X ^ n % p, ?_, ?_⟩
  · rw [Polynomial.mem_degreeLT]
    exact lt_of_lt_of_le (Polynomial.degree_mod_lt _ hp) Polynomial.degree_le_natDegree
  · change Polynomial.aeval T (Polynomial.X ^ n % p) v = (T ^ n) v
    rw [aeval_mod_apply_eq T v p (Polynomial.X ^ n) hpv, Polynomial.aeval_X_pow]

/-- Any nonzero annihilating polynomial is a finite-dimensionality certificate. -/
theorem cyclicSpan_finiteDimensional_of_aeval_eq_zero
    (T : Module.End k M) (v : M) (p : Polynomial k)
    (hp : p ≠ 0) (hpv : Polynomial.aeval T p v = 0) :
    FiniteDimensional k (cyclicSpan T v) := by
  let : FiniteDimensional k (Polynomial.degreeLT k p.natDegree) :=
    FiniteDimensional.of_injective
      (Polynomial.degreeLTEquiv k p.natDegree).toLinearMap
      (Polynomial.degreeLTEquiv k p.natDegree).injective
  let : FiniteDimensional k
      ((Polynomial.degreeLT k p.natDegree).map (polynomialOrbitMap T v)) :=
    Module.Finite.map _ _
  exact Submodule.finiteDimensional_of_le (cyclicSpan_le_remainder_image T v p hp hpv)

/-- A cyclic space is finite-dimensional exactly when its infinite power
    sequence has a nontrivial linear dependence. -/
theorem cyclicSpan_finiteDimensional_iff_not_linearIndependent
    (T : Module.End k M) (v : M) :
    FiniteDimensional k (cyclicSpan T v) ↔
      ¬ LinearIndependent k (fun n : ℕ => (T ^ n) v) := by
  constructor
  · intro hfin hli
    exact cyclicSpan_not_finiteDimensional_of_linearIndependent T v hli hfin
  · intro hn
    rw [Polynomial.linearIndependent_powers_iff_aeval] at hn
    push Not at hn
    obtain ⟨p,hpv,hp⟩ := hn
    exact cyclicSpan_finiteDimensional_of_aeval_eq_zero T v p hp hpv

/-- The exact annihilating-polynomial criterion. It is a mathematical
    equivalence, not a total decision procedure for finding or excluding `p`. -/
theorem cyclicSpan_finiteDimensional_iff_exists_annihilating_polynomial
    (T : Module.End k M) (v : M) :
    FiniteDimensional k (cyclicSpan T v) ↔
      ∃ p : Polynomial k, p ≠ 0 ∧ Polynomial.aeval T p v = 0 := by
  rw [cyclicSpan_finiteDimensional_iff_not_linearIndependent,
    Polynomial.linearIndependent_powers_iff_aeval]
  push Not
  constructor
  · rintro ⟨p,hpv,hp⟩
    exact ⟨p,hp,hpv⟩
  · rintro ⟨p,hp,hpv⟩
    exact ⟨p,hpv,hp⟩

/-- Infinite-dimensionality of a cyclic orbit is equivalent to independence
    of all its powers. No finite stopping rule is asserted. -/
theorem cyclicSpan_not_finiteDimensional_iff_linearIndependent
    (T : Module.End k M) (v : M) :
    ¬ FiniteDimensional k (cyclicSpan T v) ↔
      LinearIndependent k (fun n : ℕ => (T ^ n) v) := by
  rw [cyclicSpan_finiteDimensional_iff_not_linearIndependent, not_not]

end
end Closure.CyclicOperators
