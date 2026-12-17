module

public import Closure.CyclicOrbitRelations
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# Minimal polynomial of a cyclic vector

An annihilating polynomial of degree `d` is minimal when the first `d`
operator powers of the seed are linearly independent.  The same hypotheses
identify `d` with the dimension of the entire cyclic space.  No nonzero-seed
assumption is needed: the constant polynomial `1` gives degree and dimension
zero for the zero seed.
-/

namespace Closure.CyclicOperators

noncomputable section

open Polynomial
open scoped BigOperators

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- The evaluation of a polynomial supported below `d` is a relation among
the first `d` powers. This formulation also covers the zero polynomial and
`d = 0`. -/
theorem aeval_apply_eq_sum_fin_of_degree_lt
    (T : Module.End k M) (v : M) {d : ℕ} (q : k[X])
    (hdeg : q.degree < (d : WithBot ℕ)) :
    Polynomial.aeval T q v = ∑ i : Fin d, q.coeff i.val • (T ^ i.val) v := by
  rw [Polynomial.aeval_endomorphism]
  exact (Polynomial.sum_fin (fun n a => a • (T ^ n) v)
    (by intro n; exact zero_smul k _) hdeg).symm

/-- Independence of the first powers excludes every nonzero annihilator
whose degree is smaller than the length of that prefix. -/
theorem annihilator_eq_zero_of_degree_lt
    (T : Module.End k M) (v : M) {d : ℕ}
    (hli : LinearIndependent k (fun i : Fin d => (T ^ i.val) v))
    (q : k[X]) (hdeg : q.degree < (d : WithBot ℕ))
    (hqv : Polynomial.aeval T q v = 0) : q = 0 := by
  have hc : ∀ i : Fin d, q.coeff i.val = 0 :=
    Fintype.linearIndependent_iff.mp hli (fun i => q.coeff i.val) (by
      rw [← aeval_apply_eq_sum_fin_of_degree_lt T v q hdeg]
      exact hqv)
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_zero]
  by_cases hn : n < d
  · exact hc ⟨n, hn⟩
  · exact (Polynomial.degree_lt_iff_coeff_zero q d).mp hdeg n (Nat.le_of_not_gt hn)

/-- Every nonzero annihilator has degree at least the length of any
independent initial orbit prefix. -/
theorem annihilator_natDegree_ge_of_prefix_independent
    (T : Module.End k M) (v : M) {d : ℕ}
    (hli : LinearIndependent k (fun i : Fin d => (T ^ i.val) v))
    (q : k[X]) (hq : q ≠ 0) (hqv : Polynomial.aeval T q v = 0) :
    d ≤ q.natDegree := by
  by_contra h
  have hlt : q.natDegree < d := Nat.lt_of_not_ge h
  exact hq (annihilator_eq_zero_of_degree_lt T v hli q
    ((Polynomial.natDegree_lt_iff_degree_lt hq).mp hlt) hqv)

/-- A nonzero annihilator bounds the dimension of the cyclic space by its
degree. -/
theorem cyclicSpan_finrank_le_of_annihilator
    (T : Module.End k M) (v : M) (p : k[X])
    (hp : p ≠ 0) (hpv : Polynomial.aeval T p v = 0) :
    Module.finrank k (cyclicSpan T v) ≤ p.natDegree := by
  let : FiniteDimensional k (Polynomial.degreeLT k p.natDegree) :=
    FiniteDimensional.of_injective
      (Polynomial.degreeLTEquiv k p.natDegree).toLinearMap
      (Polynomial.degreeLTEquiv k p.natDegree).injective
  let : FiniteDimensional k
      ((Polynomial.degreeLT k p.natDegree).map (polynomialOrbitMap T v)) :=
    Module.Finite.map _ _
  calc
    Module.finrank k (cyclicSpan T v) ≤
        Module.finrank k
          ((Polynomial.degreeLT k p.natDegree).map (polynomialOrbitMap T v)) :=
      Submodule.finrank_mono (cyclicSpan_le_remainder_image T v p hp hpv)
    _ ≤ Module.finrank k (Polynomial.degreeLT k p.natDegree) :=
      Submodule.finrank_map_le _ _
    _ = p.natDegree := by
      rw [(Polynomial.degreeLTEquiv k p.natDegree).finrank_eq]
      simp

/-- Independent powers inside a finite cyclic space give the converse
dimension bound. -/
theorem prefix_length_le_cyclicSpan_finrank
    (T : Module.End k M) (v : M) [FiniteDimensional k (cyclicSpan T v)]
    {d : ℕ} (hli : LinearIndependent k (fun i : Fin d => (T ^ i.val) v)) :
    d ≤ Module.finrank k (cyclicSpan T v) := by
  have hli' : LinearIndependent k
      (fun i : Fin d =>
        (⟨(T ^ i.val) v, pow_mem_cyclicSpan T v i.val⟩ : cyclicSpan T v)) := by
    apply LinearIndependent.of_comp (cyclicSpan T v).subtype
    exact hli
  simpa using hli'.fintype_card_le_finrank

/-- The degree of a first dependence is exactly the dimension of the
whole cyclic space. -/
theorem cyclicSpan_finrank_eq_of_annihilator
    (T : Module.End k M) (v : M) (p : k[X])
    (hp : p ≠ 0) (hpv : Polynomial.aeval T p v = 0)
    (hli : LinearIndependent k (fun i : Fin p.natDegree => (T ^ i.val) v)) :
    Module.finrank k (cyclicSpan T v) = p.natDegree := by
  let : FiniteDimensional k (cyclicSpan T v) :=
    cyclicSpan_finiteDimensional_of_aeval_eq_zero T v p hp hpv
  exact le_antisymm (cyclicSpan_finrank_le_of_annihilator T v p hp hpv)
    (prefix_length_le_cyclicSpan_finrank T v hli)

/-- Every annihilator is divisible by the polynomial of the first
dependence; division leaves a smaller annihilator, which must vanish. -/
theorem annihilator_dvd_of_prefix_independent
    (T : Module.End k M) (v : M) (p : k[X])
    (hp : p ≠ 0) (hpv : Polynomial.aeval T p v = 0)
    (hli : LinearIndependent k (fun i : Fin p.natDegree => (T ^ i.val) v))
    (q : k[X]) (hqv : Polynomial.aeval T q v = 0) : p ∣ q := by
  apply EuclideanDomain.mod_eq_zero.mp
  apply annihilator_eq_zero_of_degree_lt T v hli
  · exact lt_of_lt_of_le (Polynomial.degree_mod_lt q hp) Polynomial.degree_le_natDegree
  · rw [aeval_mod_apply_eq T v p q hpv, hqv]

/-- The first-dependence polynomial generates the entire annihilator
ideal of the cyclic vector. -/
theorem annihilator_iff_dvd_of_prefix_independent
    (T : Module.End k M) (v : M) (p : k[X])
    (hp : p ≠ 0) (hpv : Polynomial.aeval T p v = 0)
    (hli : LinearIndependent k (fun i : Fin p.natDegree => (T ^ i.val) v))
    (q : k[X]) : Polynomial.aeval T q v = 0 ↔ p ∣ q := by
  constructor
  · exact annihilator_dvd_of_prefix_independent T v p hp hpv hli q
  · rintro ⟨r, rfl⟩
    rw [mul_comm p r, Polynomial.aeval_mul, Module.End.mul_apply, hpv, map_zero]

/-- Monic normalization makes the minimal-degree annihilator unique. -/
theorem monic_annihilator_unique_of_prefix_independent
    (T : Module.End k M) (v : M) (p : k[X])
    (hp : p.Monic) (hpv : Polynomial.aeval T p v = 0)
    (hli : LinearIndependent k (fun i : Fin p.natDegree => (T ^ i.val) v))
    (q : k[X]) (hq : q.Monic) (hqv : Polynomial.aeval T q v = 0)
    (hdeg : q.natDegree ≤ p.natDegree) : q = p :=
  Polynomial.eq_of_monic_of_dvd_of_natDegree_le hp hq
    (annihilator_dvd_of_prefix_independent T v p hp.ne_zero hpv hli q hqv) hdeg

end
end Closure.CyclicOperators
