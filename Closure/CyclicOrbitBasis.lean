module

public import Closure.CyclicMinimalPolynomial
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# The explicit power basis of a finite cyclic space

A nonzero annihilator of degree `d`, together with independence of the first
`d` powers, identifies those very powers as a basis of the whole cyclic space.
The basis is indexed by `Fin d`; the degree-zero case is therefore included
without a nonzero-seed or positive-dimension assumption.
-/

namespace Closure.CyclicOperators

noncomputable section

open Polynomial

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- The first powers form a basis when their length is the degree of a
nonzero annihilator and they are linearly independent. -/
def basisOfAnnihilator (T : Module.End k M) (v : M) (p : k[X])
    (hp : p ≠ 0) (hpv : Polynomial.aeval T p v = 0)
    (hli : LinearIndependent k (fun i : Fin p.natDegree => (T ^ i.val) v)) :
    Module.Basis (Fin p.natDegree) k (cyclicSpan T v) := by
  let : FiniteDimensional k (cyclicSpan T v) :=
    cyclicSpan_finiteDimensional_of_aeval_eq_zero T v p hp hpv
  apply basisOfLinearIndependentOfCardEqFinrank'
    (fun i : Fin p.natDegree =>
      (⟨(T ^ i.val) v, pow_mem_cyclicSpan T v i.val⟩ : cyclicSpan T v))
  · apply LinearIndependent.of_comp (cyclicSpan T v).subtype
    exact hli
  · simpa using (cyclicSpan_finrank_eq_of_annihilator T v p hp hpv hli).symm

/-- The basis does not replace the powers by a different independent family. -/
@[simp] theorem basisOfAnnihilator_apply
    (T : Module.End k M) (v : M) (p : k[X])
    (hp : p ≠ 0) (hpv : Polynomial.aeval T p v = 0)
    (hli : LinearIndependent k (fun i : Fin p.natDegree => (T ^ i.val) v))
    (i : Fin p.natDegree) :
    (basisOfAnnihilator T v p hp hpv hli i : M) = (T ^ i.val) v := by
  simp [basisOfAnnihilator]

/-- The finite initial power family spans precisely the entire cyclic space. -/
theorem cyclicSpan_eq_span_prefix_of_annihilator
    (T : Module.End k M) (v : M) (p : k[X])
    (hp : p ≠ 0) (hpv : Polynomial.aeval T p v = 0)
    (hli : LinearIndependent k (fun i : Fin p.natDegree => (T ^ i.val) v)) :
    cyclicSpan T v =
      Submodule.span k (Set.range (fun i : Fin p.natDegree => (T ^ i.val) v)) := by
  simpa only [basisOfAnnihilator_apply] using
    (span_coe_basis (cyclicSpan T v) (basisOfAnnihilator T v p hp hpv hli)).symm

end
end Closure.CyclicOperators
