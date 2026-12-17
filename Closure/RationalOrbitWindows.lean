module

public import Closure.CyclicOrbitRelations
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.RingTheory.Localization.Integer

@[expose] public section

/-!
# Finite-dimensional rational windows

The space of rational functions `p / D` with `degree p < N` has dimension `N`
when `D ≠ 0`. Its membership condition is exactly a denominator divisibility
condition together with a degree bound at infinity. Every finite-dimensional
subspace of `RatFunc k` is contained in such a window.

These statements supply the global finite-dimensional target for a local
pole-bound argument. They do not construct an a priori window from the
coefficients of a differential operator.
-/

namespace Closure.RationalWindows
noncomputable section
open Polynomial
variable {k : Type*} [Field k]

/-- Divide embedded polynomials by a fixed polynomial denominator. -/
def quotientLinearMap (D : k[X]) : k[X] →ₗ[k] RatFunc k where
  toFun p := algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) D
  map_add' p q := by simp [add_div]
  map_smul' c p := by simp [Algebra.smul_def, mul_div_assoc]

@[simp] theorem quotientLinearMap_apply (D p : k[X]) :
    quotientLinearMap D p = algebraMap k[X] (RatFunc k) p /
      algebraMap k[X] (RatFunc k) D := rfl

/-- Rational functions with fixed denominator `D` and numerator degree `< N`. -/
def rationalWindow (D : k[X]) (N : ℕ) : Submodule k (RatFunc k) :=
  (Polynomial.degreeLT k N).map (quotientLinearMap D)

theorem rationalWindow_finiteDimensional (D : k[X]) (N : ℕ) :
    FiniteDimensional k (rationalWindow D N) := by
  let : FiniteDimensional k (Polynomial.degreeLT k N) :=
    FiniteDimensional.of_injective
      (Polynomial.degreeLTEquiv k N).toLinearMap
      (Polynomial.degreeLTEquiv k N).injective
  exact Module.Finite.map _ _

theorem rationalWindow_finrank_le (D : k[X]) (N : ℕ) :
    Module.finrank k (rationalWindow D N) ≤ N := by
  let : FiniteDimensional k (Polynomial.degreeLT k N) :=
    FiniteDimensional.of_injective
      (Polynomial.degreeLTEquiv k N).toLinearMap
      (Polynomial.degreeLTEquiv k N).injective
  calc
    Module.finrank k (rationalWindow D N) ≤
        Module.finrank k (Polynomial.degreeLT k N) :=
      Submodule.finrank_map_le _ _
    _ = Module.finrank k (Fin N → k) := (Polynomial.degreeLTEquiv k N).finrank_eq
    _ = N := by simp

theorem mem_rationalWindow_iff (D : k[X]) (N : ℕ) (r : RatFunc k) :
    r ∈ rationalWindow D N ↔ ∃ p : k[X], p.degree < N ∧
      algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) D = r := by
  simp only [rationalWindow, Submodule.mem_map, Polynomial.mem_degreeLT,
    quotientLinearMap_apply]

theorem quotientLinearMap_injective (D : k[X]) (hD : D ≠ 0) :
    Function.Injective (quotientLinearMap D) := by
  intro p q hpq
  apply RatFunc.algebraMap_injective k
  exact (div_left_inj' (RatFunc.algebraMap_ne_zero hD)).mp hpq

/-- A nonzero denominator preserves all `N` numerator coefficients. -/
theorem rationalWindow_finrank (D : k[X]) (hD : D ≠ 0) (N : ℕ) :
    Module.finrank k (rationalWindow D N) = N := by
  calc
    Module.finrank k (rationalWindow D N) =
        Module.finrank k (Polynomial.degreeLT k N) :=
      (Submodule.equivMapOfInjective (quotientLinearMap D)
        (quotientLinearMap_injective D hD) _).finrank_eq.symm
    _ = Module.finrank k (Fin N → k) := (Polynomial.degreeLTEquiv k N).finrank_eq
    _ = N := by simp

/-- The zero case is separate because `RatFunc.intDegree 0 = 0`. -/
theorem mem_rationalWindow_iff_denom_degree (D : k[X]) (hD : D ≠ 0)
    (N : ℕ) (r : RatFunc k) :
    r ∈ rationalWindow D N ↔ r = 0 ∨
      (r.denom ∣ D ∧ r.intDegree + (D.natDegree : ℤ) < (N : ℤ)) := by
  constructor
  · intro h
    by_cases hr : r = 0
    · exact Or.inl hr
    right
    obtain ⟨p,hp,hpr⟩ := (mem_rationalWindow_iff D N r).mp h
    have hp0 : p ≠ 0 := by
      intro hp0
      apply hr
      rw [← hpr, hp0, map_zero, zero_div]
    refine ⟨?_,?_⟩
    · rw [← hpr]
      exact RatFunc.denom_div_dvd _ _
    · rw [← hpr, RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hp0)
        (RatFunc.algebraMap_ne_zero hD), RatFunc.intDegree_polynomial,
        RatFunc.intDegree_polynomial]
      have hnat := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp
      omega
  · rintro (rfl | ⟨hdiv,hdeg⟩)
    · exact Submodule.zero_mem _
    obtain ⟨p,hpr⟩ := (RatFunc.denom_dvd hD).mp hdiv
    apply (mem_rationalWindow_iff D N r).mpr
    refine ⟨p,?_,hpr.symm⟩
    by_cases hp0 : p = 0
    · simp [hp0]
    · rw [hpr, RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hp0)
        (RatFunc.algebraMap_ne_zero hD), RatFunc.intDegree_polynomial,
        RatFunc.intDegree_polynomial] at hdeg
      apply (Polynomial.natDegree_lt_iff_degree_lt hp0).mp
      omega

theorem cyclicSpan_le_rationalWindow (T : Module.End k (RatFunc k))
    (r : RatFunc k) (D : k[X]) (N : ℕ)
    (h : ∀ n : ℕ, (T ^ n) r ∈ rationalWindow D N) :
    CyclicOperators.cyclicSpan T r ≤ rationalWindow D N := by
  rw [CyclicOperators.cyclicSpan_eq_span_powers]
  apply Submodule.span_le.mpr
  rintro _ ⟨n,rfl⟩
  exact h n

theorem cyclicSpan_finiteDimensional_of_rationalWindow
    (T : Module.End k (RatFunc k)) (r : RatFunc k) (D : k[X]) (N : ℕ)
    (h : ∀ n : ℕ, (T ^ n) r ∈ rationalWindow D N) :
    FiniteDimensional k (CyclicOperators.cyclicSpan T r) := by
  let : FiniteDimensional k (rationalWindow D N) :=
    rationalWindow_finiteDimensional D N
  exact Submodule.finiteDimensional_of_le (cyclicSpan_le_rationalWindow T r D N h)

/-- Clearing finitely many denominators and bounding their numerators. -/
theorem finite_set_in_rationalWindow (s : Finset (RatFunc k)) :
    ∃ D : k[X], D ≠ 0 ∧ ∃ N : ℕ, ∀ r ∈ s, r ∈ rationalWindow D N := by
  classical
  let M := nonZeroDivisors k[X]
  let d : M := IsLocalization.commonDenom M s id
  let p : s → k[X] := IsLocalization.integerMultiple M s id
  let N := s.attach.sup (fun i => (p i).natDegree) + 1
  have hd : (d : k[X]) ≠ 0 := nonZeroDivisors.ne_zero d.property
  refine ⟨d,hd,N,?_⟩
  intro r hr
  let i : s := ⟨r,hr⟩
  apply (mem_rationalWindow_iff (d : k[X]) N r).mpr
  refine ⟨p i,?_,?_⟩
  · have hle : (p i).natDegree ≤ s.attach.sup (fun j => (p j).natDegree) :=
      Finset.le_sup (f := fun j : s => (p j).natDegree) (Finset.mem_attach s i)
    by_cases hp0 : p i = 0
    · simp [hp0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hp0).mp
        (show (p i).natDegree < N from Nat.lt_succ_of_le hle)
  · apply (div_eq_iff (RatFunc.algebraMap_ne_zero hd)).mpr
    have hc := IsLocalization.map_integerMultiple M s id i
    change algebraMap k[X] (RatFunc k) (p i) = (d : k[X]) • r at hc
    simpa only [Algebra.smul_def,mul_comm] using hc

/-- Rational windows are cofinal among finite-dimensional subspaces. -/
theorem finiteDimensional_iff_le_rationalWindow (W : Submodule k (RatFunc k)) :
    FiniteDimensional k W ↔
      ∃ D : k[X], D ≠ 0 ∧ ∃ N : ℕ, W ≤ rationalWindow D N := by
  constructor
  · intro hfin
    obtain ⟨s,hs⟩ := (Submodule.fg_iff_finiteDimensional W).mpr hfin
    obtain ⟨D,hD,N,hmem⟩ := finite_set_in_rationalWindow s
    refine ⟨D,hD,N,?_⟩
    rw [← hs]
    exact Submodule.span_le.mpr hmem
  · rintro ⟨D,hD,N,hle⟩
    let : FiniteDimensional k (rationalWindow D N) :=
      rationalWindow_finiteDimensional D N
    exact Submodule.finiteDimensional_of_le hle

/-- Exact mathematical boundedness criterion; its existential window is not
claimed to be effectively computable from arbitrary operator data. -/
theorem cyclicSpan_finiteDimensional_iff_rationalWindow
    (T : Module.End k (RatFunc k)) (r : RatFunc k) :
    FiniteDimensional k (CyclicOperators.cyclicSpan T r) ↔
      ∃ D : k[X], D ≠ 0 ∧ ∃ N : ℕ,
        ∀ n : ℕ, (T ^ n) r ∈ rationalWindow D N := by
  rw [finiteDimensional_iff_le_rationalWindow]
  constructor
  · rintro ⟨D,hD,N,hle⟩
    exact ⟨D,hD,N,fun n => hle (CyclicOperators.pow_mem_cyclicSpan T r n)⟩
  · rintro ⟨D,hD,N,hmem⟩
    exact ⟨D,hD,N,cyclicSpan_le_rationalWindow T r D N hmem⟩

end
end Closure.RationalWindows
