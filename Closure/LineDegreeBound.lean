module

public import Closure.LineCriterion

@[expose] public section

/-!
# Degree argument for polynomial vector fields on a line

This is the algebraic heart of the missing direction of the one-dimensional
criterion.  Work with polynomial coefficients; a field `f ∂ₓ` has coefficient `f`.

**Review status:** written against mathlib's documented APIs, but this copy has
not yet been compiled.  Do not describe the theorem as kernel-checked until
`lake build` succeeds on the user's Lean 4.35.0 installation.
-/

namespace Closure

open Polynomial

noncomputable section

/-- Polynomial coefficient of the Lie bracket of `f∂ₓ` and `g∂ₓ`. -/
def lineBracket (f g : Polynomial ℚ) : Polynomial ℚ :=
  f * derivative g - g * derivative f

/-- The leading coefficient of the bracket, if the positive degrees differ.
The cast difference is taken in `ℚ`, not by truncated subtraction in `ℕ`. -/
theorem lineBracket_highCoeff (f g : Polynomial ℚ)
    (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) :
    (lineBracket f g).coeff (f.natDegree + g.natDegree - 1) =
      ((g.natDegree : ℚ) - (f.natDegree : ℚ)) *
        f.leadingCoeff * g.leadingCoeff := by
  let N := f.natDegree + g.natDegree - 1
  have hfg : N = f.natDegree + (derivative g).natDegree := by
    dsimp [N]
    rw [Polynomial.natDegree_derivative]
    omega
  have hgf : N = g.natDegree + (derivative f).natDegree := by
    dsimp [N]
    rw [Polynomial.natDegree_derivative]
    omega
  have hleft : (f * derivative g).coeff N =
      f.leadingCoeff * (g.leadingCoeff * (g.natDegree : ℚ)) := by
    have h := Polynomial.natDegree_add_coeff_mul f (derivative g)
    rw [← hfg] at h
    simpa only [Polynomial.coeff_natDegree,
      Polynomial.leadingCoeff_derivative] using h
  have hright : (g * derivative f).coeff N =
      g.leadingCoeff * (f.leadingCoeff * (f.natDegree : ℚ)) := by
    have h := Polynomial.natDegree_add_coeff_mul g (derivative f)
    rw [← hgf] at h
    simpa only [Polynomial.coeff_natDegree,
      Polynomial.leadingCoeff_derivative] using h
  change (f * derivative g - g * derivative f).coeff N = _
  rw [Polynomial.coeff_sub, hleft, hright]
  ring

/-- If `deg g ≥ 2` and `deg f > deg g`, the bracket has a nonzero
coefficient strictly above `deg f`.  This is the crucial contradiction for a
finite-dimensional Lie algebra. -/
theorem lineBracket_exceeds (f g : Polynomial ℚ)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hg2 : 2 ≤ g.natDegree) (hdeg : g.natDegree < f.natDegree) :
    ∃ N : ℕ, f.natDegree < N ∧ (lineBracket f g).coeff N ≠ 0 := by
  refine ⟨f.natDegree + g.natDegree - 1, by omega, ?_⟩
  rw [lineBracket_highCoeff f g (by omega) (by omega)]
  have hn : (g.natDegree : ℚ) - (f.natDegree : ℚ) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (Nat.ne_of_lt hdeg)
  have hf : f.leadingCoeff ≠ 0 := (Polynomial.leadingCoeff_ne_zero).mpr hf0
  have hg : g.leadingCoeff ≠ 0 := (Polynomial.leadingCoeff_ne_zero).mpr hg0
  exact mul_ne_zero (mul_ne_zero hn hf) hg

/-- The hypothesis on a coefficient subspace needed for a Lie algebra. -/
def LineBracketClosed (W : Submodule ℚ (Polynomial ℚ)) : Prop :=
  ∀ f ∈ W, ∀ g ∈ W, lineBracket f g ∈ W

/-- Three coefficients: at degrees 0, 1, and a chosen maximal degree. -/
def lineJet3 (N : ℕ) : Polynomial ℚ →ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearMap.pi fun i : Fin 3 =>
    Polynomial.lcoeff ℚ (if i.val = 0 then 0 else if i.val = 1 then 1 else N)

/-- For a bracket-closed subspace with a maximal-degree field `f`, its
three-coefficient jet is injective. -/
theorem lineJet3_injective (W : Submodule ℚ (Polynomial ℚ))
    (hbr : LineBracketClosed W) (f : Polynomial ℚ) (hfW : f ∈ W)
    (hmax : ∀ g ∈ W, g.degree ≤ f.degree) :
    Function.Injective ((lineJet3 f.natDegree).comp W.subtype) := by
  classical
  let J := (lineJet3 f.natDegree).comp W.subtype
  have hker : ∀ q : W, J q = 0 → q = 0 := by
    intro q hq
    let g : Polynomial ℚ := q.1
    have hgW : g ∈ W := q.2
    have hg0 : g.coeff 0 = 0 := by
      have t := congrArg (fun v : Fin 3 → ℚ => v ⟨0, by decide⟩) hq
      simpa [J, lineJet3, g] using t
    have hg1 : g.coeff 1 = 0 := by
      have t := congrArg (fun v : Fin 3 → ℚ => v ⟨1, by decide⟩) hq
      simpa [J, lineJet3, g] using t
    have hgN : g.coeff f.natDegree = 0 := by
      have t := congrArg (fun v : Fin 3 → ℚ => v ⟨2, by decide⟩) hq
      simpa [J, lineJet3, g] using t
    by_contra hq0
    have hg0' : g ≠ 0 := by
      intro hzero
      apply hq0
      apply Subtype.ext
      exact hzero
    have hf0 : f ≠ 0 := by
      intro hfzero
      have hdeg0 : g.degree ≤ (0 : Polynomial ℚ).degree := by
        simpa [hfzero] using hmax g hgW
      have : g = 0 := Polynomial.degree_eq_bot.mp (le_bot_iff.mp hdeg0)
      exact hg0' this
    have hgn : g.natDegree ≤ f.natDegree :=
      Polynomial.natDegree_le_natDegree (hmax g hgW)
    have hg_lt : g.natDegree < f.natDegree := by
      have hne : g.natDegree ≠ f.natDegree := by
        intro heq
        have hlead : g.leadingCoeff ≠ 0 :=
          (Polynomial.leadingCoeff_ne_zero).mpr hg0'
        apply hlead
        rw [← Polynomial.coeff_natDegree, heq]
        exact hgN
      omega
    have hg2 : 2 ≤ g.natDegree := by
      by_contra hlt
      have hm : g.natDegree ≤ 1 := by omega
      apply hg0'
      apply Polynomial.ext
      intro i
      by_cases hi0 : i = 0
      · simpa [hi0] using hg0
      by_cases hi1 : i = 1
      · simpa [hi1] using hg1
      · have hhi : g.natDegree < i := by omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hhi
    obtain ⟨N, hN, hcoeff⟩ :=
      lineBracket_exceeds f g hf0 hg0' hg2 hg_lt
    have hbW : lineBracket f g ∈ W := hbr f hfW g hgW
    have hbD : (lineBracket f g).natDegree ≤ f.natDegree :=
      Polynomial.natDegree_le_natDegree (hmax _ hbW)
    have hbN : (lineBracket f g).natDegree ≥ N := by
      by_contra hn
      have hlt : (lineBracket f g).natDegree < N := by omega
      exact hcoeff (Polynomial.coeff_eq_zero_of_natDegree_lt hlt)
    omega
  intro x y hxy
  have h0 : J (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  exact sub_eq_zero.mp (hker (x - y) h0)

/-- Main finite-dimensional degree bound for bracket-closed spaces of
univariate polynomial coefficients. -/
theorem linePolynomial_finrank_le_three (W : Submodule ℚ (Polynomial ℚ))
    [FiniteDimensional ℚ W] (hbr : LineBracketClosed W) :
    Module.finrank ℚ W ≤ 3 := by
  classical
  obtain ⟨s, hs⟩ : W.FG :=
    (Submodule.fg_iff_finiteDimensional W).mpr inferInstance
  by_cases hse : s = ∅
  · have hbot : W = ⊥ := by simpa [hse] using hs.symm
    -- `subst W` would eliminate W using the spanning equation `hs`
    -- instead of the zero-space equality `hbot`, leaving an unsimplified
    -- finrank goal.  Rewrite by the zero-space equality explicitly.
    rw [hbot]
    simp
  · have hsne : (s : Set (Polynomial ℚ)).Nonempty := by
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hse
      exact ⟨p, hp⟩
    obtain ⟨f, hfs, hmaxS⟩ :=
      Polynomial.exists_degree_le_of_mem_span_of_finite s.finite_toSet hsne
    have hfW : f ∈ W := by
      rw [← hs]
      exact Submodule.subset_span hfs
    have hmax : ∀ g ∈ W, g.degree ≤ f.degree := by
      intro g hg
      exact hmaxS g (by rw [hs]; exact hg)
    have hJ := lineJet3_injective W hbr f hfW hmax
    have hdim := LinearMap.finrank_le_finrank_of_injective hJ
    simpa using hdim

end
end Closure
