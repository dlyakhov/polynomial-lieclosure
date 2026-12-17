module

public import Closure.LaurentIndicial
public import Closure.LocalIndicialBound
public import Closure.CyclicOrbitRelations

@[expose] public section

/-!
# Local pole bounds for actual Laurent differential operators

The coefficient computation is combined with the attained-minimum theorem.
The singularity depth is defined from the coefficients themselves. A positive
depth forces the minimum of a nonzero finite invariant space to be an integer
indicial root. At depth zero every orbit preserves its initial lower bound.
-/

namespace Closure.LaurentIndicial

noncomputable section

open HahnSeries Closure.LocalIndicial Closure.SingleOperator Closure.CyclicOperators

variable {k : Type*} [Field k]

/-- The actual order of a Laurent series; the order of zero is ignored. -/
def integerOrder : IntegerOrder k (LaurentSeries k) where
  ord := HahnSeries.order
  smul_eq c f hc hf := by
    have hcf : c • f ≠ 0 := smul_ne_zero hc hf
    apply le_antisymm
    · have h := HahnSeries.le_order_smul (c⁻¹) (c • f)
        (by simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hf)
      simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h
    · exact HahnSeries.le_order_smul c f hcf
  add_ge f g _ _ hfg := HahnSeries.min_order_le_order_add hfg

@[simp] theorem integerOrder_ord (f : LaurentSeries k) :
    (integerOrder (k:=k)).ord f = f.order := rfl

theorem mem_atLeast_iff_supportedFrom (f : LaurentSeries k) (s : ℤ) :
    f ∈ (integerOrder (k:=k)).atLeast s ↔ SupportedFrom f s := by
  by_cases hf : f = 0
  · simp only [hf, IntegerOrder.mem_atLeast, true_or, true_iff]
    exact supportedFrom_zero s
  · simp only [IntegerOrder.mem_atLeast, hf, false_or, integerOrder_ord]
    exact (supportedFrom_iff_le_order f hf s).symm

/-- Zero coefficients do not impose an artificial pole order. -/
def singularityDepth (lambda a : LaurentSeries k) : ℤ := by
  classical
  exact max 0 (max (if lambda = 0 then 0 else 1-lambda.order)
    (if a = 0 then 0 else -a.order))

theorem singularityDepth_nonneg (lambda a : LaurentSeries k) :
    0 ≤ singularityDepth lambda a := le_max_left _ _

theorem lambda_supportedFrom_depth (lambda a : LaurentSeries k) :
    SupportedFrom lambda (1-singularityDepth lambda a) := by
  classical
  by_cases hl : lambda = 0
  · rw [hl]
    exact supportedFrom_zero _
  apply (supportedFrom_iff_le_order lambda hl _).mpr
  have h := (le_max_left (if lambda = 0 then 0 else 1-lambda.order)
      (if a = 0 then 0 else -a.order)).trans
    (le_max_right 0 (max (if lambda = 0 then 0 else 1-lambda.order)
      (if a = 0 then 0 else -a.order)))
  change (if lambda = 0 then 0 else 1-lambda.order) ≤ singularityDepth lambda a at h
  simp only [hl, ite_false] at h
  omega

theorem a_supportedFrom_depth (lambda a : LaurentSeries k) :
    SupportedFrom a (-singularityDepth lambda a) := by
  classical
  by_cases ha : a = 0
  · rw [ha]
    exact supportedFrom_zero _
  apply (supportedFrom_iff_le_order a ha _).mpr
  have h := (le_max_right (if lambda = 0 then 0 else 1-lambda.order)
      (if a = 0 then 0 else -a.order)).trans
    (le_max_right 0 (max (if lambda = 0 then 0 else 1-lambda.order)
      (if a = 0 then 0 else -a.order)))
  change (if a = 0 then 0 else -a.order) ≤ singularityDepth lambda a at h
  simp only [ha, ite_false] at h
  omega

/-- A positive depth has a nonzero derivative or multiplication principal coefficient. -/
theorem indicial_coefficients_not_both_zero (lambda a : LaurentSeries k)
    (hr : 0 < singularityDepth lambda a) :
    lambda.coeff (1-singularityDepth lambda a) ≠ 0 ∨
      a.coeff (-singularityDepth lambda a) ≠ 0 := by
  by_cases hl : lambda = 0
  · have ha : a ≠ 0 := by
      intro ha
      simp [singularityDepth, hl, ha] at hr
    have heq : -singularityDepth lambda a = a.order := by
      simp only [singularityDepth, hl, ha, ite_true, ite_false] at hr ⊢
      omega
    exact Or.inr (by rw [heq]; exact HahnSeries.coeff_order_eq_zero.not.mpr ha)
  by_cases ha : a = 0
  · have heq : 1-singularityDepth lambda a = lambda.order := by
      simp only [singularityDepth, hl, ha, ite_true, ite_false] at hr ⊢
      omega
    exact Or.inl (by rw [heq]; exact HahnSeries.coeff_order_eq_zero.not.mpr hl)
  have heq : 1-singularityDepth lambda a = lambda.order ∨
      -singularityDepth lambda a = a.order := by
    simp only [singularityDepth, hl, ha, ite_false] at hr ⊢
    omega
  rcases heq with heq | heq
  · exact Or.inl (by rw [heq]; exact HahnSeries.coeff_order_eq_zero.not.mpr hl)
  · exact Or.inr (by rw [heq]; exact HahnSeries.coeff_order_eq_zero.not.mpr ha)

theorem strictDrop_at_depth (lambda a : LaurentSeries k) :
    (integerOrder (k:=k)).StrictDrop (differentialOperator lambda a)
      (indicial lambda a (singularityDepth lambda a)) (singularityDepth lambda a) := by
  intro f hf hind
  exact operator_order_of_indicial_ne_zero lambda a f (singularityDepth lambda a)
    (lambda_supportedFrom_depth lambda a) (a_supportedFrom_depth lambda a) hf hind

/-- At depth zero a nonzero image cannot have lower order than its input. -/
theorem nondecreasing_of_depth_zero (lambda a : LaurentSeries k)
    (hr : singularityDepth lambda a = 0) :
    (integerOrder (k:=k)).Nondecreasing (differentialOperator lambda a) := by
  intro f hf hTf
  have h := operator_supportedFrom lambda a f (singularityDepth lambda a) f.order
    (lambda_supportedFrom_depth lambda a) (a_supportedFrom_depth lambda a)
    (supportedFrom_order f)
  rw [hr, sub_zero] at h
  exact (supportedFrom_iff_le_order _ hTf _).mp h

theorem cyclicSpan_supportedFrom_of_depth_zero (lambda a f : LaurentSeries k)
    (hr : singularityDepth lambda a = 0) (g : LaurentSeries k)
    (hg : g ∈ cyclicSpan (differentialOperator lambda a) f) :
    SupportedFrom g f.order := by
  apply (mem_atLeast_iff_supportedFrom g f.order).mp
  exact (integerOrder (k:=k)).cyclicSpan_le_atLeast_of_nondecreasing
    (differentialOperator lambda a) (nondecreasing_of_depth_zero lambda a hr) f hg

/-- A nonzero finite invariant Laurent space supplies an integer indicial root. -/
theorem finite_invariant_has_indicial_root (lambda a : LaurentSeries k)
    (hr : 0 < singularityDepth lambda a)
    (W : Submodule k (LaurentSeries k)) [FiniteDimensional k W]
    (hW : W ≠ ⊥) (hstable : Stable (differentialOperator lambda a) W) :
    ∃ s : ℤ, indicial lambda a (singularityDepth lambda a) s = 0 ∧
      ∀ f ∈ W, SupportedFrom f s := by
  obtain ⟨f,hf,hf0,hroot,hmin⟩ := (integerOrder (k:=k)).exists_minimum_root
    (differentialOperator lambda a) (indicial lambda a (singularityDepth lambda a))
    (singularityDepth lambda a) hr (strictDrop_at_depth lambda a) W hW hstable
  refine ⟨f.order,hroot,?_⟩
  intro g hg
  by_cases hg0 : g = 0
  · rw [hg0]
    exact supportedFrom_zero _
  · exact (supportedFrom_iff_le_order g hg0 _).mpr (hmin g hg hg0)

theorem cyclicSpan_infinite_of_no_integer_root (lambda a f : LaurentSeries k)
    (hr : 0 < singularityDepth lambda a) (hf : f ≠ 0)
    (hroot : ∀ s : ℤ, indicial lambda a (singularityDepth lambda a) s ≠ 0) :
    ¬ FiniteDimensional k (cyclicSpan (differentialOperator lambda a) f) :=
  (integerOrder (k:=k)).cyclicSpan_not_finiteDimensional_of_no_root
    (differentialOperator lambda a) (indicial lambda a (singularityDepth lambda a))
    (singularityDepth lambda a) hr (strictDrop_at_depth lambda a) hroot f hf

theorem powers_linearIndependent_of_no_integer_root (lambda a f : LaurentSeries k)
    (hr : 0 < singularityDepth lambda a) (hf : f ≠ 0)
    (hroot : ∀ s : ℤ, indicial lambda a (singularityDepth lambda a) s ≠ 0) :
    LinearIndependent k (fun n : ℕ => (differentialOperator lambda a ^ n) f) :=
  (cyclicSpan_not_finiteDimensional_iff_linearIndependent _ _).mp
    (cyclicSpan_infinite_of_no_integer_root lambda a f hr hf hroot)

section CharZero

variable [CharZero k]

/-- With nonzero derivative principal coefficient, the integer root is unique. -/
theorem indicial_integer_root_unique (lambda a : LaurentSeries k) (r s s₀ : ℤ)
    (hlambda : lambda.coeff (1-r) ≠ 0)
    (hs : indicial lambda a r s = 0) (hs₀ : indicial lambda a r s₀ = 0) : s = s₀ := by
  have heq : lambda.coeff (1-r) * (s:k) = lambda.coeff (1-r) * (s₀:k) := by
    have h := hs.trans hs₀.symm
    exact add_right_cancel h
  exact Int.cast_injective ((mul_left_cancel₀ hlambda) heq)

theorem cyclicSpan_supportedFrom_of_integer_root (lambda a f : LaurentSeries k)
    (hr : 0 < singularityDepth lambda a)
    (hlambda : lambda.coeff (1-singularityDepth lambda a) ≠ 0) (s₀ : ℤ)
    (hroot : indicial lambda a (singularityDepth lambda a) s₀ = 0)
    [FiniteDimensional k (cyclicSpan (differentialOperator lambda a) f)]
    (g : LaurentSeries k) (hg : g ∈ cyclicSpan (differentialOperator lambda a) f) :
    SupportedFrom g s₀ := by
  apply (mem_atLeast_iff_supportedFrom g s₀).mp
  exact (integerOrder (k:=k)).cyclicSpan_le_atLeast_of_unique_root
    (differentialOperator lambda a) (indicial lambda a (singularityDepth lambda a))
    (singularityDepth lambda a) s₀ hr (strictDrop_at_depth lambda a)
    (fun s hs => indicial_integer_root_unique lambda a _ s s₀ hlambda hs hroot) f hg

end CharZero
end
end Closure.LaurentIndicial
