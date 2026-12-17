module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Tactic

@[expose] public section

/-!
# The actual leading coefficient of a Laurent differential operator

This module computes the principal term of `lambda * f' + a * f` in formal
Laurent series. The lower support bounds include zero series. If the linear
indicial expression does not vanish, the order drops by exactly the prescribed
positive integer. No principal-term formula is assumed as a hypothesis.
-/

namespace Closure.LaurentIndicial

noncomputable section

open HahnSeries

variable {k : Type*} [Field k]

/-- All coefficients strictly below `s` vanish. This includes the zero series. -/
def SupportedFrom (f : LaurentSeries k) (s : ℤ) : Prop :=
  ∀ n : ℤ, n < s → f.coeff n = 0

theorem supportedFrom_zero (s : ℤ) : SupportedFrom (0 : LaurentSeries k) s := by
  intro n hn
  simp

theorem supportedFrom_order (f : LaurentSeries k) : SupportedFrom f f.order :=
  fun _ hn => coeff_eq_zero_of_lt_order hn

theorem supportedFrom_iff_le_order (f : LaurentSeries k) (hf : f ≠ 0) (s : ℤ) :
    SupportedFrom f s ↔ s ≤ f.order :=
  (HahnSeries.le_order_iff_forall hf).symm

theorem supportedFrom_mono (f : LaurentSeries k) {s t : ℤ}
    (h : SupportedFrom f s) (hts : t ≤ s) : SupportedFrom f t :=
  fun n hn => h n (lt_of_lt_of_le hn hts)

theorem supportedFrom_add (f g : LaurentSeries k) (s : ℤ)
    (hf : SupportedFrom f s) (hg : SupportedFrom g s) : SupportedFrom (f+g) s := by
  intro n hn
  simp [hf n hn, hg n hn]

theorem supportedFrom_mul (f g : LaurentSeries k) (s t : ℤ)
    (hf : SupportedFrom f s) (hg : SupportedFrom g t) : SupportedFrom (f*g) (s+t) := by
  by_cases hf0 : f = 0
  · simp only [hf0, zero_mul]
    exact supportedFrom_zero _
  by_cases hg0 : g = 0
  · simp only [hg0, mul_zero]
    exact supportedFrom_zero _
  apply (supportedFrom_iff_le_order _ (mul_ne_zero hf0 hg0) _).mpr
  rw [HahnSeries.order_mul_of_ne_zero (mul_ne_zero
    (HahnSeries.leadingCoeff_ne_zero.mpr hf0) (HahnSeries.leadingCoeff_ne_zero.mpr hg0))]
  exact add_le_add ((supportedFrom_iff_le_order _ hf0 _).mp hf)
    ((supportedFrom_iff_le_order _ hg0 _).mp hg)

/-- The coefficient at the sum of two support bounds is a single product. -/
theorem coeff_mul_at_bounds (f g : LaurentSeries k) (s t : ℤ)
    (hf : SupportedFrom f s) (hg : SupportedFrom g t) :
    (f*g).coeff (s+t) = f.coeff s * g.coeff t := by
  by_cases hf0 : f = 0
  · simp [hf0]
  by_cases hg0 : g = 0
  · simp [hg0]
  have hsf := (supportedFrom_iff_le_order _ hf0 _).mp hf
  have htg := (supportedFrom_iff_le_order _ hg0 _).mp hg
  have hprod : (f*g).order = f.order+g.order :=
    HahnSeries.order_mul_of_ne_zero (mul_ne_zero
      (HahnSeries.leadingCoeff_ne_zero.mpr hf0) (HahnSeries.leadingCoeff_ne_zero.mpr hg0))
  by_cases hs : s = f.order
  · by_cases ht : t = g.order
    · rw [hs, ht, HahnSeries.coeff_mul_order_add_order, HahnSeries.leadingCoeff_eq,
        HahnSeries.leadingCoeff_eq]
    · have ht' : t < g.order := lt_of_le_of_ne htg ht
      rw [HahnSeries.coeff_eq_zero_of_lt_order ht', mul_zero]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hprod]; omega)
  · have hs' : s < f.order := lt_of_le_of_ne hsf hs
    rw [HahnSeries.coeff_eq_zero_of_lt_order hs', zero_mul]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hprod]; omega)

theorem derivative_coeff (f : LaurentSeries k) (n : ℤ) :
    (LaurentSeries.derivative k f).coeff n = ((n+1 : ℤ) : k) * f.coeff (n+1) := by
  simp [LaurentSeries.derivative, zsmul_eq_mul]

theorem supportedFrom_derivative (f : LaurentSeries k) (s : ℤ)
    (hf : SupportedFrom f s) : SupportedFrom (LaurentSeries.derivative k f) (s-1) := by
  intro n hn
  rw [derivative_coeff, hf (n+1) (by omega), mul_zero]

/-- The genuine Laurent-series differential operator, as a linear map over `k`. -/
def differentialOperator (lambda a : LaurentSeries k) :
    Module.End k (LaurentSeries k) where
  toFun f := lambda * LaurentSeries.derivative k f + a*f
  map_add' f g := by simp [mul_add, add_add_add_comm]
  map_smul' c f := by
    simp only [map_smul, RingHom.id_apply]
    simp only [← HahnSeries.single_zero_mul_eq_smul]
    ring

@[simp] theorem differentialOperator_apply (lambda a f : LaurentSeries k) :
    differentialOperator lambda a f = lambda * LaurentSeries.derivative k f + a*f := rfl

/-- The linear indicial expression, evaluated at an integer exponent. -/
def indicial (lambda a : LaurentSeries k) (r s : ℤ) : k :=
  lambda.coeff (1-r) * (s:k) + a.coeff (-r)

theorem operator_supportedFrom (lambda a f : LaurentSeries k) (r s : ℤ)
    (hlambda : SupportedFrom lambda (1-r)) (ha : SupportedFrom a (-r))
    (hf : SupportedFrom f s) :
    SupportedFrom (differentialOperator lambda a f) (s-r) := by
  apply supportedFrom_add
  · have h := supportedFrom_mul lambda (LaurentSeries.derivative k f) (1-r) (s-1)
      hlambda (supportedFrom_derivative f s hf)
    convert h using 1
    omega
  · have h := supportedFrom_mul a f (-r) s ha hf
    convert h using 1
    omega

/-- The principal coefficient is computed, including all possible cancellations. -/
theorem operator_principal_coeff (lambda a f : LaurentSeries k) (r s : ℤ)
    (hlambda : SupportedFrom lambda (1-r)) (ha : SupportedFrom a (-r))
    (hf : SupportedFrom f s) :
    (differentialOperator lambda a f).coeff (s-r) =
      indicial lambda a r s * f.coeff s := by
  change (lambda * LaurentSeries.derivative k f + a*f).coeff (s-r) = _
  rw [HahnSeries.coeff_add]
  have hd := coeff_mul_at_bounds lambda (LaurentSeries.derivative k f) (1-r) (s-1)
    hlambda (supportedFrom_derivative f s hf)
  have hm := coeff_mul_at_bounds a f (-r) s ha hf
  have he1 : 1-r+(s-1) = s-r := by omega
  have he2 : -r+s = s-r := by omega
  rw [he1, derivative_coeff] at hd
  rw [he2] at hm
  rw [hd, hm]
  simp only [sub_add_cancel, indicial]
  ring

/-- Away from the indicial root the image is nonzero and its order is exact. -/
theorem operator_order_of_indicial_ne_zero (lambda a f : LaurentSeries k) (r : ℤ)
    (hlambda : SupportedFrom lambda (1-r)) (ha : SupportedFrom a (-r))
    (hf : f ≠ 0) (hind : indicial lambda a r f.order ≠ 0) :
    differentialOperator lambda a f ≠ 0 ∧
      (differentialOperator lambda a f).order = f.order-r := by
  have hcoeff : (differentialOperator lambda a f).coeff (f.order-r) ≠ 0 := by
    rw [operator_principal_coeff lambda a f r f.order hlambda ha (supportedFrom_order f)]
    exact mul_ne_zero hind (HahnSeries.coeff_order_eq_zero.not.mpr hf)
  have hnonzero := HahnSeries.ne_zero_of_coeff_ne_zero hcoeff
  refine ⟨hnonzero, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hcoeff) ?_⟩
  exact (supportedFrom_iff_le_order _ hnonzero _).mp
    (operator_supportedFrom lambda a f r f.order hlambda ha (supportedFrom_order f))

end
end Closure.LaurentIndicial
