module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A formal leaf of a differential field

The differential Taylor map sends f to the actual formal power series
whose n-th coefficient is δ^n(f)/n!. Its multiplicativity is proved by
coefficient induction and the Leibniz identity, without analytic existence
assumptions about integral curves.
-/

namespace Closure.FormalLeaf

noncomputable section

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

def taylor (δ : Derivation k F F) : F →ₗ[k] PowerSeries F where
  toFun f := PowerSeries.mk (fun n => (δ.toLinearMap ^ n) f / (n.factorial : F))
  map_add' f g := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_mk, map_add, add_div]
  map_smul' c f := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_smul, PowerSeries.coeff_mk]
    rw [map_smul]
    simp only [RingHom.id_apply, Algebra.smul_def]
    ring

@[simp] theorem coeff_taylor (δ : Derivation k F F) (f : F) (n : ℕ) :
    PowerSeries.coeff n (taylor δ f) = (δ.toLinearMap ^ n) f / (n.factorial : F) :=
  by exact PowerSeries.coeff_mk (R := F) n
      (fun m => (δ.toLinearMap ^ m) f / (m.factorial : F))

theorem coeff_taylor_iterate (δ : Derivation k F F) (f : F) (n : ℕ) :
    PowerSeries.coeff n (taylor δ f) = (δ^[n] f) / (n.factorial : F) := by
  rw [coeff_taylor, Module.End.pow_apply]
  rfl

@[simp] theorem constantCoeff_taylor (δ : Derivation k F F) (f : F) :
    PowerSeries.constantCoeff (taylor δ f) = f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_taylor]
  simp

theorem taylor_injective (δ : Derivation k F F) : Function.Injective (taylor δ) := by
  intro f g h
  have hc := congrArg PowerSeries.constantCoeff h
  simpa only [constantCoeff_taylor] using hc

variable [CharZero F]

theorem derivative_taylor (δ : Derivation k F F) (f : F) :
    PowerSeries.derivative (taylor δ f) = taylor δ (δ f) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative, coeff_taylor, coeff_taylor,
    pow_succ, Module.End.mul_apply]
  change ((δ.toLinearMap ^ n) (δ f) / ((n+1).factorial : F)) * (n+1) = _
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (n : F) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hf : (n.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

@[simp] theorem taylor_one (δ : Derivation k F F) : taylor δ 1 = 1 := by
  apply PowerSeries.derivative.ext
  · simp only [derivative_taylor, δ.map_one_eq_zero, map_zero, PowerSeries.derivative_one]
  · simp

theorem taylor_mul (δ : Derivation k F F) (f g : F) :
    taylor δ (f*g) = taylor δ f * taylor δ g := by
  apply PowerSeries.ext
  intro n
  induction n generalizing f g with
  | zero => simp only [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_taylor, map_mul]
  | succ n ih =>
      have hn : (n : F) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      apply mul_right_cancel₀ hn
      calc
        PowerSeries.coeff (n+1) (taylor δ (f*g)) * (n+1 : F) =
            PowerSeries.coeff n (PowerSeries.derivative (taylor δ (f*g))) :=
          (PowerSeries.coeff_derivative _ _).symm
        _ = PowerSeries.coeff n (taylor δ (f * δ g + g * δ f)) := by
          rw [derivative_taylor, Derivation.leibniz]
          rfl
        _ = PowerSeries.coeff n (taylor δ f * taylor δ (δ g) +
              taylor δ g * taylor δ (δ f)) := by
          simp only [map_add, ih]
        _ = PowerSeries.coeff n (PowerSeries.derivative (taylor δ f * taylor δ g)) := by
          rw [Derivation.leibniz, derivative_taylor, derivative_taylor]
          rfl
        _ = PowerSeries.coeff (n+1) (taylor δ f * taylor δ g) * (n+1 : F) :=
          PowerSeries.coeff_derivative _ _

/-- The differential Taylor expansion is an actual algebra homomorphism. -/
def taylorAlgHom (δ : Derivation k F F) : F →ₐ[k] PowerSeries F where
  toFun := taylor δ
  map_zero' := map_zero (taylor δ)
  map_add' := map_add (taylor δ)
  map_one' := taylor_one δ
  map_mul' := taylor_mul δ
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, taylor_one]
    exact (Algebra.algebraMap_eq_smul_one c).symm

theorem taylor_bracket (δ : Derivation k F F) (f g : F) :
    taylor δ (f * δ g - g * δ f) =
      taylor δ f * PowerSeries.derivative (taylor δ g) -
        taylor δ g * PowerSeries.derivative (taylor δ f) := by
  rw [map_sub, taylor_mul, taylor_mul, derivative_taylor, derivative_taylor]

theorem taylor_constant (δ : Derivation k F F) (u : F) (hu : δ u = 0) :
    taylor δ u = PowerSeries.C u := by
  apply PowerSeries.derivative.ext
  · simp only [derivative_taylor, hu, map_zero, PowerSeries.derivative_C]
  · simp

theorem iterate_derivative_taylor (δ : Derivation k F F) (f : F) (n : ℕ) :
    PowerSeries.derivative^[n] (taylor δ f) = taylor δ (δ^[n] f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, derivative_taylor,
        Function.iterate_succ_apply']

theorem constantCoeff_iterate_derivative_taylor (δ : Derivation k F F) (f : F) (n : ℕ) :
    PowerSeries.constantCoeff (PowerSeries.derivative^[n] (taylor δ f)) = δ^[n] f := by
  rw [iterate_derivative_taylor, constantCoeff_taylor]

end
end Closure.FormalLeaf
