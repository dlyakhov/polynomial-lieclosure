module

public import Closure.PlanarCoordinateSwap
public import Closure.GenericPrimitiveNormalization

@[expose] public section

/-!
# Exact certificates for primitive arbitrary polynomial directions

Two polynomial Bézout identities certify that any common divisor of the
components divides both a nonzero polynomial in `x` and a nonzero polynomial
in `y`. Such a divisor is a nonzero rational constant. This criterion includes
primitive pairs whose generated ideal is not the unit ideal, such as `(x,y)`.
-/

namespace Closure.PlanarPrimitiveCertificate

open Polynomial
open scoped Polynomial.Bivariate
open Closure.PlanarPolynomial

/-- Two cleared-denominator Bézout identities in the two coordinate orientations. -/
structure Evidence where
  ax : BivariateData
  bx : BivariateData
  ay : BivariateData
  byCoeff : BivariateData
  rx : ℚ[X]
  sy : ℚ[X]

/-- All checks use exact executable polynomial arithmetic. -/
def check (v : FieldData) (e : Evidence) : Bool :=
  (!RationalResidueRoot.zeroTest e.rx) &&
    ((!RationalResidueRoot.zeroTest e.sy) &&
      ((zeroAbove 0 (sub (add (mul e.ax v.p) (mul e.bx v.q)) [e.rx])) &&
        zeroAbove 0 (sub (add (mul e.ay v.p) (mul e.byCoeff v.q))
          (swapPolynomial [e.sy]))))

noncomputable section

/-- The executable all-zero row check is equality to the zero bivariate polynomial. -/
theorem zeroAbove_zero_iff (p : BivariateData) :
    zeroAbove 0 p = true ↔ decode p = 0 := by
  rw [zeroAbove_eq_true_iff]
  constructor
  · intro h
    apply Polynomial.ext
    intro j
    simpa only [decode_coeff, Polynomial.coeff_zero] using h j (Nat.zero_le j)
  · intro h j _
    rw [← decode_coeff, h, Polynomial.coeff_zero]

/-- Semantic content of the exact executable test. -/
theorem check_eq_true_iff (v : FieldData) (e : Evidence) :
    check v e = true ↔
      e.rx ≠ 0 ∧ e.sy ≠ 0 ∧
      decode e.ax * decode v.p + decode e.bx * decode v.q = Polynomial.C e.rx ∧
      decode e.ay * decode v.p + decode e.byCoeff * decode v.q =
        Polynomial.Bivariate.swap (Polynomial.C e.sy) := by
  simp [check, zeroAbove_zero_iff, Bool.eq_false_iff, RationalResidueRoot.zeroTest_iff,
    decode, sub_eq_zero]

/-- A polynomial dividing nonzero polynomials in the two separate variables is a unit. -/
theorem isUnit_of_dvd_separate (g : ℚ[X][Y]) (r s : ℚ[X])
    (hr : r ≠ 0) (hs : s ≠ 0)
    (hgr : g ∣ Polynomial.C r)
    (hgs : g ∣ Polynomial.Bivariate.swap (Polynomial.C s)) : IsUnit g := by
  have hrC : (Polynomial.C r : ℚ[X][Y]) ≠ 0 := by simpa using hr
  have hsC : (Polynomial.C s : ℚ[X][Y]) ≠ 0 := by simpa using hs
  have hg0 : g ≠ 0 := ne_zero_of_dvd_ne_zero hrC hgr
  have hdeg : g.natDegree ≤ 0 := by
    simpa using Polynomial.natDegree_le_of_dvd hgr hrC
  have hg : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hdeg
  have hswap : Polynomial.Bivariate.swap g ∣ Polynomial.C s := by
    have h := map_dvd (Polynomial.Bivariate.swap (R := ℚ)).toRingHom hgs
    change Polynomial.Bivariate.swap g ∣
      Polynomial.Bivariate.swap (Polynomial.Bivariate.swap (Polynomial.C s)) at h
    simpa only [Polynomial.Bivariate.swap_swap_apply] using h
  have hdeg' : (g.coeff 0).natDegree ≤ 0 := by
    have hh := Polynomial.natDegree_le_of_dvd hswap hsC
    rw [hg, Polynomial.Bivariate.swap_C,
      Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective] at hh
    simpa using hh
  have hc : g.coeff 0 = Polynomial.C ((g.coeff 0).coeff 0) :=
    Polynomial.eq_C_of_natDegree_le_zero hdeg'
  have hn : (g.coeff 0).coeff 0 ≠ 0 := by
    intro hz
    apply hg0
    rw [hg, hc, hz, map_zero, map_zero]
  rw [hg, hc]
  exact Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hn))

/-- Two separate-variable Bézout identities imply intrinsic relative primeness. -/
theorem isRelPrime_of_identities (p q ax bx ay byCoeff : ℚ[X][Y]) (r s : ℚ[X])
    (hr : r ≠ 0) (hs : s ≠ 0)
    (hx : ax * p + bx * q = Polynomial.C r)
    (hy : ay * p + byCoeff * q = Polynomial.Bivariate.swap (Polynomial.C s)) :
    IsRelPrime p q := by
  intro g hgp hgq
  apply isUnit_of_dvd_separate g r s hr hs
  · rw [← hx]
    exact dvd_add (dvd_mul_of_dvd_right hgp ax) (dvd_mul_of_dvd_right hgq bx)
  · rw [← hy]
    exact dvd_add (dvd_mul_of_dvd_right hgp ay) (dvd_mul_of_dvd_right hgq byCoeff)

/-- The accepted data certify a primitive actual planar vector field. -/
theorem check_sound (v : FieldData) (e : Evidence) (h : check v e = true) :
    Generic.PrimitiveField v.value := by
  obtain ⟨hr, hs, hx, hy⟩ := (check_eq_true_iff v e).mp h
  have hp := isRelPrime_of_identities (decode v.p) (decode v.q)
    (decode e.ax) (decode e.bx) (decode e.ay) (decode e.byCoeff) e.rx e.sy hr hs hx hy
  change IsRelPrime (v.value (MvPolynomial.X 0)) (v.value (MvPolynomial.X 1))
  rw [FieldData.value_x, FieldData.value_y]
  intro g hgp hgq
  let E := Polynomial.Bivariate.equivMvPolynomial ℚ
  have hgp' : E.symm g ∣ decode v.p := by
    have hh := map_dvd E.symm.toRingHom hgp
    change E.symm g ∣ E.symm (E (decode v.p)) at hh
    simpa only [AlgEquiv.symm_apply_apply] using hh
  have hgq' : E.symm g ∣ decode v.q := by
    have hh := map_dvd E.symm.toRingHom hgq
    change E.symm g ∣ E.symm (E (decode v.q)) at hh
    simpa only [AlgEquiv.symm_apply_apply] using hh
  have hu := (hp hgp' hgq').map E.toRingHom
  change IsUnit (E (E.symm g)) at hu
  simpa only [AlgEquiv.apply_symm_apply] using hu

/-- An accepted primitive direction is nonzero. -/
theorem check_nonzero (v : FieldData) (e : Evidence) (h : check v e = true) :
    v.value ≠ 0 := by
  intro hz
  have hp := check_sound v e h
  have hu : IsUnit (0 : Generic.Poly ℚ) := by
    apply hp <;> simp [hz]
  exact not_isUnit_zero hu

end
end Closure.PlanarPrimitiveCertificate
