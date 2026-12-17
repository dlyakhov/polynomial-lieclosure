module

public import Closure.PlanarPrimitiveCertificate
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.LinearAlgebra.Matrix.Nonsingular

@[expose] public section

/-!
# Completeness of the two-coordinate primitive certificates

The mathematical resultant is used only to prove that finite certificate data
exist. Runtime verification uses the executable arithmetic of
`PlanarPrimitiveCertificate.check`; no resultant implementation is trusted.
-/

namespace Closure.PlanarPrimitiveCertificate

open Polynomial
open scoped Polynomial.Bivariate
open Closure.PlanarPolynomial

noncomputable section

set_option maxHeartbeats 1200000

/-- Relative primeness makes the degree-bounded Sylvester map injective. -/
theorem sylvesterMap_ker_eq_bot_of_isRelPrime
    (f g : ℚ[X][Y]) (hf : f ≠ 0) (hfg : IsRelPrime f g) :
    (Polynomial.sylvesterMap f g le_rfl le_rfl).ker = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨p, q⟩ hz
  have he : f * (q : ℚ[X][Y]) + g * (p : ℚ[X][Y]) = 0 :=
    congrArg Subtype.val hz
  have hdiv : f ∣ (p : ℚ[X][Y]) := by
    apply hfg.dvd_of_dvd_mul_left
    refine ⟨-(q : ℚ[X][Y]), ?_⟩
    linear_combination he
  have hp : (p : ℚ[X][Y]) = 0 := by
    apply Polynomial.eq_zero_of_dvd_of_degree_lt hdiv
    rw [Polynomial.degree_eq_natDegree hf]
    exact Polynomial.mem_degreeLT.mp p.property
  have hq : (q : ℚ[X][Y]) = 0 := by
    have hmul : f * (q : ℚ[X][Y]) = 0 := by simpa [hp] using he
    exact (mul_eq_zero.mp hmul).resolve_left hf
  exact Prod.ext (Subtype.ext hp) (Subtype.ext hq)

/-- A relatively prime pair with first component nonzero has nonzero resultant. -/
theorem resultant_ne_zero_of_isRelPrime
    (f g : ℚ[X][Y]) (hf : f ≠ 0) (hfg : IsRelPrime f g) :
    Polynomial.resultant f g ≠ 0 := by
  let b₁ := ((Polynomial.degreeLT.basis ℚ[X] f.natDegree).prod
    (Polynomial.degreeLT.basis ℚ[X] g.natDegree)).reindex finSumFinEquiv
  let b₂ := Polynomial.degreeLT.basis ℚ[X] (f.natDegree + g.natDegree)
  let S := Polynomial.sylvesterMap f g le_rfl le_rfl
  have hS : S.ker = ⊥ := sylvesterMap_ker_eq_bot_of_isRelPrime f g hf hfg
  have hli := (b₁.linearIndependent.map' S hS).map'
    b₂.equivFun.toLinearMap (LinearMap.ker_eq_bot.mpr b₂.equivFun.injective)
  have hcol : LinearIndependent ℚ[X] (LinearMap.toMatrix b₁ b₂ S).col := by
    convert hli using 1
    funext j i
    change LinearMap.toMatrix b₁ b₂ S i j = b₂.equivFun (S (b₁ j)) i
    rw [LinearMap.toMatrix_apply, Module.Basis.equivFun_apply]
  have hdet := Matrix.nonsingular_iff_det_ne_zero.mp
    (Matrix.Nonsingular.of_linearIndependent_col hcol)
  simpa only [S, b₁, b₂, Polynomial.toMatrix_sylvesterMap', Polynomial.resultant] using hdet

/-- Relative primeness yields a nonzero polynomial in `x` in the component ideal. -/
theorem exists_identity_in_x (f g : ℚ[X][Y]) (hfg : IsRelPrime f g) :
    ∃ a b : ℚ[X][Y], ∃ r : ℚ[X], r ≠ 0 ∧ a * f + b * g = Polynomial.C r := by
  by_cases hf : f = 0
  · have hgunit : IsUnit g := isRelPrime_zero_left.mp (by simpa [hf] using hfg)
    have hg : g = Polynomial.C (g.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hgunit)
    refine ⟨0, 1, g.coeff 0, ?_, ?_⟩
    · intro hz
      exact hgunit.ne_zero (by rw [hg, hz, map_zero])
    · simpa using hg
  · by_cases hdeg : f.natDegree = 0
    · have hfc : f = Polynomial.C (f.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hdeg
      refine ⟨1, 0, f.coeff 0, ?_, ?_⟩
      · intro hz
        exact hf (by rw [hfc, hz, map_zero])
      · simpa using hfc
    · obtain ⟨a, b, _, _, hab⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
        f g le_rfl le_rfl (Or.inl hdeg)
      exact ⟨a, b, Polynomial.resultant f g,
        resultant_ne_zero_of_isRelPrime f g hf hfg, by simpa [mul_comm] using hab⟩

/-- Swapping the two polynomial variables preserves relative primeness. -/
theorem isRelPrime_swap (f g : ℚ[X][Y]) (hfg : IsRelPrime f g) :
    IsRelPrime (Polynomial.Bivariate.swap f) (Polynomial.Bivariate.swap g) := by
  apply IsRelPrime.of_map (Polynomial.Bivariate.swap (R := ℚ))
  simpa only [Polynomial.Bivariate.swap_swap_apply] using hfg

/-- Intrinsic primitivity agrees with relative primeness of the decoded components. -/
theorem isRelPrime_decode_of_primitive (v : FieldData)
    (h : Generic.PrimitiveField v.value) : IsRelPrime (decode v.p) (decode v.q) := by
  change IsRelPrime (v.value (MvPolynomial.X 0)) (v.value (MvPolynomial.X 1)) at h
  rw [FieldData.value_x, FieldData.value_y] at h
  exact IsRelPrime.of_map (Polynomial.Bivariate.equivMvPolynomial ℚ) h

/-- Every primitive rational bivariate pair has finite executable certificate data. -/
theorem check_complete (v : FieldData) (h : Generic.PrimitiveField v.value) :
    ∃ e : Evidence, check v e = true := by
  have hfg := isRelPrime_decode_of_primitive v h
  obtain ⟨ax, bx, r, hr, hx⟩ := exists_identity_in_x (decode v.p) (decode v.q) hfg
  obtain ⟨a, b, s, hs, hy⟩ := exists_identity_in_x
    (Polynomial.Bivariate.swap (decode v.p)) (Polynomial.Bivariate.swap (decode v.q))
    (isRelPrime_swap _ _ hfg)
  have hy' := congrArg (Polynomial.Bivariate.swap (R := ℚ)) hy
  simp only [map_add, map_mul, Polynomial.Bivariate.swap_swap_apply] at hy'
  obtain ⟨axd, hax⟩ := decode_surjective ax
  obtain ⟨bxd, hbx⟩ := decode_surjective bx
  obtain ⟨ayd, hay⟩ := decode_surjective (Polynomial.Bivariate.swap a)
  obtain ⟨byd, hby⟩ := decode_surjective (Polynomial.Bivariate.swap b)
  let e : Evidence := ⟨axd, bxd, ayd, byd, r, s⟩
  refine ⟨e, (check_eq_true_iff v e).mpr ⟨hr, hs, ?_, ?_⟩⟩
  · simpa only [e, hax, hbx] using hx
  · simpa only [e, hay, hby] using hy'

/-- The executable certificates characterize intrinsic primitivity exactly. -/
theorem primitive_iff_exists_certificate (v : FieldData) :
    Generic.PrimitiveField v.value ↔ ∃ e : Evidence, check v e = true :=
  ⟨check_complete v, fun ⟨e, he⟩ => check_sound v e he⟩

end
end Closure.PlanarPrimitiveCertificate
