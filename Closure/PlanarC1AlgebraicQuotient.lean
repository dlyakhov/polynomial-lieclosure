module

public import Closure.PlanarC1AlgebraicArithmetic
public import Closure.ExecutablePolynomial
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

/-!
# Finite polynomial identities for C1 at algebraic directions

The verifier never asks for an irreducibility proof. Bezout identities
certify nonvanishing at every root of the supplied defining polynomial;
a homogenized integer annihilator certifies absence of every resonance.
Minimal polynomials occur only in the completeness proof.
-/
namespace Closure.PlanarC1AlgebraicQuotient
open Polynomial
open Closure.PlanarC1AlgebraicArithmetic
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option Elab.async false

abbrev QP := Polynomial ℚ

structure BezoutData where
  left : QP
  right : QP

def eqCheck (f g : QP) : Bool := RationalResidueRoot.zeroTest (ExecutablePolynomial.sub f g)

@[simp] theorem eqCheck_iff (f g : QP) : eqCheck f g = true ↔ f = g := by
  simp only [eqCheck,RationalResidueRoot.zeroTest_iff,ExecutablePolynomial.sub_eq,sub_eq_zero]

def BezoutData.check (v : BezoutData) (f g : QP) : Bool :=
  eqCheck (ExecutablePolynomial.add (ExecutablePolynomial.mul v.left f)
    (ExecutablePolynomial.mul v.right g)) ExecutablePolynomial.one

@[simp] theorem BezoutData.check_iff (v : BezoutData) (f g : QP) :
    v.check f g = true ↔ v.left * f + v.right * g = 1 := by
  simp [BezoutData.check]

theorem BezoutData.nonzero_at_root (v : BezoutData) (f g : QP)
    (hc : v.check f g = true) (z : ℂ) (hz : aeval z f = 0) :
    aeval z g ≠ 0 := by
  intro hg
  have he : v.left * f + v.right * g = 1 := v.check_iff f g |>.mp hc
  have hh := congrArg (aeval z) he
  simp [hz,hg] at hh

theorem exists_bezout_minpoly (z : ℂ) (hz : IsAlgebraic ℚ z)
    (g : QP) (hg : aeval z g ≠ 0) :
    ∃ v : BezoutData, v.check (minpoly ℚ z) g = true := by
  have hc : IsCoprime (minpoly ℚ z) g :=
    (minpoly.irreducible hz.isIntegral).coprime_iff_not_dvd.mpr
      (fun hd => hg (minpoly.dvd_iff.mp hd))
  obtain ⟨a,b,h⟩ := hc
  exact ⟨⟨a,b⟩,by simpa using h⟩

/-- Clearing denominators without division in a quotient algebra. -/
noncomputable def homogenized (p : Polynomial ℤ) (k l : QP) : QP :=
  MvPolynomial.eval₂ (Int.castRingHom QP) ![k,l] (p.homogenize p.natDegree)

def homogeneousSum (p : Polynomial ℤ) (k l : QP) (degree : ℕ) : ℕ → QP
  | 0 => ExecutablePolynomial.zero
  | n+1 => ExecutablePolynomial.add (homogeneousSum p k l degree n)
      (ExecutablePolynomial.mul (ExecutablePolynomial.monomial 0 (p.coeff n : ℚ))
        (ExecutablePolynomial.mul (ExecutablePolynomial.pow k n)
          (ExecutablePolynomial.pow l (degree-n))))

def homogenizedCompute (p : Polynomial ℤ) (k l : QP) : QP :=
  homogeneousSum p k l p.natDegree (p.natDegree+1)

theorem homogeneousSum_eq (p : Polynomial ℤ) (k l : QP) (d n : ℕ) :
    homogeneousSum p k l d n = ∑ i ∈ Finset.range n,
      Polynomial.C (p.coeff i : ℚ) * (k^i*l^(d-i)) := by
  induction n with
  | zero => simp [homogeneousSum]
  | succ n ih => simp [homogeneousSum,ih,Finset.sum_range_succ,Polynomial.monomial_zero_left]

@[simp] theorem homogenizedCompute_eq (p : Polynomial ℤ) (k l : QP) :
    homogenizedCompute p k l = homogenized p k l := by
  rw [homogenizedCompute,homogeneousSum_eq]
  simp only [homogenized,Polynomial.homogenize,MvPolynomial.eval₂_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  simp [MvPolynomial.eval₂_monomial,Finsupp.update_eq_add_single,
    map_intCast]

theorem aeval_homogenized (p : Polynomial ℤ) (k l : QP) (z : ℂ)
    (hl : aeval z l ≠ 0) :
    aeval z (homogenized p k l) =
      aeval (aeval z k / aeval z l) p * (aeval z l) ^ p.natDegree := by
  have hm : (aeval z).toRingHom.comp (Int.castRingHom QP) = Int.castRingHom ℂ := by
    ext n
    simp
  have hv : (fun i => aeval z (![k,l] i)) = ![aeval z k,aeval z l] := by
    funext i
    fin_cases i <;> rfl
  unfold homogenized
  refine (MvPolynomial.eval₂_comp_left (aeval z).toRingHom
    (Int.castRingHom QP) ![k,l] (p.homogenize p.natDegree)).trans ?_
  change MvPolynomial.eval₂ ((aeval z).toRingHom.comp (Int.castRingHom QP))
    (fun i => aeval z (![k,l] i)) (p.homogenize p.natDegree) = _
  rw [hm,hv,MvPolynomial.eval₂_eq_eval_map, ← Polynomial.homogenize_map]
  rw [Polynomial.eval_homogenize Polynomial.natDegree_map_le _ (by simpa using hl)]
  simp [Polynomial.eval_map, Polynomial.aeval_def, algebraMap_int_eq]

inductive ResonanceData where
  | zero (lambdaQuotient : QP) (kappaBezout : BezoutData)
  | nonzero (lambdaBezout : BezoutData) (annihilator : Polynomial ℤ)
      (annihilatorQuotient : QP)

def ResonanceData.check : ResonanceData → QP → QP → QP → Bool
  | .zero q b, f, k, l => eqCheck l (ExecutablePolynomial.mul f q) && b.check f k
  | .nonzero b p q, f, k, l =>
      b.check f l && integerResonanceCheck p &&
        eqCheck (homogenizedCompute p k l) (ExecutablePolynomial.mul f q)

/-- Every accepting finite certificate excludes all natural resonances
at any root of its defining polynomial. -/
theorem ResonanceData.sound (v : ResonanceData) (f k l : QP)
    (hc : v.check f k l = true) (z : ℂ) (hz : aeval z f = 0) :
    ∀ j : ℕ, aeval z k + (j : ℂ) * aeval z l ≠ 0 := by
  cases v with
  | zero q b =>
      simp only [ResonanceData.check, Bool.and_eq_true, eqCheck_iff,
        ExecutablePolynomial.mul_eq] at hc
      have hl : aeval z l = 0 := by rw [hc.1, map_mul, hz, zero_mul]
      intro j
      simpa only [hl, mul_zero, add_zero] using b.nonzero_at_root f k hc.2 z hz
  | nonzero b p q =>
      simp only [ResonanceData.check, Bool.and_eq_true, eqCheck_iff,
        ExecutablePolynomial.mul_eq,homogenizedCompute_eq] at hc
      have hl := b.nonzero_at_root f l hc.1.1 z hz
      have he : aeval (aeval z k / aeval z l) p = 0 := by
        have hh := congrArg (aeval z) hc.2
        rw [aeval_homogenized p k l z hl, map_mul, hz, zero_mul] at hh
        exact (mul_eq_zero.mp hh).resolve_right (pow_ne_zero _ hl)
      exact nonresonant_of_annihilator _ _ hl p he hc.1.2

/-- Completeness of the finite arithmetic format at an algebraic point.
There is no infinite nonresonance proof stored inside the data. -/
theorem exists_resonance_data (z : ℂ) (hz : IsAlgebraic ℚ z) (k l : QP)
    (hn : ∀ j : ℕ, aeval z k + (j : ℂ) * aeval z l ≠ 0) :
    ∃ v : ResonanceData, v.check (minpoly ℚ z) k l = true := by
  classical
  by_cases hl : aeval z l = 0
  · obtain ⟨q,hq⟩ := minpoly.dvd ℚ z hl
    have hk : aeval z k ≠ 0 := by simpa using hn 0
    obtain ⟨b,hb⟩ := exists_bezout_minpoly z hz k hk
    exact ⟨.zero q b,by simp [ResonanceData.check,hq,hb]⟩
  · have hratio : IsAlgebraic ℚ (aeval z k / aeval z l) :=
      by
        have ha (p : QP) : IsAlgebraic ℚ (aeval z p) := by
          induction p using Polynomial.induction_on' with
          | add p q hp hq => simpa using hp.add hq
          | monomial n a =>
              simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) a).mul (hz.pow n)
        simpa only [div_eq_mul_inv] using (ha k).mul (ha l).inv
    obtain ⟨p,hp,hpc⟩ := (nonresonance_iff_finite_certificate _ _ hl hratio).mp hn
    have hhom : aeval z (homogenized p k l) = 0 := by
      rw [aeval_homogenized p k l z hl,hp,zero_mul]
    obtain ⟨q,hq⟩ := minpoly.dvd ℚ z hhom
    obtain ⟨b,hb⟩ := exists_bezout_minpoly z hz l hl
    exact ⟨.nonzero b p q,by simp [ResonanceData.check,hpc,hq,hb]⟩

end Closure.PlanarC1AlgebraicQuotient
