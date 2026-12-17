module

public import Closure.PlaneChartDegree
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.RingTheory.Derivation.Lie

@[expose] public section

/-!
# Faithful realization of homogeneous charts as polynomial derivations

The chart encoding is identified with actual bivariate polynomial
derivations; the bracket formula is derived from their commutator.
-/

namespace Closure.Plane

open Polynomial

noncomputable section

abbrev PlanePoly := MvPolynomial (Fin 2) ℂ
abbrev PlaneDerivation := Derivation ℂ PlanePoly PlanePoly

def dehom : PlanePoly →ₐ[ℂ] Polynomial ℂ := MvPolynomial.aeval ![X, 1]

@[simp] theorem dehom_C (a : ℂ) : dehom (MvPolynomial.C a) = C a := by
  simp [dehom]

@[simp] theorem dehom_X0 : dehom (MvPolynomial.X 0) = X := by simp [dehom]
@[simp] theorem dehom_X1 : dehom (MvPolynomial.X 1) = 1 := by simp [dehom]

theorem dehom_homogenize (p : Polynomial ℂ) {n : ℕ} (hp : p.natDegree ≤ n) :
    dehom (p.homogenize n) = p :=
  Polynomial.aeval_homogenize_X_one p hp

theorem homogeneous_ext {p q : PlanePoly} {n : ℕ}
    (hp : p.IsHomogeneous n) (hq : q.IsHomogeneous n)
    (he : dehom p = dehom q) : p = q := by
  calc
    p = (dehom p).homogenize n :=
      (Polynomial.homogenize_eq_of_isHomogeneous hp rfl).symm
    _ = (dehom q).homogenize n := by rw [he]
    _ = q := Polynomial.homogenize_eq_of_isHomogeneous hq rfl

theorem dehom_monomial (m : Fin 2 →₀ ℕ) (a : ℂ) :
    dehom (MvPolynomial.monomial m a) = C a * X ^ (m 0) := by
  simp [dehom, MvPolynomial.aeval_monomial, Finsupp.prod_fintype,
    Fin.prod_univ_two]

theorem dehom_natDegree_le {p : PlanePoly} {n : ℕ} (hp : p.IsHomogeneous n) :
    (dehom p).natDegree ≤ n := by
  classical
  rw [p.as_sum]
  simp only [map_sum]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  have hd : m.weight 1 = n := hp (by simpa using hm)
  have hsum : m 0 + m 1 = n := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hd
  rw [dehom_monomial]
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem dehom_pderiv0 (p : PlanePoly) :
    dehom (MvPolynomial.pderiv 0 p) = (dehom p).derivative := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, hp, derivative_mul]
    fin_cases i <;> simp

theorem dehom_pderiv1 {p : PlanePoly} {n : ℕ} (hp : p.IsHomogeneous n) :
    dehom (MvPolynomial.pderiv 1 p) =
      C (n : ℂ) * dehom p - X * (dehom p).derivative := by
  have he := congrArg dehom hp.sum_X_mul_pderiv
  simp only [Fin.sum_univ_two, map_add, map_mul, dehom_X0, dehom_X1,
    one_mul, dehom_pderiv0, nsmul_eq_mul, map_natCast] at he
  have hn : (n : Polynomial ℂ) = C (n : ℂ) := by simp
  rw [hn] at he
  linear_combination he

theorem mkDerivation_apply_two (a b p : PlanePoly) :
    MvPolynomial.mkDerivation ℂ ![a, b] p =
      a * MvPolynomial.pderiv 0 p + b * MvPolynomial.pderiv 1 p := by
  have he : MvPolynomial.mkDerivation ℂ ![a, b] =
      a • MvPolynomial.pderiv 0 + b • MvPolynomial.pderiv 1 := by
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i <;> simp [Derivation.smul_apply]
  rw [he]
  simp [Derivation.smul_apply]

namespace ChartField

/-- Decode an arbitrary nonzero homogeneous polynomial derivation. -/
def fromDerivation (D : PlaneDerivation) (mu : ℕ) (hmu : 0 < mu)
    (hD : D ≠ 0)
    (h0 : (D (MvPolynomial.X 0)).IsHomogeneous (mu + 1))
    (h1 : (D (MvPolynomial.X 1)).IsHomogeneous (mu + 1)) : ChartField where
  mu := mu
  mu_pos := hmu
  p := dehom (D (MvPolynomial.X 0))
  q := dehom (D (MvPolynomial.X 1))
  ne_zero := by
    by_contra hn
    push Not at hn
    apply hD
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i
    · change D (MvPolynomial.X 0) = 0
      exact homogeneous_ext h0 (MvPolynomial.isHomogeneous_zero _ _ _) (by simpa using hn.1)
    · change D (MvPolynomial.X 1) = 0
      exact homogeneous_ext h1 (MvPolynomial.isHomogeneous_zero _ _ _) (by simpa using hn.2)

theorem fromDerivation_polynomial (D : PlaneDerivation) (mu : ℕ) (hmu : 0 < mu)
    (hD : D ≠ 0)
    (h0 : (D (MvPolynomial.X 0)).IsHomogeneous (mu + 1))
    (h1 : (D (MvPolynomial.X 1)).IsHomogeneous (mu + 1)) :
    (fromDerivation D mu hmu hD h0 h1).PolynomialChart :=
  ⟨dehom_natDegree_le h0, dehom_natDegree_le h1⟩

def toDerivation (F : ChartField) : PlaneDerivation :=
  MvPolynomial.mkDerivation ℂ
    ![F.p.homogenize (F.mu + 1), F.q.homogenize (F.mu + 1)]

theorem fromDerivation_toDerivation (D : PlaneDerivation) (mu : ℕ) (hmu : 0 < mu)
    (hD : D ≠ 0)
    (h0 : (D (MvPolynomial.X 0)).IsHomogeneous (mu + 1))
    (h1 : (D (MvPolynomial.X 1)).IsHomogeneous (mu + 1)) :
    (fromDerivation D mu hmu hD h0 h1).toDerivation = D := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i
  · change MvPolynomial.mkDerivation ℂ _ (MvPolynomial.X 0) = _
    rw [MvPolynomial.mkDerivation_X]
    exact Polynomial.homogenize_eq_of_isHomogeneous h0 rfl
  · change MvPolynomial.mkDerivation ℂ _ (MvPolynomial.X 1) = _
    rw [MvPolynomial.mkDerivation_X]
    exact Polynomial.homogenize_eq_of_isHomogeneous h1 rfl

@[simp] theorem toDerivation_X0 (F : ChartField) :
    F.toDerivation (MvPolynomial.X 0) = F.p.homogenize (F.mu + 1) := by
  simp [toDerivation]

@[simp] theorem toDerivation_X1 (F : ChartField) :
    F.toDerivation (MvPolynomial.X 1) = F.q.homogenize (F.mu + 1) := by
  simp [toDerivation]

theorem dehom_toDerivation_X0 (F : ChartField) (hF : F.PolynomialChart) :
    dehom (F.toDerivation (MvPolynomial.X 0)) = F.p := by
  rw [toDerivation_X0, dehom_homogenize _ hF.1]

theorem dehom_toDerivation_X1 (F : ChartField) (hF : F.PolynomialChart) :
    dehom (F.toDerivation (MvPolynomial.X 1)) = F.q := by
  rw [toDerivation_X1, dehom_homogenize _ hF.2]

theorem components_of_toDerivation_eq (F G : ChartField)
    (hF : F.PolynomialChart) (hG : G.PolynomialChart)
    (h : F.toDerivation = G.toDerivation) : F.p = G.p ∧ F.q = G.q := by
  constructor
  · rw [← F.dehom_toDerivation_X0 hF, ← G.dehom_toDerivation_X0 hG, h]
  · rw [← F.dehom_toDerivation_X1 hF, ← G.dehom_toDerivation_X1 hG, h]

theorem toDerivation_ne_zero (F : ChartField) (hF : F.PolynomialChart) :
    F.toDerivation ≠ 0 := by
  intro hz
  have hp : F.p = 0 := by
    rw [← F.dehom_toDerivation_X0 hF, hz]
    simp
  have hq : F.q = 0 := by
    rw [← F.dehom_toDerivation_X1 hF, hz]
    simp
  exact F.ne_zero.elim (fun h => h hp) (fun h => h hq)

theorem toDerivation_apply (F : ChartField) (p : PlanePoly) :
    F.toDerivation p =
      F.p.homogenize (F.mu + 1) * MvPolynomial.pderiv 0 p +
      F.q.homogenize (F.mu + 1) * MvPolynomial.pderiv 1 p :=
  mkDerivation_apply_two _ _ _

theorem dehom_apply (F : ChartField) (hF : F.PolynomialChart)
    (p : PlanePoly) {n : ℕ} (hp : p.IsHomogeneous n) :
    dehom (F.toDerivation p) =
      (F.p - X * F.q) * (dehom p).derivative + C (n : ℂ) * F.q * dehom p := by
  rw [toDerivation_apply]
  simp only [map_add, map_mul, dehom_homogenize _ hF.1,
    dehom_homogenize _ hF.2, dehom_pderiv0, dehom_pderiv1 hp]
  ring

theorem action_isHomogeneous (F : ChartField) {p : PlanePoly} {n : ℕ}
    (hp : p.IsHomogeneous (n + 1)) :
    (F.toDerivation p).IsHomogeneous (F.mu + n + 1) := by
  rw [toDerivation_apply]
  apply MvPolynomial.IsHomogeneous.add
  · have h := (Polynomial.isHomogeneous_homogenize F.p (n := F.mu + 1)).mul
      (hp.pderiv (i := 0))
    convert h using 1
    omega
  · have h := (Polynomial.isHomogeneous_homogenize F.q (n := F.mu + 1)).mul
      (hp.pderiv (i := 1))
    convert h using 1
    omega

theorem dehom_commutator_X0 (F G : ChartField)
    (hF : F.PolynomialChart) (hG : G.PolynomialChart) :
    dehom (⁅F.toDerivation, G.toDerivation⁆ (MvPolynomial.X 0)) =
      bracketP F G := by
  rw [Derivation.commutator_apply, toDerivation_X0, toDerivation_X0, map_sub]
  rw [dehom_apply F hF _ (Polynomial.isHomogeneous_homogenize G.p),
    dehom_apply G hG _ (Polynomial.isHomogeneous_homogenize F.p),
    dehom_homogenize _ hG.1, dehom_homogenize _ hF.1]
  simp only [bracketP, second, Nat.cast_add, Nat.cast_one]
  ring

theorem dehom_commutator_X1 (F G : ChartField)
    (hF : F.PolynomialChart) (hG : G.PolynomialChart) :
    dehom (⁅F.toDerivation, G.toDerivation⁆ (MvPolynomial.X 1)) =
      bracketQ F G := by
  rw [Derivation.commutator_apply, toDerivation_X1, toDerivation_X1, map_sub]
  rw [dehom_apply F hF _ (Polynomial.isHomogeneous_homogenize G.q),
    dehom_apply G hG _ (Polynomial.isHomogeneous_homogenize F.q),
    dehom_homogenize _ hG.2, dehom_homogenize _ hF.2]
  simp only [bracketQ, second, Nat.cast_add, Nat.cast_one, map_add, map_sub, map_one]
  ring

theorem commutator_X_isHomogeneous (F G : ChartField) (i : Fin 2) :
    (⁅F.toDerivation, G.toDerivation⁆ (MvPolynomial.X i)).IsHomogeneous
      (F.mu + G.mu + 1) := by
  fin_cases i
  · change (⁅F.toDerivation, G.toDerivation⁆ (MvPolynomial.X 0)).IsHomogeneous _
    rw [Derivation.commutator_apply, toDerivation_X0, toDerivation_X0]
    have h1 := F.action_isHomogeneous (n := G.mu) (Polynomial.isHomogeneous_homogenize G.p)
    have h2 := G.action_isHomogeneous (n := F.mu) (Polynomial.isHomogeneous_homogenize F.p)
    rw [Nat.add_comm G.mu F.mu] at h2
    exact h1.sub h2
  · change (⁅F.toDerivation, G.toDerivation⁆ (MvPolynomial.X 1)).IsHomogeneous _
    rw [Derivation.commutator_apply, toDerivation_X1, toDerivation_X1]
    have h1 := F.action_isHomogeneous (n := G.mu) (Polynomial.isHomogeneous_homogenize G.q)
    have h2 := G.action_isHomogeneous (n := F.mu) (Polynomial.isHomogeneous_homogenize F.q)
    rw [Nat.add_comm G.mu F.mu] at h2
    exact h1.sub h2

theorem bracket_nonzero_of_commutator_ne_zero (F G : ChartField)
    (hF : F.PolynomialChart) (hG : G.PolynomialChart)
    (h : ⁅F.toDerivation, G.toDerivation⁆ ≠ 0) :
    bracketP F G ≠ 0 ∨ bracketQ F G ≠ 0 := by
  by_contra hn
  push Not at hn
  apply h
  apply MvPolynomial.derivation_ext
  intro i
  have hh := commutator_X_isHomogeneous F G i
  apply homogeneous_ext hh (MvPolynomial.isHomogeneous_zero _ _ _)
  fin_cases i
  · change dehom (⁅F.toDerivation, G.toDerivation⁆ (MvPolynomial.X 0)) = dehom 0
    rw [dehom_commutator_X0 F G hF hG, hn.1]
    simp
  · change dehom (⁅F.toDerivation, G.toDerivation⁆ (MvPolynomial.X 1)) = dehom 0
    rw [dehom_commutator_X1 F G hF hG, hn.2]
    simp

theorem toDerivation_bracket (F G Z : ChartField)
    (hF : F.PolynomialChart) (hG : G.PolynomialChart) (hZ : Z.PolynomialChart)
    (hm : Z.mu = F.mu + G.mu)
    (hp : Z.p = bracketP F G) (hq : Z.q = bracketQ F G) :
    Z.toDerivation = ⁅F.toDerivation, G.toDerivation⁆ := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i
  · change Z.toDerivation (MvPolynomial.X 0) =
      ⁅F.toDerivation, G.toDerivation⁆ (MvPolynomial.X 0)
    apply homogeneous_ext (n := F.mu + G.mu + 1)
    · rw [toDerivation_X0, hm]
      exact Polynomial.isHomogeneous_homogenize _
    · rw [Derivation.commutator_apply, toDerivation_X0, toDerivation_X0]
      have h1 := F.action_isHomogeneous (n := G.mu) (Polynomial.isHomogeneous_homogenize G.p)
      have h2 := G.action_isHomogeneous (n := F.mu) (Polynomial.isHomogeneous_homogenize F.p)
      rw [Nat.add_comm G.mu F.mu] at h2
      exact h1.sub h2
    · rw [dehom_toDerivation_X0 _ hZ, dehom_commutator_X0 _ _ hF hG]
      exact hp
  · change Z.toDerivation (MvPolynomial.X 1) =
      ⁅F.toDerivation, G.toDerivation⁆ (MvPolynomial.X 1)
    apply homogeneous_ext (n := F.mu + G.mu + 1)
    · rw [toDerivation_X1, hm]
      exact Polynomial.isHomogeneous_homogenize _
    · rw [Derivation.commutator_apply, toDerivation_X1, toDerivation_X1]
      have h1 := F.action_isHomogeneous (n := G.mu) (Polynomial.isHomogeneous_homogenize G.q)
      have h2 := G.action_isHomogeneous (n := F.mu) (Polynomial.isHomogeneous_homogenize F.q)
      rw [Nat.add_comm G.mu F.mu] at h2
      exact h1.sub h2
    · rw [dehom_toDerivation_X1 _ hZ, dehom_commutator_X1 _ _ hF hG]
      exact hq

end ChartField
end
end Closure.Plane
