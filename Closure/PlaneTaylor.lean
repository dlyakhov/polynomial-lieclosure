module

public import Closure.PlaneHomogenization

@[expose] public section

/-!
# Taylor components of polynomial plane derivations

The components are extracted from the actual polynomial coefficients.  The
leading-bracket formula below is proved from the coefficient formula for a
product and for a partial derivative.
-/

namespace Closure.Plane

noncomputable section

open MvPolynomial

/-- The homogeneous degree `n` part of a polynomial vector field at the origin. -/
def taylorComponent (n : ℕ) : PlaneDerivation →ₗ[ℂ] PlaneDerivation where
  toFun D := MvPolynomial.mkDerivation ℂ
    (fun i => MvPolynomial.homogeneousComponent n (D (MvPolynomial.X i)))
  map_add' D E := by
    apply MvPolynomial.derivation_ext
    intro i
    simp
  map_smul' c D := by
    apply MvPolynomial.derivation_ext
    intro i
    simp [Derivation.smul_apply]

@[simp] theorem taylorComponent_X (n : ℕ) (D : PlaneDerivation) (i : Fin 2) :
    taylorComponent n D (MvPolynomial.X i) =
      MvPolynomial.homogeneousComponent n (D (MvPolynomial.X i)) := by
  simp [taylorComponent]

theorem taylorComponent_homogeneous (n : ℕ) (D : PlaneDerivation) (i : Fin 2) :
    (taylorComponent n D (MvPolynomial.X i)).IsHomogeneous n := by
  rw [taylorComponent_X]
  exact MvPolynomial.homogeneousComponent_isHomogeneous n _

/-- An explicit nonzero lowest homogeneous term. -/
def HasLeading (D : PlaneDerivation) (d : ℕ) (H : PlaneDerivation) : Prop :=
  (∀ k < d, taylorComponent k D = 0) ∧ taylorComponent d D = H ∧ H ≠ 0

theorem HasLeading.ne_zero {D H : PlaneDerivation} {d : ℕ}
    (h : HasLeading D d H) : D ≠ 0 := by
  intro hz
  apply h.2.2
  rw [← h.2.1, hz, map_zero]

theorem HasLeading.homogeneous {D H : PlaneDerivation} {d : ℕ}
    (h : HasLeading D d H) (i : Fin 2) :
    (H (MvPolynomial.X i)).IsHomogeneous d := by
  rw [← h.2.1]
  exact taylorComponent_homogeneous d D i

theorem taylorComponent_separated (D : PlaneDerivation)
    (h : ∀ n, taylorComponent n D = 0) : D = 0 := by
  apply MvPolynomial.derivation_ext
  intro i
  change D (MvPolynomial.X i) = 0
  apply MvPolynomial.ext
  intro m
  have he := congrArg (fun E : PlaneDerivation => (E (MvPolynomial.X i)).coeff m)
    (h m.degree)
  simpa [MvPolynomial.coeff_homogeneousComponent] using he

theorem exists_taylorComponent_ne_zero {D : PlaneDerivation} (hD : D ≠ 0) :
    ∃ n, taylorComponent n D ≠ 0 := by
  by_contra h
  push Not at h
  exact hD (taylorComponent_separated D h)

theorem exists_hasLeading {D : PlaneDerivation} (hD : D ≠ 0) :
    ∃ n H, HasLeading D n H := by
  classical
  let hex := exists_taylorComponent_ne_zero hD
  refine ⟨Nat.find hex, taylorComponent (Nat.find hex) D, ?_, rfl, Nat.find_spec hex⟩
  intro k hk
  by_contra hz
  exact (Nat.not_le_of_gt hk) (Nat.find_min' hex hz)

/-- Order zero is also assigned to the zero derivation; all nonzero-order uses
below carry the corresponding nonzero hypothesis. -/
def leadingOrder (D : PlaneDerivation) : ℕ := by
  classical
  exact if hD : D = 0 then 0 else Nat.find (exists_taylorComponent_ne_zero hD)

def leadingPart (D : PlaneDerivation) : PlaneDerivation :=
  taylorComponent (leadingOrder D) D

theorem hasLeading_order {D : PlaneDerivation} (hD : D ≠ 0) :
    HasLeading D (leadingOrder D) (leadingPart D) := by
  classical
  unfold leadingPart
  simp only [leadingOrder, dite_eq_right hD]
  refine ⟨?_, rfl, Nat.find_spec (exists_taylorComponent_ne_zero hD)⟩
  intro k hk
  by_contra hz
  exact (Nat.not_le_of_gt hk) (Nat.find_min' (exists_taylorComponent_ne_zero hD) hz)

theorem HasLeading.order_eq {D H : PlaneDerivation} {d : ℕ}
    (h : HasLeading D d H) : leadingOrder D = d := by
  have hmin := hasLeading_order h.ne_zero
  apply Nat.le_antisymm
  · by_contra hgt
    have hz := hmin.1 d (by omega)
    exact h.2.2 (h.2.1.symm.trans hz)
  · by_contra hgt
    have hz := h.1 (leadingOrder D) (by omega)
    exact hmin.2.2 (hmin.2.1.symm.trans hz)

/-- A polynomial has no coefficients below the specified total degree. -/
def PolyVanishesBelow (p : PlanePoly) (a : ℕ) : Prop :=
  ∀ k < a, MvPolynomial.homogeneousComponent k p = 0

theorem PolyVanishesBelow.coeff {p : PlanePoly} {a : ℕ}
    (h : PolyVanishesBelow p a) (m : Fin 2 →₀ ℕ) (hm : m.degree < a) :
    p.coeff m = 0 := by
  have he := congrArg (fun q : PlanePoly => q.coeff m) (h m.degree hm)
  simpa [MvPolynomial.coeff_homogeneousComponent] using he

theorem HasLeading.coefficients_below {D H : PlaneDerivation} {a : ℕ}
    (h : HasLeading D a H) (i : Fin 2) : PolyVanishesBelow (D (MvPolynomial.X i)) a := by
  intro n hn
  have he := congrArg (fun E : PlaneDerivation => E (MvPolynomial.X i)) (h.1 n hn)
  simpa using he

theorem homogeneousComponent_pderiv (n : ℕ) (i : Fin 2) (p : PlanePoly) :
    MvPolynomial.homogeneousComponent n (MvPolynomial.pderiv i p) =
      MvPolynomial.pderiv i (MvPolynomial.homogeneousComponent (n+1) p) := by
  classical
  apply MvPolynomial.ext
  intro m
  simp only [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_pderiv,
    map_add, Finsupp.degree_single, Nat.add_right_cancel_iff]
  split_ifs <;> simp_all

theorem PolyVanishesBelow.pderiv {p : PlanePoly} {b : ℕ}
    (h : PolyVanishesBelow p b) (i : Fin 2) :
    PolyVanishesBelow (MvPolynomial.pderiv i p) (b-1) := by
  intro n hn
  rw [homogeneousComponent_pderiv, h (n+1) (by omega), map_zero]

theorem homogeneousComponent_mul_low {p q : PlanePoly} {a b n : ℕ}
    (hp : PolyVanishesBelow p a) (hq : PolyVanishesBelow q b) (hn : n ≤ a+b) :
    MvPolynomial.homogeneousComponent n (p*q) =
      MvPolynomial.homogeneousComponent n
        (MvPolynomial.homogeneousComponent a p * MvPolynomial.homogeneousComponent b q) := by
  classical
  apply MvPolynomial.ext
  intro m
  simp only [MvPolynomial.coeff_homogeneousComponent]
  by_cases hm : m.degree = n
  · simp only [hm, ↓reduceIte, MvPolynomial.coeff_mul]
    apply Finset.sum_congr rfl
    intro uv huv
    have huv' : uv.1 + uv.2 = m := Finset.mem_antidiagonal.mp huv
    have hdeg : uv.1.degree + uv.2.degree = n := by
      rw [← map_add, huv', hm]
    by_cases hu : uv.1.degree < a
    · rw [hp.coeff _ hu]
      simp [MvPolynomial.coeff_homogeneousComponent, ne_of_lt hu]
    by_cases hv : uv.2.degree < b
    · rw [hq.coeff _ hv]
      simp [MvPolynomial.coeff_homogeneousComponent, ne_of_lt hv]
    have hue : uv.1.degree = a := by omega
    have hve : uv.2.degree = b := by omega
    simp [MvPolynomial.coeff_homogeneousComponent, hue, hve]
  · simp [hm]

theorem derivation_apply_two (D : PlaneDerivation) (p : PlanePoly) :
    D p = D (MvPolynomial.X 0) * MvPolynomial.pderiv 0 p +
      D (MvPolynomial.X 1) * MvPolynomial.pderiv 1 p := by
  have he : D = MvPolynomial.mkDerivation ℂ
      ![D (MvPolynomial.X 0), D (MvPolynomial.X 1)] := by
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i <;> simp
  calc
    D p = (MvPolynomial.mkDerivation ℂ
      ![D (MvPolynomial.X 0), D (MvPolynomial.X 1)]) p := congrArg (fun E => E p) he
    _ = _ := mkDerivation_apply_two _ _ _

theorem homogeneousComponent_action_low {D A : PlaneDerivation} {a b k : ℕ}
    {p q : PlanePoly} (hD : HasLeading D a A) (hp : PolyVanishesBelow p b)
    (hq : MvPolynomial.homogeneousComponent b p = q)
    (hb : 1 ≤ b) (hk : k ≤ a+b-1) :
    MvPolynomial.homogeneousComponent k (D p) =
      MvPolynomial.homogeneousComponent k (A q) := by
  have hsucc : b-1+1 = b := by omega
  have he (i : Fin 2) :
      MvPolynomial.homogeneousComponent k
        (D (MvPolynomial.X i) * MvPolynomial.pderiv i p) =
      MvPolynomial.homogeneousComponent k
        (A (MvPolynomial.X i) * MvPolynomial.pderiv i q) := by
    rw [homogeneousComponent_mul_low (hD.coefficients_below i) (hp.pderiv i) (by omega),
      homogeneousComponent_pderiv, hsucc, hq, ← taylorComponent_X, hD.2.1]
  rw [derivation_apply_two D p, derivation_apply_two A q, map_add, map_add, he 0, he 1]

theorem taylorComponent_bracket_low {D E A B : PlaneDerivation} {a b k : ℕ}
    (hD : HasLeading D a A) (hE : HasLeading E b B)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : k ≤ a+b-1) :
    taylorComponent k ⁅D,E⁆ = taylorComponent k ⁅A,B⁆ := by
  apply MvPolynomial.derivation_ext
  intro i
  simp only [taylorComponent_X, Derivation.commutator_apply, map_sub]
  have hB : MvPolynomial.homogeneousComponent b (E (MvPolynomial.X i)) =
      B (MvPolynomial.X i) := by rw [← taylorComponent_X, hE.2.1]
  have hA : MvPolynomial.homogeneousComponent a (D (MvPolynomial.X i)) =
      A (MvPolynomial.X i) := by rw [← taylorComponent_X, hD.2.1]
  rw [homogeneousComponent_action_low hD (hE.coefficients_below i) hB hb hk,
    homogeneousComponent_action_low hE (hD.coefficients_below i) hA ha (by omega)]

theorem homogeneous_bracket_coefficients {A B : PlaneDerivation} {a b : ℕ}
    (hA : ∀ i : Fin 2, (A (MvPolynomial.X i)).IsHomogeneous a)
    (hB : ∀ i : Fin 2, (B (MvPolynomial.X i)).IsHomogeneous b)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (i : Fin 2) :
    (⁅A,B⁆ (MvPolynomial.X i)).IsHomogeneous (a+b-1) := by
  rw [Derivation.commutator_apply, derivation_apply_two A (B (MvPolynomial.X i)),
    derivation_apply_two B (A (MvPolynomial.X i))]
  apply MvPolynomial.IsHomogeneous.sub
  · have he : a+(b-1) = a+b-1 := by omega
    rw [← he]
    exact ((hA 0).mul ((hB i).pderiv (i := 0))).add
      ((hA 1).mul ((hB i).pderiv (i := 1)))
  · have he : b+(a-1) = a+b-1 := by omega
    rw [← he]
    exact ((hB 0).mul ((hA i).pderiv (i := 0))).add
      ((hB 1).mul ((hA i).pderiv (i := 1)))

/-- Nonzero lowest brackets are the actual lowest terms of the commutator. -/
theorem leading_bracket {D E A B : PlaneDerivation} {a b : ℕ}
    (hD : HasLeading D a A) (hE : HasLeading E b B)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hbr : ⁅A,B⁆ ≠ 0) :
    HasLeading ⁅D,E⁆ (a+b-1) ⁅A,B⁆ := by
  have hh := homogeneous_bracket_coefficients hD.homogeneous hE.homogeneous ha hb
  refine ⟨?_, ?_, hbr⟩
  · intro k hk
    rw [taylorComponent_bracket_low hD hE ha hb (Nat.le_of_lt hk)]
    apply MvPolynomial.derivation_ext
    intro i
    simp only [taylorComponent_X]
    change MvPolynomial.homogeneousComponent k (⁅A,B⁆ (MvPolynomial.X i)) = 0
    rw [MvPolynomial.homogeneousComponent_of_mem (hh i), ite_eq_right (ne_of_lt hk)]
  · rw [taylorComponent_bracket_low hD hE ha hb le_rfl]
    apply MvPolynomial.derivation_ext
    intro i
    rw [taylorComponent_X, MvPolynomial.homogeneousComponent_eq_self (hh i)]

end
end Closure.Plane
