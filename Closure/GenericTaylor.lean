module

public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Tactic

@[expose] public section

/-!
# Taylor pieces over a general coefficient ring

The associated graded pieces are concrete submodules of homogeneous polynomial
derivations, defined as images of actual filtered pieces under coefficient
extraction.  All bracket laws below are derived from polynomial coefficients.
-/

namespace Closure.Generic

noncomputable section

abbrev Poly (K : Type*) [CommRing K] := MvPolynomial (Fin 2) K
abbrev PolyDer (K : Type*) [CommRing K] := Derivation K (Poly K) (Poly K)

variable {K : Type*} [CommRing K]

def component (n : ℕ) : PolyDer K →ₗ[K] PolyDer K where
  toFun D := MvPolynomial.mkDerivation K
    (fun i => MvPolynomial.homogeneousComponent n (D (MvPolynomial.X i)))
  map_add' D E := by
    apply MvPolynomial.derivation_ext
    intro i
    simp
  map_smul' c D := by
    apply MvPolynomial.derivation_ext
    intro i
    simp [Derivation.smul_apply]

@[simp] theorem component_X (n : ℕ) (D : PolyDer K) (i : Fin 2) :
    component n D (MvPolynomial.X i) =
      MvPolynomial.homogeneousComponent n (D (MvPolynomial.X i)) := by
  simp [component]

def Homogeneous (D : PolyDer K) (d : ℕ) : Prop :=
  ∀ i : Fin 2, (D (MvPolynomial.X i)).IsHomogeneous d

theorem component_homogeneous (n : ℕ) (D : PolyDer K) : Homogeneous (component n D) n := by
  intro i
  rw [component_X]
  exact MvPolynomial.homogeneousComponent_isHomogeneous n _

def VanishesBelow (D : PolyDer K) (d : ℕ) : Prop :=
  ∀ n < d, component n D = 0

theorem component_separated (D : PolyDer K) (h : ∀ n, component n D = 0) : D = 0 := by
  apply MvPolynomial.derivation_ext
  intro i
  change D (MvPolynomial.X i) = 0
  apply MvPolynomial.ext
  intro m
  have he := congrArg (fun E : PolyDer K => (E (MvPolynomial.X i)).coeff m) (h m.degree)
  simpa [MvPolynomial.coeff_homogeneousComponent] using he

theorem component_eq_self {D : PolyDer K} {d : ℕ} (h : Homogeneous D d) :
    component d D = D := by
  apply MvPolynomial.derivation_ext
  intro i
  rw [component_X, MvPolynomial.homogeneousComponent_eq_self (h i)]

theorem component_eq_zero_of_homogeneous {D : PolyDer K} {d n : ℕ}
    (h : Homogeneous D d) (hn : n ≠ d) : component n D = 0 := by
  apply MvPolynomial.derivation_ext
  intro i
  change component n D (MvPolynomial.X i) = 0
  rw [component_X, MvPolynomial.homogeneousComponent_of_mem (h i), ite_eq_right hn]

theorem Homogeneous.vanishesBelow {D : PolyDer K} {d : ℕ} (h : Homogeneous D d) :
    VanishesBelow D d := by
  intro n hn
  exact component_eq_zero_of_homogeneous h (ne_of_lt hn)

def vanishingSubmodule (d : ℕ) : Submodule K (PolyDer K) where
  carrier := {D | VanishesBelow D d}
  zero_mem' := by intro n hn; exact map_zero _
  add_mem' hD hE := by intro n hn; simp only [map_add, hD n hn, hE n hn, add_zero]
  smul_mem' c D hD := by intro n hn; simp only [map_smul, hD n hn, smul_zero]

@[simp] theorem mem_vanishingSubmodule (D : PolyDer K) (d : ℕ) :
    D ∈ vanishingSubmodule d ↔ VanishesBelow D d := Iff.rfl

def jetPiece (A : LieSubalgebra K (PolyDer K)) (d : ℕ) : Submodule K (PolyDer K) :=
  (A.toSubmodule ⊓ vanishingSubmodule d).map (component d)

theorem mem_jetPiece (A : LieSubalgebra K (PolyDer K)) (d : ℕ) (H : PolyDer K) :
    H ∈ jetPiece A d ↔ ∃ D : PolyDer K, D ∈ A ∧ VanishesBelow D d ∧ component d D = H := by
  simp only [jetPiece, Submodule.mem_map, Submodule.mem_inf, mem_vanishingSubmodule,
    LieSubalgebra.mem_toSubmodule]
  tauto

theorem jetPiece_homogeneous (A : LieSubalgebra K (PolyDer K)) {d : ℕ} {H : PolyDer K}
    (hH : H ∈ jetPiece A d) : Homogeneous H d := by
  obtain ⟨D, _, _, rfl⟩ := (mem_jetPiece A d H).mp hH
  exact component_homogeneous d D

def PolyVanishesBelow (p : Poly K) (a : ℕ) : Prop :=
  ∀ k < a, MvPolynomial.homogeneousComponent k p = 0

theorem PolyVanishesBelow.coeff {p : Poly K} {a : ℕ}
    (h : PolyVanishesBelow p a) (m : Fin 2 →₀ ℕ) (hm : m.degree < a) : p.coeff m = 0 := by
  have he := congrArg (fun q : Poly K => q.coeff m) (h m.degree hm)
  simpa [MvPolynomial.coeff_homogeneousComponent] using he

theorem VanishesBelow.coefficients {D : PolyDer K} {a : ℕ}
    (h : VanishesBelow D a) (i : Fin 2) : PolyVanishesBelow (D (MvPolynomial.X i)) a := by
  intro n hn
  have he := congrArg (fun E : PolyDer K => E (MvPolynomial.X i)) (h n hn)
  simpa using he

theorem homogeneousComponent_pderiv (n : ℕ) (i : Fin 2) (p : Poly K) :
    MvPolynomial.homogeneousComponent n (MvPolynomial.pderiv i p) =
      MvPolynomial.pderiv i (MvPolynomial.homogeneousComponent (n+1) p) := by
  classical
  apply MvPolynomial.ext
  intro m
  simp only [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_pderiv,
    map_add, Finsupp.degree_single, Nat.add_right_cancel_iff]
  split_ifs <;> simp_all

theorem PolyVanishesBelow.pderiv {p : Poly K} {b : ℕ}
    (h : PolyVanishesBelow p b) (i : Fin 2) :
    PolyVanishesBelow (MvPolynomial.pderiv i p) (b-1) := by
  intro n hn
  rw [homogeneousComponent_pderiv, h (n+1) (by omega), map_zero]

theorem homogeneousComponent_mul_low {p q : Poly K} {a b n : ℕ}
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
    have hdeg : uv.1.degree + uv.2.degree = n := by rw [← map_add, huv', hm]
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

theorem derivation_apply_two (D : PolyDer K) (p : Poly K) :
    D p = D (MvPolynomial.X 0) * MvPolynomial.pderiv 0 p +
      D (MvPolynomial.X 1) * MvPolynomial.pderiv 1 p := by
  have he : D = D (MvPolynomial.X 0) • MvPolynomial.pderiv 0 +
      D (MvPolynomial.X 1) • MvPolynomial.pderiv 1 := by
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i <;> simp [Derivation.smul_apply]
  rw [he]
  simp [Derivation.smul_apply]

theorem homogeneousComponent_action_low {D : PolyDer K} {a b k : ℕ}
    {p : Poly K} (hD : VanishesBelow D a) (hp : PolyVanishesBelow p b)
    (hb : 1 ≤ b) (hk : k ≤ a+b-1) :
    MvPolynomial.homogeneousComponent k (D p) =
      MvPolynomial.homogeneousComponent k ((component a D) (MvPolynomial.homogeneousComponent b p)) := by
  have hsucc : b-1+1 = b := by omega
  have he (i : Fin 2) :
      MvPolynomial.homogeneousComponent k
        (D (MvPolynomial.X i) * MvPolynomial.pderiv i p) =
      MvPolynomial.homogeneousComponent k
        (component a D (MvPolynomial.X i) *
          MvPolynomial.pderiv i (MvPolynomial.homogeneousComponent b p)) := by
    rw [homogeneousComponent_mul_low (hD.coefficients i) (hp.pderiv i) (by omega),
      homogeneousComponent_pderiv, hsucc, component_X]
  rw [derivation_apply_two D p, derivation_apply_two (component a D), map_add, map_add, he 0, he 1]

theorem component_bracket_low {D E : PolyDer K} {a b k : ℕ}
    (hD : VanishesBelow D a) (hE : VanishesBelow E b)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : k ≤ a+b-1) :
    component k ⁅D,E⁆ = component k ⁅component a D,component b E⁆ := by
  apply MvPolynomial.derivation_ext
  intro i
  simp only [component_X, Derivation.commutator_apply, map_sub]
  rw [homogeneousComponent_action_low hD (hE.coefficients i) hb hk,
    homogeneousComponent_action_low hE (hD.coefficients i) ha (by omega)]

theorem homogeneous_bracket {D E : PolyDer K} {a b : ℕ}
    (hD : Homogeneous D a) (hE : Homogeneous E b)
    (ha : 1 ≤ a) (hb : 1 ≤ b) : Homogeneous ⁅D,E⁆ (a+b-1) := by
  intro i
  rw [Derivation.commutator_apply, derivation_apply_two D (E (MvPolynomial.X i)),
    derivation_apply_two E (D (MvPolynomial.X i))]
  apply MvPolynomial.IsHomogeneous.sub
  · have he : a+(b-1) = a+b-1 := by omega
    rw [← he]
    exact ((hD 0).mul ((hE i).pderiv (i := 0))).add
      ((hD 1).mul ((hE i).pderiv (i := 1)))
  · have he : b+(a-1) = a+b-1 := by omega
    rw [← he]
    exact ((hE 0).mul ((hD i).pderiv (i := 0))).add
      ((hE 1).mul ((hD i).pderiv (i := 1)))

theorem vanishesBelow_bracket {D E : PolyDer K} {a b : ℕ}
    (hD : VanishesBelow D a) (hE : VanishesBelow E b)
    (ha : 1 ≤ a) (hb : 1 ≤ b) : VanishesBelow ⁅D,E⁆ (a+b-1) := by
  intro k hk
  rw [component_bracket_low hD hE ha hb (Nat.le_of_lt hk)]
  exact component_eq_zero_of_homogeneous
    (homogeneous_bracket (component_homogeneous a D) (component_homogeneous b E) ha hb)
    (ne_of_lt hk)

theorem jetPiece_bracket (A : LieSubalgebra K (PolyDer K))
    {D E : PolyDer K} {a b : ℕ} (hD : D ∈ jetPiece A a) (hE : E ∈ jetPiece A b)
    (ha : 1 ≤ a) (hb : 1 ≤ b) : ⁅D,E⁆ ∈ jetPiece A (a+b-1) := by
  obtain ⟨X, hXA, hX, rfl⟩ := (mem_jetPiece A a D).mp hD
  obtain ⟨Y, hYA, hY, rfl⟩ := (mem_jetPiece A b E).mp hE
  apply (mem_jetPiece A (a+b-1) _).mpr
  refine ⟨⁅X,Y⁆, A.lie_mem hXA hYA, vanishesBelow_bracket hX hY ha hb, ?_⟩
  rw [component_bracket_low hX hY ha hb le_rfl]
  exact component_eq_self
    (homogeneous_bracket (component_homogeneous a X) (component_homogeneous b Y) ha hb)

theorem homogeneousComponent_mul_eq_zero {p q : Poly K} {a b n : ℕ}
    (hp : PolyVanishesBelow p a) (hq : PolyVanishesBelow q b) (hn : n < a+b) :
    MvPolynomial.homogeneousComponent n (p*q) = 0 := by
  rw [homogeneousComponent_mul_low hp hq (Nat.le_of_lt hn),
    MvPolynomial.homogeneousComponent_of_mem
      ((MvPolynomial.homogeneousComponent_isHomogeneous a p).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous b q)),
    ite_eq_right (ne_of_lt hn)]

theorem homogeneousComponent_action_eq_zero {D : PolyDer K} {a n : ℕ}
    (hD : VanishesBelow D a) (p : Poly K) (hn : n < a) :
    MvPolynomial.homogeneousComponent n (D p) = 0 := by
  rw [derivation_apply_two, map_add]
  have he (i : Fin 2) :
      MvPolynomial.homogeneousComponent n
        (D (MvPolynomial.X i) * MvPolynomial.pderiv i p) = 0 := by
    apply homogeneousComponent_mul_eq_zero (hD.coefficients i)
      (show PolyVanishesBelow (MvPolynomial.pderiv i p) 0 by intro k hk; omega)
    simpa using hn
  rw [he 0, he 1, add_zero]

theorem derivation_homogeneous_zero (D : PolyDer K) {p : Poly K}
    (hp : p.IsHomogeneous 0) : D p = 0 := by
  rw [← MvPolynomial.homogeneousComponent_eq_self hp, MvPolynomial.homogeneousComponent_zero]
  exact MvPolynomial.derivation_C _ _

theorem action_homogeneous {D : PolyDer K} {a b : ℕ} {p : Poly K}
    (hD : Homogeneous D a) (hp : p.IsHomogeneous b) :
    (D p).IsHomogeneous (a+(b-1)) := by
  rw [derivation_apply_two]
  exact ((hD 0).mul (hp.pderiv (i := 0))).add ((hD 1).mul (hp.pderiv (i := 1)))

theorem homogeneous_bracket_zero_left {D E : PolyDer K} {b : ℕ}
    (hD : Homogeneous D 0) (hE : Homogeneous E b) : Homogeneous ⁅D,E⁆ (b-1) := by
  intro i
  rw [Derivation.commutator_apply, derivation_homogeneous_zero E (hD i), sub_zero]
  simpa only [Nat.zero_add] using action_homogeneous hD (hE i)

theorem component_bracket_zero_left {D E : PolyDer K} {b k : ℕ}
    (hE : VanishesBelow E b) (hb : 1 ≤ b) (hk : k ≤ b-1) :
    component k ⁅D,E⁆ = component k ⁅component 0 D, component b E⁆ := by
  apply MvPolynomial.derivation_ext
  intro i
  simp only [component_X, Derivation.commutator_apply, map_sub]
  have hD : VanishesBelow D 0 := by intro n hn; omega
  rw [homogeneousComponent_action_low hD (hE.coefficients i) hb (by omega),
    homogeneousComponent_action_eq_zero (n := k) hE (D (MvPolynomial.X i)) (by omega)]
  rw [derivation_homogeneous_zero (component b E)
    (MvPolynomial.homogeneousComponent_isHomogeneous 0 _)]
  simp

theorem vanishesBelow_bracket_zero_left {D E : PolyDer K} {b : ℕ}
    (hE : VanishesBelow E b) (hb : 1 ≤ b) : VanishesBelow ⁅D,E⁆ (b-1) := by
  intro k hk
  rw [component_bracket_zero_left hE hb (Nat.le_of_lt hk)]
  exact component_eq_zero_of_homogeneous
    (homogeneous_bracket_zero_left (component_homogeneous 0 D) (component_homogeneous b E))
    (ne_of_lt hk)

theorem jetPiece_bracket_zero_left (A : LieSubalgebra K (PolyDer K))
    {D E : PolyDer K} {b : ℕ} (hD : D ∈ jetPiece A 0) (hE : E ∈ jetPiece A b)
    (hb : 1 ≤ b) : ⁅D,E⁆ ∈ jetPiece A (b-1) := by
  obtain ⟨X, hXA, _, rfl⟩ := (mem_jetPiece A 0 D).mp hD
  obtain ⟨Y, hYA, hY, rfl⟩ := (mem_jetPiece A b E).mp hE
  apply (mem_jetPiece A (b-1) _).mpr
  refine ⟨⁅X,Y⁆, A.lie_mem hXA hYA, vanishesBelow_bracket_zero_left hY hb, ?_⟩
  rw [component_bracket_zero_left hY hb le_rfl]
  exact component_eq_self
    (homogeneous_bracket_zero_left (component_homogeneous 0 X) (component_homogeneous b Y))

/-- Coefficientwise partial derivative of a polynomial vector field. -/
def fieldPDeriv (i : Fin 2) : PolyDer K →ₗ[K] PolyDer K where
  toFun D := MvPolynomial.mkDerivation K (fun j => MvPolynomial.pderiv i (D (MvPolynomial.X j)))
  map_add' D E := by
    apply MvPolynomial.derivation_ext
    intro j
    simp
  map_smul' c D := by
    apply MvPolynomial.derivation_ext
    intro j
    simp [Derivation.smul_apply]

@[simp] theorem fieldPDeriv_X (i j : Fin 2) (D : PolyDer K) :
    fieldPDeriv i D (MvPolynomial.X j) = MvPolynomial.pderiv i (D (MvPolynomial.X j)) := by
  simp [fieldPDeriv]

theorem fieldPDeriv_eq_bracket (i : Fin 2) (D : PolyDer K) :
    fieldPDeriv i D = ⁅(MvPolynomial.pderiv i : PolyDer K),D⁆ := by
  apply MvPolynomial.derivation_ext
  intro j
  rw [fieldPDeriv_X, Derivation.commutator_apply]
  have hz : D (MvPolynomial.pderiv i (MvPolynomial.X j)) = 0 := by
    by_cases h : j=i
    · subst j; simp
    · simp [MvPolynomial.pderiv_X_of_ne h]
  rw [hz, sub_zero]

theorem fieldPDeriv_mem_jetPiece (A : LieSubalgebra K (PolyDer K))
    {D : PolyDer K} {d : ℕ} (hD : D ∈ jetPiece A d) (hd : 1 ≤ d)
    (i : Fin 2) (hi : (MvPolynomial.pderiv i : PolyDer K) ∈ jetPiece A 0) :
    fieldPDeriv i D ∈ jetPiece A (d-1) := by
  rw [fieldPDeriv_eq_bracket]
  exact jetPiece_bracket_zero_left A hi hD hd

end
end Closure.Generic
