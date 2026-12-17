module

public import Closure.GenericTaylor
public import Closure.GenericJets

@[expose] public section

/-!
# Constant directions in an abelian high-order graded algebra

The proof works directly with polynomial coefficients.  Euler's identity
replaces the rational rank lemma, and successive partial derivatives replace
the rational-function constants argument.
-/

namespace Closure.Generic

noncomputable section

open MvPolynomial

variable {K : Type*} [Field K]

def fieldDet (D E : PolyDer K) : Poly K :=
  D (X 0) * E (X 1) - D (X 1) * E (X 0)

@[simp] theorem fieldDet_self (D : PolyDer K) : fieldDet D D = 0 := by
  simp [fieldDet, mul_comm]

theorem fieldDet_swap (D E : PolyDer K) : fieldDet E D = -fieldDet D E := by
  dsimp [fieldDet]
  ring

theorem fieldDet_zero_swap {D E : PolyDer K} (h : fieldDet D E = 0) :
    fieldDet E D = 0 := by rw [fieldDet_swap, h, neg_zero]

theorem field_coefficients_ne_zero {D : PolyDer K} (hD : D ≠ 0) :
    D (X 0) ≠ 0 ∨ D (X 1) ≠ 0 := by
  by_contra h
  push Not at h
  apply hD
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i <;> simp [h.1, h.2]

/-- Parallelism is transitive when the common vector is nonzero. -/
theorem fieldDet_trans {D E F : PolyDer K} (hD : D ≠ 0)
    (hDE : fieldDet D E = 0) (hDF : fieldDet D F = 0) :
    fieldDet E F = 0 := by
  rcases field_coefficients_ne_zero hD with h0 | h1
  · have hz : D (X 0) * fieldDet E F = 0 := by
      dsimp [fieldDet] at *
      linear_combination E (X 0) * hDF - F (X 0) * hDE
    exact (mul_eq_zero.mp hz).resolve_left h0
  · have hz : D (X 1) * fieldDet E F = 0 := by
      dsimp [fieldDet] at *
      linear_combination E (X 1) * hDF - F (X 1) * hDE
    exact (mul_eq_zero.mp hz).resolve_left h1

theorem pderiv_fieldDet (D E : PolyDer K) (i : Fin 2) :
    pderiv i (fieldDet D E) =
      fieldDet (fieldPDeriv i D) E + fieldDet D (fieldPDeriv i E) := by
  simp only [fieldDet, map_sub, MvPolynomial.pderiv_mul, fieldPDeriv_X]
  ring

theorem fieldPDeriv_homogeneous {D : PolyDer K} {d : ℕ}
    (h : Homogeneous D d) (i : Fin 2) : Homogeneous (fieldPDeriv i D) (d-1) := by
  intro j
  rw [fieldPDeriv_X]
  exact (h j).pderiv

theorem field_euler {D : PolyDer K} {d : ℕ} (h : Homogeneous D d) :
    (X 0 : Poly K) • fieldPDeriv 0 D + (X 1 : Poly K) • fieldPDeriv 1 D =
      (d : K) • D := by
  apply MvPolynomial.derivation_ext
  intro j
  have he := (h j).sum_X_mul_pderiv
  simpa [Fin.sum_univ_two, Derivation.smul_apply, Algebra.smul_def,
    MvPolynomial.algebraMap_eq, nsmul_eq_mul] using he

theorem bracket_poly_smul (D E : PolyDer K) (f : Poly K) :
    ⁅D, f • E⁆ = D f • E + f • ⁅D, E⁆ := by
  apply Derivation.ext
  intro g
  simp only [Derivation.commutator_apply, Derivation.smul_apply,
    Derivation.add_apply, smul_eq_mul, Derivation.leibniz]
  ring

theorem bracket_add_fields (D E F : PolyDer K) :
    ⁅D,E+F⁆ = ⁅D,E⁆ + ⁅D,F⁆ := by
  apply Derivation.ext
  intro f
  simp only [Derivation.commutator_apply, Derivation.add_apply, map_add]
  ring

theorem bracket_const_smul_fields (D E : PolyDer K) (c : K) :
    ⁅D,c • E⁆ = c • ⁅D,E⁆ := by
  apply Derivation.ext
  intro f
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_sub]
  rw [Derivation.map_smul]

/-- Commutation with a homogeneous field and its coefficient partials forces
annihilation of each of that field's coefficients. -/
theorem annihilates_coefficients_of_commuting_partials {U G : PolyDer K} {d : ℕ}
    (hU : Homogeneous U d) (hGU : ⁅G,U⁆ = 0)
    (hpart : ∀ i : Fin 2, ⁅G,fieldPDeriv i U⁆ = 0) :
    ∀ j : Fin 2, G (U (X j)) = 0 := by
  have he := congrArg (fun E : PolyDer K => ⁅G,E⁆) (field_euler hU)
  rw [bracket_add_fields, bracket_poly_smul, bracket_poly_smul, hpart 0, hpart 1,
    smul_zero, smul_zero, add_zero, add_zero, bracket_const_smul_fields, hGU, smul_zero] at he
  intro j
  have hj := congrArg (fun D : PolyDer K => D (X j)) he
  simpa only [Derivation.add_apply, Derivation.smul_apply, fieldPDeriv_X,
    smul_eq_mul, Derivation.zero_apply, ← derivation_apply_two] using hj

theorem exists_fieldPDeriv_ne_zero [CharZero K] {U : PolyDer K} {d : ℕ}
    (hU : Homogeneous U d) (hd : 0 < d) (hne : U ≠ 0) :
    ∃ i : Fin 2, fieldPDeriv i U ≠ 0 := by
  by_contra h
  push Not at h
  have he := field_euler hU
  rw [h 0, h 1, smul_zero, smul_zero, add_zero] at he
  have hc : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact hne ((smul_eq_zero.mp he.symm).resolve_left hc)

def constantDerivation (T : Fin 2 → K) : PolyDer K :=
  MvPolynomial.mkDerivation K (fun i => C (T i))

@[simp] theorem constantDerivation_X (T : Fin 2 → K) (i : Fin 2) :
    constantDerivation T (X i) = C (T i) := by simp [constantDerivation]

@[simp] theorem constantDerivation_zero : constantDerivation (0 : Fin 2 → K) = 0 := by
  apply MvPolynomial.derivation_ext
  intro i
  simp

theorem homogeneous_zero_eq_constantDerivation {U : PolyDer K}
    (hU : Homogeneous U 0) :
    U = constantDerivation (fun i => (U (X i)).coeff 0) := by
  apply MvPolynomial.derivation_ext
  intro i
  rw [constantDerivation_X, ← MvPolynomial.homogeneousComponent_zero]
  exact (MvPolynomial.homogeneousComponent_eq_self (hU i)).symm

/-- A homogeneous field parallel to both of its coefficient partials has
a direction constant in the polynomial variables. -/
theorem exists_constant_parallel_of_partial_parallel [CharZero K] {d : ℕ} {U : PolyDer K}
    (hU : Homogeneous U d) (hne : U ≠ 0)
    (hpart : ∀ i : Fin 2, fieldDet U (fieldPDeriv i U) = 0) :
    ∃ T : Fin 2 → K, T ≠ 0 ∧ fieldDet U (constantDerivation T) = 0 := by
  induction d generalizing U with
  | zero =>
      let T : Fin 2 → K := fun i => (U (X i)).coeff 0
      have he : U = constantDerivation T := homogeneous_zero_eq_constantDerivation hU
      refine ⟨T, ?_, ?_⟩
      · intro hT
        apply hne
        rw [he, hT, constantDerivation_zero]
      · rw [← he, fieldDet_self]
  | succ d ih =>
      obtain ⟨i, hi⟩ := exists_fieldPDeriv_ne_zero hU (by omega) hne
      have hUi : Homogeneous (fieldPDeriv i U) d := by
        simpa using fieldPDeriv_homogeneous hU i
      have hUiPart : ∀ j : Fin 2,
          fieldDet (fieldPDeriv i U) (fieldPDeriv j (fieldPDeriv i U)) = 0 := by
        intro j
        have hdiff := congrArg (MvPolynomial.pderiv j) (hpart i)
        rw [pderiv_fieldDet, map_zero,
          fieldDet_trans hne (hpart j) (hpart i), zero_add] at hdiff
        exact fieldDet_trans hne (hpart i) hdiff
      obtain ⟨T, hT, hparallel⟩ := ih hUi hi hUiPart
      exact ⟨T, hT, fieldDet_trans hi (fieldDet_zero_swap (hpart i)) hparallel⟩

theorem fieldDet_eq_zero_of_annihilate {U G : PolyDer K} {f : Poly K}
    (hgrad : ∃ i : Fin 2, MvPolynomial.pderiv i f ≠ 0)
    (hUf : U f = 0) (hGf : G f = 0) : fieldDet U G = 0 := by
  rw [derivation_apply_two] at hUf hGf
  obtain ⟨i, hi⟩ := hgrad
  fin_cases i
  · have hz : fieldDet U G * MvPolynomial.pderiv 0 f = 0 := by
      dsimp [fieldDet]
      linear_combination G (X 1) * hUf - U (X 1) * hGf
    exact (mul_eq_zero.mp hz).resolve_right hi
  · have hz : fieldDet U G * MvPolynomial.pderiv 1 f = 0 := by
      dsimp [fieldDet]
      linear_combination U (X 0) * hGf - G (X 0) * hUf
    exact (mul_eq_zero.mp hz).resolve_right hi

theorem fieldDet_zero_of_abelian_partials [CharZero K]
    (W : Set (PolyDer K)) {U : PolyDer K} {d : ℕ}
    (hU : Homogeneous U d) (hd : 0 < d) (hne : U ≠ 0) (hUW : U ∈ W)
    (hpart : ∀ i : Fin 2, fieldPDeriv i U ∈ W)
    (habelian : ∀ D ∈ W, ∀ E ∈ W, ⁅D,E⁆ = 0) :
    ∀ G ∈ W, fieldDet U G = 0 := by
  obtain ⟨i, hi⟩ := exists_fieldPDeriv_ne_zero hU hd hne
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, MvPolynomial.pderiv i (U (X j)) ≠ 0 := by
    rcases field_coefficients_ne_zero hi with h0 | h1
    · exact ⟨0, by simpa only [fieldPDeriv_X] using h0⟩
    · exact ⟨1, by simpa only [fieldPDeriv_X] using h1⟩
  have hUf := annihilates_coefficients_of_commuting_partials hU
    (habelian U hUW U hUW) (fun i => habelian U hUW _ (hpart i)) j
  intro G hG
  have hGf := annihilates_coefficients_of_commuting_partials hU
    (habelian G hG U hUW) (fun i => habelian G hG _ (hpart i)) j
  exact fieldDet_eq_zero_of_annihilate ⟨i, hj⟩ hUf hGf

theorem polynomial_multiple_of_constant_parallel (T : Fin 2 → K) (hT : T ≠ 0)
    (G : PolyDer K) (hpar : fieldDet (constantDerivation T) G = 0) :
    ∃ q : Poly K, ∀ i : Fin 2, G (X i) = q * C (T i) := by
  have hcoeff : T 0 ≠ 0 ∨ T 1 ≠ 0 := by
    by_contra hh
    push Not at hh
    apply hT
    funext i
    fin_cases i <;> simp [hh.1, hh.2]
  simp only [fieldDet, constantDerivation_X] at hpar
  rcases hcoeff with h0 | h1
  · have hu : (C ((T 0)⁻¹) : Poly K) * C (T 0) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ h0, map_one]
    refine ⟨C ((T 0)⁻¹) * G (X 0), ?_⟩
    intro i
    fin_cases i
    · calc
        G (X 0) = (C ((T 0)⁻¹) * C (T 0)) * G (X 0) := by rw [hu, one_mul]
        _ = (C ((T 0)⁻¹) * G (X 0)) * C (T 0) := by ring
    · have hh := congrArg (fun f : Poly K => C ((T 0)⁻¹) * f) hpar
      simp only [mul_sub, ← mul_assoc, hu, one_mul, mul_zero] at hh
      change G (X 1) = (C ((T 0)⁻¹) * G (X 0)) * C (T 1)
      calc
        G (X 1) = (C ((T 0)⁻¹) * C (T 1)) * G (X 0) := sub_eq_zero.mp hh
        _ = (C ((T 0)⁻¹) * G (X 0)) * C (T 1) := by ring
  · have hu : (C ((T 1)⁻¹) : Poly K) * C (T 1) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ h1, map_one]
    refine ⟨C ((T 1)⁻¹) * G (X 1), ?_⟩
    intro i
    fin_cases i
    · have hh := congrArg (fun f : Poly K => C ((T 1)⁻¹) * f) hpar
      simp only [mul_sub, ← mul_assoc, hu, one_mul, mul_zero] at hh
      change G (X 0) = (C ((T 1)⁻¹) * G (X 1)) * C (T 0)
      calc
        G (X 0) = (C ((T 1)⁻¹) * C (T 0)) * G (X 1) := (sub_eq_zero.mp hh).symm
        _ = (C ((T 1)⁻¹) * G (X 1)) * C (T 0) := by ring
    · calc
        G (X 1) = (C ((T 1)⁻¹) * C (T 1)) * G (X 1) := by rw [hu, one_mul]
        _ = (C ((T 1)⁻¹) * G (X 1)) * C (T 1) := by ring

/-- Direct polynomial form of the abelian constant-direction argument. -/
theorem common_constant_direction_of_commuting_partials [CharZero K]
    (W : Set (PolyDer K)) {U : PolyDer K} {d : ℕ}
    (hU : Homogeneous U d) (hd : 0 < d) (hne : U ≠ 0) (hUW : U ∈ W)
    (hpart : ∀ i : Fin 2, fieldPDeriv i U ∈ W)
    (habelian : ∀ D ∈ W, ∀ E ∈ W, ⁅D,E⁆ = 0) :
    ∃ T : Fin 2 → K, T ≠ 0 ∧
      ∀ G ∈ W, ∃ q : Poly K, ∀ i : Fin 2, G (X i) = q * C (T i) := by
  have hpar := fieldDet_zero_of_abelian_partials W hU hd hne hUW hpart habelian
  obtain ⟨T, hT, hUT⟩ := exists_constant_parallel_of_partial_parallel hU hne
    (fun i => hpar _ (hpart i))
  refine ⟨T, hT, ?_⟩
  intro G hG
  exact polynomial_multiple_of_constant_parallel T hT G (fieldDet_trans hne hUT (hpar G hG))

def HigherAbelian (A : LieSubalgebra K (PolyDer K)) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ e : ℕ, 2 ≤ e →
    ∀ U ∈ jetPiece A d, ∀ V ∈ jetPiece A e, ⁅U,V⁆ = 0

/-- The abelian branch of the graded generic-direction theorem.  The algebra
and every graded piece are actual polynomial derivations over `K`. -/
theorem abelian_high_jet_constant_direction [CharZero K] (A : LieSubalgebra K (PolyDer K))
    (hA : ¬ FiniteDimensional K A)
    (hzero : ∀ i : Fin 2, (MvPolynomial.pderiv i : PolyDer K) ∈ jetPiece A 0)
    (habelian : HigherAbelian A) :
    ∃ T : Fin 2 → K, T ≠ 0 ∧ ∀ d : ℕ, 2 ≤ d →
      ∀ U ∈ jetPiece A d, ∃ q : Poly K, ∀ i : Fin 2, U (X i) = q * C (T i) := by
  obtain ⟨d, hd, U, hU, hne⟩ := exists_high_jetPiece_of_not_finiteDimensional A hA 2
  let W : Set (PolyDer K) := {G | ∃ e : ℕ, 2 ≤ e ∧ G ∈ jetPiece A e}
  have hUW : U ∈ W := ⟨d, by omega, hU⟩
  have hpart : ∀ i : Fin 2, fieldPDeriv i U ∈ W := by
    intro i
    exact ⟨d-1, by omega, fieldPDeriv_mem_jetPiece A hU (by omega) i (hzero i)⟩
  have hWabelian : ∀ D ∈ W, ∀ E ∈ W, ⁅D,E⁆ = 0 := by
    rintro D ⟨a, ha, hD⟩ E ⟨b, hb, hE⟩
    exact habelian a ha b hb D hD E hE
  obtain ⟨T, hT, hline⟩ := common_constant_direction_of_commuting_partials W
    (jetPiece_homogeneous A hU) (by omega) hne hUW hpart hWabelian
  refine ⟨T, hT, ?_⟩
  intro e he G hG
  exact hline G ⟨e, he, hG⟩

end
end Closure.Generic
