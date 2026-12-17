module

public import Closure.GenericCoefficientDerivation

@[expose] public section

/-!
# Moving Taylor jets

Coefficient derivations differentiate parameters, while `pderiv` differentiates
the displacement variables.  The chain rule below is proved on polynomials.
-/

namespace Closure.Generic

noncomputable section

open MvPolynomial

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

def paramShift (c : Fin 2 → K) : Poly K →ₐ[K] Poly K :=
  aeval (fun i => X i + C (c i))

@[simp] theorem paramShift_X (c : Fin 2 → K) (i : Fin 2) :
    paramShift c (X i) = X i + C (c i) := by simp [paramShift]

@[simp] theorem paramShift_C (c : Fin 2 → K) (a : K) :
    paramShift c (C a) = C a := by simp [paramShift]

theorem pderiv_paramShift (c : Fin 2 → K) (i : Fin 2) (f : Poly K) :
    pderiv i (paramShift c f) = paramShift c (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f j hf =>
      simp only [map_mul, paramShift_X, MvPolynomial.pderiv_mul, map_add, hf]
      fin_cases i <;> fin_cases j <;> simp

/-- The parameter chain rule for the actual affine substitution. -/
theorem coeffDeriv_paramShift (δ : Derivation R K K) (c : Fin 2 → K) (f : Poly K) :
    coeffDeriv δ (paramShift c f) =
      paramShift c (coeffDeriv δ f) +
        ∑ i : Fin 2, C (δ (c i)) * pderiv i (paramShift c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
      simp only [map_add, hf, hg, mul_add, Finset.sum_add_distrib]
      ring
  | mul_X f j hf =>
      simp only [map_mul, paramShift_X, coeffDeriv_mul, hf,
        map_add, coeffDeriv_X, coeffDeriv_C, zero_add, MvPolynomial.pderiv_mul,
        Fin.sum_univ_two]
      fin_cases j <;> simp <;> ring

/-- Coefficient derivative of a polynomial vector field. -/
def parameterDeriv (δ : Derivation R K K) (Y : PolyDer K) : PolyDer K :=
  mkDerivation K (fun j => coeffDeriv δ (Y (X j)))

@[simp] theorem parameterDeriv_X (δ : Derivation R K K) (Y : PolyDer K) (j : Fin 2) :
    parameterDeriv δ Y (X j) = coeffDeriv δ (Y (X j)) := by simp [parameterDeriv]

/-- The moving-point operator in displacement coordinates. -/
def movingJet (δ : Fin 2 → Derivation R K K) (U Y : PolyDer K) : PolyDer K :=
  mkDerivation K (fun j => ∑ i : Fin 2,
    (C ((U (X i)).coeff 0) * coeffDeriv (δ i) (Y (X j)) +
      (U (X i) - C ((U (X i)).coeff 0)) * pderiv i (Y (X j)) -
        Y (X i) * pderiv i (U (X j))))

@[simp] theorem movingJet_X (δ : Fin 2 → Derivation R K K)
    (U Y : PolyDer K) (j : Fin 2) :
    movingJet δ U Y (X j) = ∑ i : Fin 2,
      (C ((U (X i)).coeff 0) * coeffDeriv (δ i) (Y (X j)) +
        (U (X i) - C ((U (X i)).coeff 0)) * pderiv i (Y (X j)) -
          Y (X i) * pderiv i (U (X j))) := by simp [movingJet]

/-- The operator on a single homogeneous Taylor component. -/
def movingHead (δ : Fin 2 → Derivation R K K) (U H : PolyDer K) : PolyDer K :=
  mkDerivation K (fun j => ∑ i : Fin 2,
    (C ((U (X i)).coeff 0) * coeffDeriv (δ i) (H (X j)) +
      homogeneousComponent 1 (U (X i)) * pderiv i (H (X j)) -
        H (X i) * C ((pderiv i (U (X j))).coeff 0)))

@[simp] theorem movingHead_X (δ : Fin 2 → Derivation R K K)
    (U H : PolyDer K) (j : Fin 2) :
    movingHead δ U H (X j) = ∑ i : Fin 2,
      (C ((U (X i)).coeff 0) * coeffDeriv (δ i) (H (X j)) +
        homogeneousComponent 1 (U (X i)) * pderiv i (H (X j)) -
          H (X i) * C ((pderiv i (U (X j))).coeff 0)) := by simp [movingHead]

theorem vanishesBelow_sub_constant (f : Poly K) :
    PolyVanishesBelow (f - C (f.coeff 0)) 1 := by
  intro n hn
  have hn0 : n = 0 := by omega
  subst n
  simp [MvPolynomial.homogeneousComponent_zero]

theorem component_one_sub_constant (f : Poly K) (a : K) :
    homogeneousComponent 1 (f - C a) = homogeneousComponent 1 f := by
  rw [map_sub, homogeneousComponent_of_mem (isHomogeneous_C (Fin 2) a)]
  simp

theorem movingJet_component_low (δ : Fin 2 → Derivation R K K)
    (U Y : PolyDer K) {d n : ℕ} (hY : VanishesBelow Y d)
    (hd : 1 ≤ d) (hn : n ≤ d) :
    component n (movingJet δ U Y) = component n (movingHead δ U (component d Y)) := by
  classical
  apply MvPolynomial.derivation_ext
  intro j
  simp only [component_X, movingJet_X, movingHead_X, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [map_sub, map_add]
  have hzero (f : Poly K) : PolyVanishesBelow f 0 := by intro n hn; omega
  have hparam : homogeneousComponent n
        (C ((U (X i)).coeff 0) * coeffDeriv (δ i) (Y (X j))) =
      homogeneousComponent n
        (C ((U (X i)).coeff 0) * coeffDeriv (δ i) (homogeneousComponent d (Y (X j)))) := by
    rw [homogeneousComponent_C_mul, homogeneousComponent_C_mul,
      ← coeffDeriv_homogeneousComponent, ← coeffDeriv_homogeneousComponent]
    by_cases hnd : n = d
    · subst n
      rw [homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous d _)]
    · have hlt : n < d := by omega
      rw [hY.coefficients j n hlt,
        homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous d _), ite_eq_right hnd]
  have hlinear : homogeneousComponent n
        ((U (X i) - C ((U (X i)).coeff 0)) * pderiv i (Y (X j))) =
      homogeneousComponent n
        (homogeneousComponent 1 (U (X i)) * pderiv i (homogeneousComponent d (Y (X j)))) := by
    rw [homogeneousComponent_mul_low (vanishesBelow_sub_constant _) ((hY.coefficients j).pderiv i)
      (by omega), component_one_sub_constant, homogeneousComponent_pderiv]
    rw [show d - 1 + 1 = d by omega]
  have hjac : homogeneousComponent n (Y (X i) * pderiv i (U (X j))) =
      homogeneousComponent n
        (homogeneousComponent d (Y (X i)) * C ((pderiv i (U (X j))).coeff 0)) := by
    rw [homogeneousComponent_mul_low (hY.coefficients i) (hzero _) (by omega),
      MvPolynomial.homogeneousComponent_zero]
  rw [hparam, hlinear, hjac]

theorem movingHead_homogeneous (δ : Fin 2 → Derivation R K K)
    (U H : PolyDer K) {d : ℕ} (hH : Homogeneous H d) (hd : 1 ≤ d) :
    Homogeneous (movingHead δ U H) d := by
  intro j
  rw [movingHead_X]
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  apply MvPolynomial.IsHomogeneous.sub
  · apply MvPolynomial.IsHomogeneous.add
    · simpa using (isHomogeneous_C (Fin 2) _).mul (coeffDeriv_isHomogeneous (δ i) (hH j))
    · have he : 1 + (d - 1) = d := by omega
      rw [← he]
      exact (homogeneousComponent_isHomogeneous 1 (U (X i))).mul ((hH j).pderiv (i := i))
  · simpa using (hH i).mul (isHomogeneous_C (Fin 2) _)

theorem movingJet_vanishesBelow (δ : Fin 2 → Derivation R K K)
    (U Y : PolyDer K) {d : ℕ} (hY : VanishesBelow Y d) (hd : 1 ≤ d) :
    VanishesBelow (movingJet δ U Y) d := by
  intro n hn
  rw [movingJet_component_low δ U Y hY hd (Nat.le_of_lt hn)]
  exact component_eq_zero_of_homogeneous
    (movingHead_homogeneous δ U (component d Y) (component_homogeneous d Y) hd) (ne_of_lt hn)

theorem movingJet_component (δ : Fin 2 → Derivation R K K)
    (U Y : PolyDer K) {d : ℕ} (hY : VanishesBelow Y d) (hd : 1 ≤ d) :
    component d (movingJet δ U Y) = movingHead δ U (component d Y) := by
  rw [movingJet_component_low δ U Y hY hd le_rfl]
  exact component_eq_self
    (movingHead_homogeneous δ U (component d Y) (component_homogeneous d Y) hd)

/-- A vector field in a direction independent of displacement variables. -/
def lineField (q : Poly K) (T : Fin 2 → K) : PolyDer K :=
  mkDerivation K (fun j => q * C (T j))

@[simp] theorem lineField_X (q : Poly K) (T : Fin 2 → K) (j : Fin 2) :
    lineField q T (X j) = q * C (T j) := by simp [lineField]

def movingScalar (δ : Fin 2 → Derivation R K K) (U : PolyDer K) (q : Poly K) : Poly K :=
  ∑ i : Fin 2, (C ((U (X i)).coeff 0) * coeffDeriv (δ i) q +
    homogeneousComponent 1 (U (X i)) * pderiv i q)

/-- The constant direction changes by parameter differentiation minus the
linearized spatial action. -/
def directionAction (δ : Fin 2 → Derivation R K K) (U : PolyDer K)
    (T : Fin 2 → K) : Fin 2 → K := fun j =>
  ∑ i : Fin 2, ((U (X i)).coeff 0 * δ i (T j) -
    T i * (pderiv i (U (X j))).coeff 0)

/-- Exact moving-jet identity for a polynomial times a constant direction. -/
theorem movingHead_lineField (δ : Fin 2 → Derivation R K K)
    (U : PolyDer K) (q : Poly K) (T : Fin 2 → K) :
    movingHead δ U (lineField q T) =
      lineField (movingScalar δ U q) T + lineField q (directionAction δ U T) := by
  apply MvPolynomial.derivation_ext
  intro j
  simp only [movingHead_X, lineField_X, Derivation.add_apply,
    coeffDeriv_mul, coeffDeriv_C, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
    mul_zero, add_zero, movingScalar, directionAction, Fin.sum_univ_two, map_add,
    map_sub, map_mul]
  ring

/-- Parallelism of a nonzero moving head forces preservation of its direction. -/
theorem directionAction_parallel [IsDomain K]
    (δ : Fin 2 → Derivation R K K) (U : PolyDer K) (q : Poly K)
    (T : Fin 2 → K) (hq : q ≠ 0)
    (hparallel : C (T 0) * movingHead δ U (lineField q T) (X 1) -
      C (T 1) * movingHead δ U (lineField q T) (X 0) = 0) :
    T 0 * directionAction δ U T 1 - T 1 * directionAction δ U T 0 = 0 := by
  have he : q * C (T 0 * directionAction δ U T 1 - T 1 * directionAction δ U T 0) = 0 := by
    rw [movingHead_lineField] at hparallel
    simp only [Derivation.add_apply, lineField_X] at hparallel
    simp only [map_sub, map_mul]
    linear_combination hparallel
  have hc := (mul_eq_zero.mp he).resolve_left hq
  have hh := congrArg (fun f : Poly K => f.coeff 0) hc
  simpa using hh

theorem movingJet_direction_parallel [IsDomain K]
    (δ : Fin 2 → Derivation R K K) (U Y : PolyDer K) {d : ℕ}
    (hY : VanishesBelow Y d) (hd : 1 ≤ d)
    (q : Poly K) (T : Fin 2 → K) (hq : q ≠ 0)
    (hhead : component d Y = lineField q T)
    (hparallel : C (T 0) * component d (movingJet δ U Y) (X 1) -
      C (T 1) * component d (movingJet δ U Y) (X 0) = 0) :
    T 0 * directionAction δ U T 1 - T 1 * directionAction δ U T 0 = 0 := by
  rw [movingJet_component δ U Y hY hd, hhead] at hparallel
  exact directionAction_parallel δ U q T hq hparallel

/-- Translation expressed directly on vector-field coefficients. -/
def shiftField (c : Fin 2 → K) (Y : PolyDer K) : PolyDer K :=
  mkDerivation K (fun j => paramShift c (Y (X j)))

@[simp] theorem shiftField_X (c : Fin 2 → K) (Y : PolyDer K) (j : Fin 2) :
    shiftField c Y (X j) = paramShift c (Y (X j)) := by simp [shiftField]

/-- Parameter differentiation at fixed original coordinates. -/
def parameterConnection (δ : Fin 2 → Derivation R K K) (b : Fin 2 → K)
    (U Y : PolyDer K) : PolyDer K := ⁅U,Y⁆ + ∑ i : Fin 2, b i • parameterDeriv (δ i) Y

theorem coeffDeriv_shift_coordinate (δ : Fin 2 → Derivation R K K) (c : Fin 2 → K)
    (hc : ∀ i j, δ i (c j) = if j = i then 1 else 0) (i : Fin 2) (f : Poly K) :
    paramShift c (coeffDeriv (δ i) f) =
      coeffDeriv (δ i) (paramShift c f) - pderiv i (paramShift c f) := by
  have he := coeffDeriv_paramShift (δ i) c f
  simp [hc] at he
  exact eq_sub_of_add_eq he.symm

/-- Exact chain-rule identity relating the connection at fixed `x` to the
moving Taylor operator in coordinates `v=x-c`. -/
theorem shift_parameterConnection (δ : Fin 2 → Derivation R K K) (c : Fin 2 → K)
    (hc : ∀ i j, δ i (c j) = if j = i then 1 else 0) (U Y : PolyDer K) :
    shiftField c (parameterConnection δ (fun i => (paramShift c (U (X i))).coeff 0) U Y) =
      movingJet δ (shiftField c U) (shiftField c Y) := by
  apply MvPolynomial.derivation_ext
  intro j
  simp only [shiftField_X, parameterConnection, Derivation.add_apply,
    Derivation.commutator_apply]
  rw [derivation_apply_two U (Y (X j)), derivation_apply_two Y (U (X j))]
  simp only [Fin.sum_univ_two, Derivation.add_apply,
    Derivation.smul_apply, parameterDeriv_X, MvPolynomial.smul_eq_C_mul,
    map_add, map_sub, map_mul, paramShift_C,
    coeffDeriv_shift_coordinate δ c hc, movingJet_X, shiftField_X]
  simp only [pderiv_paramShift]
  ring

def coefficientBracket (δ : Fin 2 → Derivation R K K) (U T : Fin 2 → K) : Fin 2 → K :=
  fun j => ∑ i : Fin 2, (U i * δ i (T j) - T i * δ i (U j))

def CompatibleFirstJet (δ : Fin 2 → Derivation R K K) (U : PolyDer K) : Prop :=
  ∀ i j, (pderiv i (U (X j))).coeff 0 = δ i ((U (X j)).coeff 0)

theorem directionAction_eq_bracket (δ : Fin 2 → Derivation R K K) (U : PolyDer K)
    (hU : CompatibleFirstJet δ U) (T : Fin 2 → K) :
    directionAction δ U T = coefficientBracket δ (fun i => (U (X i)).coeff 0) T := by
  funext j
  simp only [directionAction, coefficientBracket]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hU i j]

/-- A parameter-constant original field has the required compatible first jet
after the generic translation. -/
theorem compatibleFirstJet_shift (δ : Fin 2 → Derivation R K K) (c : Fin 2 → K)
    (hc : ∀ i j, δ i (c j) = if j = i then 1 else 0) (U : PolyDer K)
    (hU : ∀ i j, coeffDeriv (δ i) (U (X j)) = 0) :
    CompatibleFirstJet δ (shiftField c U) := by
  intro i j
  simp only [shiftField_X]
  have he := coeffDeriv_shift_coordinate δ c hc i (U (X j))
  rw [hU i j, map_zero, eq_comm, sub_eq_zero] at he
  have hcoeff := congrArg (fun f : Poly K => f.coeff 0) he
  simpa using hcoeff.symm

theorem movingJet_normalizes [IsDomain K]
    (δ : Fin 2 → Derivation R K K) (U Y : PolyDer K) {d : ℕ}
    (hU : CompatibleFirstJet δ U) (hY : VanishesBelow Y d) (hd : 1 ≤ d)
    (q : Poly K) (T : Fin 2 → K) (hq : q ≠ 0)
    (hhead : component d Y = lineField q T)
    (hparallel : C (T 0) * component d (movingJet δ U Y) (X 1) -
      C (T 1) * component d (movingJet δ U Y) (X 0) = 0) :
    T 0 * coefficientBracket δ (fun i => (U (X i)).coeff 0) T 1 -
      T 1 * coefficientBracket δ (fun i => (U (X i)).coeff 0) T 0 = 0 := by
  have he := movingJet_direction_parallel δ U Y hY hd q T hq hhead hparallel
  rwa [directionAction_eq_bracket δ U hU T] at he

/-- In a graded algebra with a common constant direction, closure under the
actual moving connection forces normalization of that direction. -/
theorem movingJet_normalizes_of_common_direction [IsDomain K]
    (δ : Fin 2 → Derivation R K K) (A : LieSubalgebra K (PolyDer K))
    (T : Fin 2 → K)
    (hdir : ∀ d : ℕ, 2 ≤ d → ∀ H ∈ jetPiece A d,
      ∃ q : Poly K, ∀ j : Fin 2, H (X j) = q * C (T j))
    (U Y : PolyDer K) {d : ℕ} (hd : 2 ≤ d)
    (hU : CompatibleFirstJet δ U) (hYA : Y ∈ A)
    (hY : VanishesBelow Y d) (hY0 : component d Y ≠ 0)
    (hmove : movingJet δ U Y ∈ A) :
    T 0 * coefficientBracket δ (fun i => (U (X i)).coeff 0) T 1 -
      T 1 * coefficientBracket δ (fun i => (U (X i)).coeff 0) T 0 = 0 := by
  have hpiece : component d Y ∈ jetPiece A d :=
    (mem_jetPiece A d _).mpr ⟨Y, hYA, hY, rfl⟩
  obtain ⟨q, hq⟩ := hdir d hd (component d Y) hpiece
  have hhead : component d Y = lineField q T := by
    apply MvPolynomial.derivation_ext
    intro j
    simpa using hq j
  have hq0 : q ≠ 0 := by
    intro hz
    apply hY0
    apply MvPolynomial.derivation_ext
    intro j
    rw [hq j, hz, zero_mul]
    rfl
  have hpiece' : component d (movingJet δ U Y) ∈ jetPiece A d :=
    (mem_jetPiece A d _).mpr
      ⟨movingJet δ U Y, hmove, movingJet_vanishesBelow δ U Y hY (by omega), rfl⟩
  obtain ⟨r, hr⟩ := hdir d hd (component d (movingJet δ U Y)) hpiece'
  apply movingJet_normalizes δ U Y hU hY (by omega) q T hq0 hhead
  rw [hr 0, hr 1]
  ring

end
end Closure.Generic
