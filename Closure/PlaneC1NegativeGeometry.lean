module

public import Closure.PlaneC1NegativeCover
public import Closure.PlaneC1AlgebraicPoint
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! Stage37G. Geometry-to-coefficients bridge for negative C1 certificates.
No claim about Lie closure or completeness of the program is made here. -/
namespace Closure.Plane.C1.NegativeCover.Geometry

open Closure.Plane
open Closure.PlanarC1.AlgebraicPoint (complexMonomial coordinateField
  coordinateField_X0 coordinateField_X1)
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- The actual two-variable exponent. -/
def exponent (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

@[simp] theorem exponent_zero (i j : ℕ) : exponent i j 0 = i := by
  simp [exponent]

@[simp] theorem exponent_one (i j : ℕ) : exponent i j 1 = j := by
  simp [exponent]

theorem exponent_degree (i j : ℕ) : (exponent i j).degree = i + j := by
  simp only [exponent, map_add, Finsupp.degree_single]

theorem exponent_eq_iff (a b i j : ℕ) :
    exponent a b = exponent i j ↔ a = i ∧ b = j := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun m : Fin 2 →₀ ℕ => m 0) h,
      by simpa using congrArg (fun m : Fin 2 →₀ ℕ => m 1) h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem coeff_complexMonomial (a b i j : ℕ) (c : ℂ) :
    (complexMonomial a b c).coeff (exponent i j) =
      if a = i ∧ b = j then c else 0 := by
  classical
  rw [complexMonomial, MvPolynomial.C_mul_X_pow_eq_monomial,
    ← MvPolynomial.monomial_add_single]
  rw [MvPolynomial.coeff_monomial]
  -- Make the exponent on the monomial side explicit before rewriting.
  change (if exponent a b = exponent i j then c else 0) = _
  simp only [exponent_eq_iff]

/-- Interpret the parameters as an actual affine point and chart. -/
def pointOf (z : Params) : Fin 2 → ℂ := ![z.x,z.y]
def lineOf (z : Params) (inf : Bool) : Option ℂ := if inf then none else some z.s

/-- The table decoder, independent of the search algorithm. -/
def termPolynomial (t : Term) (u : ℕ → ℂ) (c : ℕ) : PlanePoly :=
  if t.component = c then complexMonomial t.i t.j ((t.coefficient : ℂ) * u t.slot)
  else 0

def tablePolynomial (ds : List Term) (u : ℕ → ℂ) (c : ℕ) : PlanePoly :=
  match ds with
  | [] => 0
  | t :: ts => termPolynomial t u c + tablePolynomial ts u c

def tableField (ds : List Term) (u : ℕ → ℂ) : PlaneDerivation :=
  coordinateField (tablePolynomial ds u 0) (tablePolynomial ds u 1)

@[simp] theorem tableField_X (ds : List Term) (u : ℕ → ℂ) (i : Fin 2) :
    tableField ds u (MvPolynomial.X i) = tablePolynomial ds u i.val := by
  fin_cases i
  · exact coordinateField_X0 _ _
  · exact coordinateField_X1 _ _

/-- Binomial expansion after the actual affine translation. -/
theorem shifted_monomial (z : Params) (a b : ℕ) (c : ℂ) :
    pointShiftHom (pointOf z) (complexMonomial a b c) =
      ∑ i ∈ Finset.range (a+1), ∑ j ∈ Finset.range (b+1),
        complexMonomial i j (c * (a.choose i : ℂ) * (b.choose j : ℂ) *
          z.x ^ (a-i) * z.y ^ (b-j)) := by
  simp only [complexMonomial, map_mul, map_pow, pointShiftHom_X, pointShiftHom_C]
  change MvPolynomial.C c * (MvPolynomial.X 0 + MvPolynomial.C z.x)^a *
    (MvPolynomial.X 1 + MvPolynomial.C z.y)^b = _
  rw [add_pow (MvPolynomial.X 0) (MvPolynomial.C z.x) a,
    add_pow (MvPolynomial.X 1) (MvPolynomial.C z.y) b]
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul, map_pow, map_natCast]
  ring

/-- The coefficient identity includes indices outside the degree rectangle. -/
theorem coeff_shifted_monomial (z : Params) (a b i j : ℕ) (c : ℂ) :
    (pointShiftHom (pointOf z) (complexMonomial a b c)).coeff (exponent i j) =
      if i ≤ a ∧ j ≤ b then
        c * (a.choose i : ℂ) * (b.choose j : ℂ) * z.x^(a-i) * z.y^(b-j)
      else 0 := by
  classical
  rw [shifted_monomial]
  simp only [MvPolynomial.coeff_sum, coeff_complexMonomial]
  have hinner (r : ℕ) :
      (∑ s ∈ Finset.range (b+1), if r = i ∧ s = j then
        c * (a.choose r : ℂ) * (b.choose s : ℂ) * z.x^(a-r) * z.y^(b-s) else 0) =
      if r = i then (if j ≤ b then
        c * (a.choose r : ℂ) * (b.choose j : ℂ) * z.x^(a-r) * z.y^(b-j) else 0) else 0 := by
    by_cases hr : r = i
    · simp only [hr, true_and, if_true, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]
    · simp [hr]
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]
  by_cases hi : i ≤ a <;> by_cases hj : j ≤ b <;> simp [hi,hj]

theorem coeff_shifted_term (t : Term) (z : Params) (u : ℕ → ℂ) (c i j : ℕ) :
    (pointShiftHom (pointOf z) (termPolynomial t u c)).coeff (exponent i j) =
      jetTerm t z u c i j := by
  by_cases hc : t.component = c
  · rw [termPolynomial, if_pos hc, coeff_shifted_monomial]
    simp only [jetTerm, hc, true_and]
  · simp [termPolynomial, jetTerm, hc]

theorem coeff_shifted_table (ds : List Term) (z : Params) (u : ℕ → ℂ) (c i j : ℕ) :
    (pointShiftHom (pointOf z) (tablePolynomial ds u c)).coeff (exponent i j) =
      jet ds z u c i j := by
  induction ds with
  | nil => simp [tablePolynomial, jet]
  | cons t ts ih =>
      simp only [tablePolynomial, jet, map_add, MvPolynomial.coeff_add,
        coeff_shifted_term, ih]

/-- The frozen 37F jet is the actual translated derivation's coefficient. -/
theorem jet_eq (ds : List Term) (z : Params) (u : ℕ → ℂ) (c : Fin 2) (i j : ℕ) :
    ((pointTranslate (pointOf z) (tableField ds u)) (MvPolynomial.X c)).coeff
      (exponent i j) = jet ds z u c.val i j := by
  rw [pointTranslate_X, tableField_X, coeff_shifted_table]

/-- Any actual lower Taylor vanishing implies the 37F vanishing condition. -/
theorem lowerTaylor_of_leading (ds : List Term) (z : Params) (u : ℕ → ℂ)
    (d : ℕ) (H : PlaneDerivation)
    (h : HasLeadingAt (pointOf z) (tableField ds u) d H) :
    LowerTaylor (jet ds z u) d := by
  intro c i j hc hij
  let v : Fin 2 := ⟨c,hc⟩
  have hlead : HasLeading (pointTranslate (pointOf z) (tableField ds u)) d H := h
  have hh := congrArg (fun D : PlaneDerivation =>
    (D (MvPolynomial.X v)).coeff (exponent i j)) (hlead.1 (i+j) hij)
  rw [taylorComponent_X, MvPolynomial.coeff_homogeneousComponent,
    exponent_degree, if_pos rfl, jet_eq] at hh
  simpa [v] using hh

/-- The coefficient of the actual dehomogenized head equals the table jet. -/
theorem head_coefficients (ds : List Term) (z : Params) (u : ℕ → ℂ)
    (F : HomogeneousField)
    (h : HasLeadingAt (pointOf z) (tableField ds u) (F.val.mu+1) F.val.toDerivation)
    (i : ℕ) (hi : i ≤ F.val.mu+1) :
    jet ds z u 0 i (F.val.mu+1-i) = F.val.p.coeff i ∧
    jet ds z u 1 i (F.val.mu+1-i) = F.val.q.coeff i := by
  let d := F.val.mu+1
  have hlead : HasLeading (pointTranslate (pointOf z) (tableField ds u)) d F.val.toDerivation := h
  have hsum : i + (d-i) = d := by omega
  constructor
  · have hh := congrArg (fun D : PlaneDerivation =>
      (D (MvPolynomial.X 0)).coeff (exponent i (d-i))) hlead.2.1
    rw [taylorComponent_X, MvPolynomial.coeff_homogeneousComponent,
      exponent_degree, if_pos hsum, jet_eq, ChartField.toDerivation_X0,
      Polynomial.coeff_homogenize, exponent_zero, exponent_one,
      if_pos (show i+(d-i)=F.val.mu+1 from hsum)] at hh
    exact hh
  · have hh := congrArg (fun D : PlaneDerivation =>
      (D (MvPolynomial.X 1)).coeff (exponent i (d-i))) hlead.2.1
    rw [taylorComponent_X, MvPolynomial.coeff_homogeneousComponent,
      exponent_degree, if_pos hsum, jet_eq, ChartField.toDerivation_X1,
      Polynomial.coeff_homogenize, exponent_zero, exponent_one,
      if_pos (show i+(d-i)=F.val.mu+1 from hsum)] at hh
    exact hh

theorem hasseSum_as_sum (J : ℕ → ℕ → ℕ → ℂ) (d c k : ℕ) (s : ℂ) (n : ℕ) :
    hasseSum J d c k s n = ∑ i ∈ Finset.range (n+1), hasseTerm J d c k s i := by
  induction n with
  | zero => simp [hasseSum]
  | succ n ih => rw [hasseSum, Finset.sum_range_succ, ih]

/-- Coefficients of the composition with X+s, not a numerical approximation. -/
theorem hasseSum_eq_comp (J : ℕ → ℕ → ℕ → ℂ) (d c k : ℕ) (s : ℂ)
    (P : Polynomial ℂ) (hdeg : P.natDegree ≤ d)
    (hJ : ∀ i ≤ d, J c i (d-i) = P.coeff i) :
    hasseSum J d c k s d = (P.comp (Polynomial.X + Polynomial.C s)).coeff k := by
  classical
  have hP : P = ∑ i ∈ Finset.range (d+1), Polynomial.C (P.coeff i) * Polynomial.X^i := by
    exact Polynomial.as_sum_range_C_mul_X_pow' P (by omega)
  have hcomp := congrArg (fun Q : Polynomial ℂ => Q.comp (Polynomial.X + Polynomial.C s)) hP
  simp only [Polynomial.sum_comp, Polynomial.C_mul_comp, Polynomial.X_pow_comp] at hcomp
  -- Isolate coefficient extraction from the composition and the Hasse formula.
  -- Use only additivity of coeff, rather than a version-specific sum rewrite.
  let T : ℕ → Polynomial ℂ := fun i =>
    Polynomial.C (P.coeff i) * (Polynomial.X + Polynomial.C s)^i
  have hcoeff (S : Finset ℕ) :
      (∑ i ∈ S, T i).coeff k = ∑ i ∈ S, (T i).coeff k := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
        simp only [Finset.sum_insert hi, Polynomial.coeff_add, ih]
  have hshift : P.comp (Polynomial.X + Polynomial.C s) =
      ∑ i ∈ Finset.range (d+1), T i := hcomp
  calc
    hasseSum J d c k s d = ∑ i ∈ Finset.range (d+1), hasseTerm J d c k s i :=
      hasseSum_as_sum J d c k s d
    _ = ∑ i ∈ Finset.range (d+1), (T i).coeff k := by
      apply Finset.sum_congr rfl
      intro i hi
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      change hasseTerm J d c k s i =
        (Polynomial.C (P.coeff i) * (Polynomial.X + Polynomial.C s)^i).coeff k
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
      by_cases hk : k ≤ i
      · simp [hasseTerm, hk, hid, hJ i hid] <;> ring
      · have hz : i.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hasseTerm, hk, hid, hz]
    _ = (∑ i ∈ Finset.range (d+1), T i).coeff k :=
      (hcoeff (Finset.range (d+1))).symm
    _ = (P.comp (Polynomial.X + Polynomial.C s)).coeff k :=
      congrArg (fun Q : Polynomial ℂ => Q.coeff k) hshift.symm

/-- Both projective charts, at every index including the final second coordinate. -/
theorem chart_eq_coefficients (ds : List Term) (z : Params) (u : ℕ → ℂ)
    (F : HomogeneousField) (inf : Bool)
    (h : HasLeadingAt (pointOf z) (tableField ds u) (F.val.mu+1) F.val.toDerivation)
    (k : ℕ) :
    chart (jet ds z u) z.s inf (F.val.mu+1) k 0 =
      (HomogeneousField.chartAt F (lineOf z inf)).p.coeff k ∧
    chart (jet ds z u) z.s inf (F.val.mu+1) k 1 =
      (HomogeneousField.chartAt F (lineOf z inf)).second.coeff k := by
  let d := F.val.mu+1
  let J := jet ds z u
  have hp : ∀ i ≤ d, J 0 i (d-i) = F.val.p.coeff i :=
    fun i hi => (head_coefficients ds z u F h i hi).1
  have hq : ∀ i ≤ d, J 1 i (d-i) = F.val.q.coeff i :=
    fun i hi => (head_coefficients ds z u F h i hi).2
  have hpdeg : F.val.p.natDegree ≤ d := F.property.1
  have hqdeg : F.val.q.natDegree ≤ d := F.property.2
  cases inf with
  | false =>
      constructor
      · change hasseSum J d 0 k z.s d - z.s * hasseSum J d 1 k z.s d =
          (F.val.translate z.s).p.coeff k
        rw [hasseSum_eq_comp J d 0 k z.s F.val.p F.property.1 hp,
          hasseSum_eq_comp J d 1 k z.s F.val.q F.property.2 hq]
        simp only [ChartField.translate, Polynomial.sub_comp, Polynomial.C_mul_comp,
          Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      · change (if k = 0 then 0 else hasseSum J d 1 (k-1) z.s d) =
          (Polynomial.X * (F.val.q.comp (Polynomial.X + Polynomial.C z.s))).coeff k
        cases k with
        | zero => simp [Polynomial.coeff_X_mul_zero]
        | succ n =>
            simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one, Polynomial.coeff_X_mul]
            exact hasseSum_eq_comp J d 1 n z.s F.val.q F.property.2 hq
  | true =>
      constructor
      · change (if k ≤ d then J 1 (d-k) k else 0) = (Polynomial.reflect d F.val.q).coeff k
        rw [Polynomial.coeff_reflect]
        by_cases hk : k ≤ d
        · rw [if_pos hk, Polynomial.revAt_le hk]
          have hh := hq (d-k) (Nat.sub_le _ _)
          simpa only [show d-(d-k)=k by omega] using hh
        · rw [if_neg hk, Polynomial.revAt_eq_self_of_lt (by omega : d < k)]
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · change (if 0 < k ∧ k ≤ d+1 then J 0 (d+1-k) (k-1) else 0) =
          (Polynomial.X * Polynomial.reflect d F.val.p).coeff k
        cases k with
        | zero => simp [Polynomial.coeff_X_mul_zero]
        | succ n =>
            rw [Polynomial.coeff_X_mul, Polynomial.coeff_reflect]
            by_cases hn : n ≤ d
            · rw [if_pos (by omega : 0 < n+1 ∧ n+1 ≤ d+1), Polynomial.revAt_le hn]
              have hh := hp (d-n) (Nat.sub_le _ _)
              simpa only [show d+1-(n+1)=d-n by omega,
                show n+1-1=n by omega, show d-(d-n)=n by omega] using hh
            · rw [if_neg (by omega : ¬ (0 < n+1 ∧ n+1 ≤ d+1)),
                Polynomial.revAt_eq_self_of_lt (by omega : d < n)]
              exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- The actual lowest chart index supplies all coefficient-model premises. -/
theorem leading_symbol_data (ds : List Term) (z : Params) (u : ℕ → ℂ)
    (F : HomogeneousField) (inf : Bool)
    (h : HasLeadingAt (pointOf z) (tableField ds u) (F.val.mu+1) F.val.toDerivation) :
    let C := HomogeneousField.chartAt F (lineOf z inf)
    LowerTaylor (jet ds z u) (F.val.mu+1) ∧
    LowerChart (jet ds z u) z.s inf (F.val.mu+1) C.lowestIndex ∧
    symbolCoords ds z u inf (F.val.mu+1) C.lowestIndex = (C.symbol.uy,C.symbol.uz) := by
  dsimp only
  let C := HomogeneousField.chartAt F (lineOf z inf)
  have hc (i : ℕ) := chart_eq_coefficients ds z u F inf h i
  refine ⟨lowerTaylor_of_leading ds z u _ _ h, ?_, ?_⟩
  · intro i hi
    have hz := C.coefficients_below hi
    exact ⟨(hc i).1.trans hz.1, (hc i).2.trans hz.2⟩
  · exact Prod.ext (hc C.lowestIndex).1 (hc C.lowestIndex).2

/-- The old geometry implies the exact frozen coefficient predicate. -/
theorem witnessAt_of_leading_pair (ds : List Term) (z : Params) (inf : Bool)
    (F G : HomogeneousField)
    (hF : HasLeadingAt (pointOf z) (tableField ds z.left) (F.val.mu+1) F.val.toDerivation)
    (hG : HasLeadingAt (pointOf z) (tableField ds z.right) (G.val.mu+1) G.val.toDerivation)
    (hw : Closure.Plane.Symbol.Witness
      (HomogeneousField.chartAt F (lineOf z inf)).symbol
      (HomogeneousField.chartAt G (lineOf z inf)).symbol) :
    NegativeCover.WitnessAt ds z inf (F.val.mu+1)
      (HomogeneousField.chartAt F (lineOf z inf)).lowestIndex (G.val.mu+1)
      (HomogeneousField.chartAt G (lineOf z inf)).lowestIndex := by
  let A := HomogeneousField.chartAt F (lineOf z inf)
  let B := HomogeneousField.chartAt G (lineOf z inf)
  obtain ⟨ha,hca,hsa⟩ := leading_symbol_data ds z z.left F inf hF
  obtain ⟨hb,hcb,hsb⟩ := leading_symbol_data ds z z.right G inf hG
  exact witnessAt_of_symbols ds z inf _ _ _ _ A.symbol B.symbol
    (by simp [A]) rfl (by simp [B]) rfl ha hb hca hcb hsa hsb hw

/-- Every actual complex point, pair of combinations and line is represented. -/
theorem localWitness_to_coefficient (ds : List Term) (p : Fin 2 → ℂ) (u v : ℕ → ℂ)
    (h : LocalWitness p (tableField ds u) (tableField ds v)) :
    ∃ (z : Params) (inf : Bool) (d k e l : ℕ), 2 ≤ d ∧ 2 ≤ e ∧
      NegativeCover.WitnessAt ds z inf d k e l := by
  obtain ⟨F,G,line,hF,hG,hw⟩ := h
  let z : Params := ⟨p 0,p 1,line.getD 0,u,v⟩
  let inf : Bool := line.isNone
  have hp : pointOf z = p := by
    funext i
    fin_cases i <;> simp [pointOf,z]
  have hl : lineOf z inf = line := by cases line <;> rfl
  have hF' : HasLeadingAt (pointOf z) (tableField ds z.left) (F.val.mu+1) F.val.toDerivation := by
    rw [hp]
    exact hF
  have hG' : HasLeadingAt (pointOf z) (tableField ds z.right) (G.val.mu+1) G.val.toDerivation := by
    rw [hp]
    exact hG
  have hw' : Closure.Plane.Symbol.Witness
      (HomogeneousField.chartAt F (lineOf z inf)).symbol
      (HomogeneousField.chartAt G (lineOf z inf)).symbol := by
    -- Expose the inherited geometric predicate before rewriting the line.
    change Closure.Plane.Symbol.Witness
      (HomogeneousField.chartAt F line).symbol
      (HomogeneousField.chartAt G line).symbol at hw
    rw [hl]
    exact hw
  refine ⟨z,inf,F.val.mu+1,_,G.val.mu+1,_,?_,?_,witnessAt_of_leading_pair ds z inf F G hF' hG' hw'⟩
  · have := F.val.mu_pos; omega
  · have := G.val.mu_pos; omega

/-- Negative certificates now refute actual geometric witnesses for combinations. -/
theorem no_localWitness_of_no_coefficient (ds : List Term)
    (h : ∀ (z : Params) (inf : Bool) (d k e l : ℕ), 2 ≤ d → 2 ≤ e →
      ¬ NegativeCover.WitnessAt ds z inf d k e l)
    (p : Fin 2 → ℂ) (u v : ℕ → ℂ) :
    ¬ LocalWitness p (tableField ds u) (tableField ds v) := by
  intro hw
  obtain ⟨z,inf,d,k,e,l,hd,he,hc⟩ := localWitness_to_coefficient ds p u v hw
  exact h z inf d k e l hd he hc

/-- The decoder is genuinely linear; this prevents dropping any span elements. -/
theorem tablePolynomial_add (ds : List Term) (u v : ℕ → ℂ) (c : ℕ) :
    tablePolynomial ds (u+v) c = tablePolynomial ds u c + tablePolynomial ds v c := by
  induction ds with
  | nil => simp [tablePolynomial]
  | cons t ts ih =>
      have ht : termPolynomial t (u+v) c = termPolynomial t u c + termPolynomial t v c := by
        by_cases hc : t.component = c
        · simp only [termPolynomial, if_pos hc, Pi.add_apply, mul_add, complexMonomial, map_add, add_mul]
        · simp [termPolynomial, hc]
      simp only [tablePolynomial, ht, ih]
      abel

theorem tablePolynomial_smul (ds : List Term) (a : ℂ) (u : ℕ → ℂ) (c : ℕ) :
    tablePolynomial ds (a • u) c = MvPolynomial.C a * tablePolynomial ds u c := by
  induction ds with
  | nil => simp [tablePolynomial]
  | cons t ts ih =>
      have ht : termPolynomial t (a • u) c = MvPolynomial.C a * termPolynomial t u c := by
        by_cases hc : t.component = c
        · simp only [termPolynomial, if_pos hc, Pi.smul_apply, smul_eq_mul, complexMonomial, map_mul]
          ring
        · simp [termPolynomial,hc]
      simp only [tablePolynomial, ht, ih, mul_add]

def decode (ds : List Term) : (ℕ → ℂ) →ₗ[ℂ] PlaneDerivation where
  toFun := tableField ds
  map_add' u v := by
    apply MvPolynomial.derivation_ext
    intro i
    change tableField ds (u+v) (MvPolynomial.X i) =
      (tableField ds u + tableField ds v) (MvPolynomial.X i)
    simp only [Derivation.add_apply, tableField_X, tablePolynomial_add]
  map_smul' a u := by
    apply MvPolynomial.derivation_ext
    intro i
    change tableField ds (a • u) (MvPolynomial.X i) =
      (a • tableField ds u) (MvPolynomial.X i)
    simp only [Derivation.smul_apply, tableField_X]
    -- Keep the Pi scalar action intact until the table linearity lemma is used.
    calc
      tablePolynomial ds (a • u) i.val = MvPolynomial.C a * tablePolynomial ds u i.val :=
        tablePolynomial_smul ds a u i.val
      _ = a • tablePolynomial ds u i.val := by
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- The slot field is a single generator; missing slots are zero. -/
def slotField (ds : List Term) (n : ℕ) : PlaneDerivation :=
  tableField ds (fun k => if k = n then 1 else 0)

def tableSpan (ds : List Term) : Submodule ℂ PlaneDerivation :=
  Submodule.span ℂ (Set.range (slotField ds))

theorem tableSpan_le_range (ds : List Term) : tableSpan ds ≤ (decode ds).range := by
  apply Submodule.span_le.mpr
  rintro D ⟨n,rfl⟩
  exact ⟨fun k => if k = n then 1 else 0, rfl⟩

theorem span_element_is_combination (ds : List Term) (D : PlaneDerivation)
    (hD : D ∈ tableSpan ds) : ∃ u : ℕ → ℂ, tableField ds u = D := by
  have h := tableSpan_le_range ds hD
  change ∃ u : ℕ → ℂ, decode ds u = D at h
  rcases h with ⟨u,hu⟩
  exact ⟨u,hu⟩

/-- Final negative conclusion for the span of all decoded input slots. -/
theorem no_localWitness_span (ds : List Term)
    (h : ∀ (z : Params) (inf : Bool) (d k e l : ℕ), 2 ≤ d → 2 ≤ e →
      ¬ NegativeCover.WitnessAt ds z inf d k e l)
    (p : Fin 2 → ℂ) (D E : PlaneDerivation)
    (hD : D ∈ tableSpan ds) (hE : E ∈ tableSpan ds) : ¬ LocalWitness p D E := by
  obtain ⟨u,hu⟩ := span_element_is_combination ds D hD
  obtain ⟨v,hv⟩ := span_element_is_combination ds E hE
  rw [← hu, ← hv]
  exact no_localWitness_of_no_coefficient ds h p u v

end
end Closure.Plane.C1.NegativeCover.Geometry
