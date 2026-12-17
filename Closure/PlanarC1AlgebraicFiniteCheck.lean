module

public import Closure.PlanarC1AlgebraicQuotient
public import Closure.PlaneC1NegativeGeometry
public import Closure.PlaneC1AlgebraicDirection
public import Closure.PlanarC1TaylorData
public import Closure.PlanarC1FiniteSymbolBridge
public import Closure.PlanarUnifiedCertificate

@[expose] public section

/-! # Finite arithmetic data for algebraic C1 directions

Every stored field is rational polynomial or integer data. Divisibility
identities certify vanishing chart coefficients, Bezout identities certify
nonvanishing, and the checked integer annihilator excludes all resonances.
-/
namespace Closure.PlanarC1AlgebraicFiniteCheck

open Polynomial
open Closure.Plane
open Closure.Plane.C1
open Closure.PlanarC1AlgebraicQuotient
open Closure.PlanarPolynomial (FieldData)
open Closure.PlanarC1 (Word eval)
open scoped BigOperators

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

structure Data where
  x : ℚ
  y : ℚ
  d : ℕ
  e : ℕ
  k : ℕ
  l : ℕ
  inf : Bool
  defining : Polynomial ℚ
  lowerFirst : List (Polynomial ℚ × Polynomial ℚ)
  lowerSecond : List (Polynomial ℚ × Polynomial ℚ)
  bracketSecond : Bool
  bracketBezout : BezoutData
  resonance : ResonanceData

/-- A Hasse coefficient expressed as a polynomial in the direction parameter. -/
def hasseTermQ (p : QP) (d k i : ℕ) : QP :=
  if k ≤ i ∧ i ≤ d then
    ExecutablePolynomial.monomial (i-k) (p.coeff i * (Nat.choose i k : ℚ))
  else ExecutablePolynomial.zero

def hasseSumQ (p : QP) (d k : ℕ) : ℕ → QP
  | 0 => hasseTermQ p d k 0
  | n+1 => ExecutablePolynomial.add (hasseSumQ p d k n) (hasseTermQ p d k (n+1))

/-- Exact chart coefficient polynomials; `inf` is the chart at infinity. -/
def chartY (p q : QP) (d k : ℕ) (inf : Bool) : QP :=
  if inf then ExecutablePolynomial.monomial 0 (if k ≤ d then q.coeff (d-k) else 0)
  else ExecutablePolynomial.sub (hasseSumQ p d k d)
    (ExecutablePolynomial.mul (ExecutablePolynomial.monomial 1 1) (hasseSumQ q d k d))

def chartZ (p q : QP) (d k : ℕ) (inf : Bool) : QP :=
  if inf then ExecutablePolynomial.monomial 0
    (if 0 < k ∧ k ≤ d+1 then p.coeff (d+1-k) else 0)
  else if k = 0 then ExecutablePolynomial.zero else hasseSumQ q d (k-1) d

def chartPair (p q : QP) (d k : ℕ) (inf : Bool) : QP × QP :=
  (chartY p q d k inf, chartZ p q d k inf)

def kappaQ (A : QP × QP) (d k : ℕ) : QP :=
  ExecutablePolynomial.add
    (ExecutablePolynomial.mul A.1 (ExecutablePolynomial.monomial 0 ((k : ℚ)-1)))
    (ExecutablePolynomial.mul A.2 (ExecutablePolynomial.monomial 0 ((d : ℚ)-(k : ℚ))))

def bracketQ (A B : QP × QP) (d k e l : ℕ) : QP × QP :=
  (ExecutablePolynomial.sub (ExecutablePolynomial.mul (kappaQ A e l) B.1)
    (ExecutablePolynomial.mul (kappaQ B d k) A.1),
   ExecutablePolynomial.sub (ExecutablePolynomial.mul (kappaQ A e l) B.2)
    (ExecutablePolynomial.mul (kappaQ B d k) A.2))

def lowerCheck (f p q : QP) (d k : ℕ) (inf : Bool) (qs : List (QP × QP)) : Bool :=
  (List.range k).all (fun j =>
    eqCheck (chartY p q d j inf)
      (ExecutablePolynomial.mul f (qs.getD j (ExecutablePolynomial.zero,ExecutablePolynomial.zero)).1) &&
    eqCheck (chartZ p q d j inf)
      (ExecutablePolynomial.mul f (qs.getD j (ExecutablePolynomial.zero,ExecutablePolynomial.zero)).2))

def goodCheck (f : QP) (A B : QP × QP) (d k e l : ℕ)
    (second : Bool) (b : BezoutData) (r : ResonanceData) : Bool :=
  b.check f (if second then (bracketQ A B d k e l).2 else (bracketQ A B d k e l).1) &&
    r.check f (kappaQ A e l) (kappaQ A d k)


/-- Rational chart coefficients of the actual translated homogeneous head. -/
def chartInput (point : ℚ × ℚ) (D : FieldData) (d : ℕ) : QP × QP :=
  let H := PlanarC1TaylorData.headField d (PlanarC1TaylorData.translateField point D)
  (PlanarC1TaylorData.dehom H.p,PlanarC1TaylorData.dehom H.q)

/-- A finite C1 verifier attached to literal words in the original input. -/
def check (ds : List FieldData) (u v : Word (Fin ds.length)) (q : Data) : Bool :=
  let point := (q.x,q.y)
  let P := chartInput point (eval ds u) q.d
  let Q := chartInput point (eval ds v) q.e
  let A := chartPair P.1 P.2 q.d q.k q.inf
  let B := chartPair Q.1 Q.2 q.e q.l q.inf
  decide (2 ≤ q.d ∧ 2 ≤ q.e ∧ 0 < q.defining.natDegree) &&
    (PlanarC1TaylorData.leadingCheck point (eval ds u) q.d &&
     (PlanarC1TaylorData.leadingCheck point (eval ds v) q.e &&
      (lowerCheck q.defining P.1 P.2 q.d q.k q.inf q.lowerFirst &&
       (lowerCheck q.defining Q.1 Q.2 q.e q.l q.inf q.lowerSecond &&
        goodCheck q.defining A B q.d q.k q.e q.l q.bracketSecond q.bracketBezout q.resonance))))

noncomputable section

/-- Exact interpretation of the Hasse coefficient code. -/
theorem hasseTermQ_eval (p : QP) (d k i : ℕ) (z : ℂ) :
    aeval z (hasseTermQ p d k i) =
      NegativeCover.hasseTerm (fun _ i _ => (p.coeff i : ℂ)) d 0 k z i := by
  by_cases h : k ≤ i ∧ i ≤ d <;>
    simp [hasseTermQ,NegativeCover.hasseTerm,h,← Polynomial.C_mul_X_pow_eq_monomial,mul_assoc]

theorem hasseSumQ_eval (p : QP) (d k n : ℕ) (z : ℂ) :
    aeval z (hasseSumQ p d k n) =
      NegativeCover.hasseSum (fun _ i _ => (p.coeff i : ℂ)) d 0 k z n := by
  induction n with
  | zero => exact hasseTermQ_eval p d k 0 z
  | succ n ih => simp only [hasseSumQ,ExecutablePolynomial.add_eq,map_add,
      ih,hasseTermQ_eval,NegativeCover.hasseSum]

theorem hasseSumQ_eval_comp (p : QP) (d k : ℕ) (z : ℂ)
    (hp : (p.map (algebraMap ℚ ℂ)).natDegree ≤ d) :
    aeval z (hasseSumQ p d k d) =
      ((p.map (algebraMap ℚ ℂ)).comp (X + C z)).coeff k := by
  rw [hasseSumQ_eval]
  apply NegativeCover.Geometry.hasseSum_eq_comp _ d 0 k z _ hp
  intro i _
  simp

/-- The finite coefficient formula denotes the actual chart in both orientations. -/
theorem chartPair_eval (F : HomogeneousField) (p q : QP)
    (hp : F.val.p = p.map (algebraMap ℚ ℂ))
    (hq : F.val.q = q.map (algebraMap ℚ ℂ))
    (d k : ℕ) (hd : F.val.mu+1 = d) (z : ℂ) (inf : Bool) :
    (aeval z (chartY p q d k inf), aeval z (chartZ p q d k inf)) =
      ((HomogeneousField.chartAt F (if inf then none else some z)).p.coeff k,
       (HomogeneousField.chartAt F (if inf then none else some z)).second.coeff k) := by
  have hpd : (p.map (algebraMap ℚ ℂ)).natDegree ≤ d := by
    rw [← hp,← hd]
    exact F.property.1
  have hqd : (q.map (algebraMap ℚ ℂ)).natDegree ≤ d := by
    rw [← hq,← hd]
    exact F.property.2
  have hpn : p.natDegree ≤ d := by simpa using hpd
  have hqn : q.natDegree ≤ d := by simpa using hqd
  cases inf with
  | false =>
      apply Prod.ext
      · simp only [chartY,Bool.false_eq_true,ite_false,ExecutablePolynomial.sub_eq,
          ExecutablePolynomial.mul_eq,ExecutablePolynomial.monomial_eq,
          Polynomial.monomial_one_one_eq_X, map_sub,map_mul,Polynomial.aeval_X,
          hasseSumQ_eval_comp p d k z hpd,hasseSumQ_eval_comp q d k z hqd]
        rw [← hp,← hq]
        simp [HomogeneousField.chartAt,ChartField.translate,Polynomial.sub_comp,
          Polynomial.coeff_sub,Polynomial.coeff_C_mul]
      · cases k with
        | zero => simp [chartZ,HomogeneousField.chartAt,ChartField.translate,ChartField.second]
        | succ k =>
            simp only [chartZ,Bool.false_eq_true,ite_false,Nat.succ_ne_zero,
              Nat.succ_sub_one,hasseSumQ_eval_comp q d k z hqd]
            rw [← hq]
            simp [HomogeneousField.chartAt,ChartField.translate,ChartField.second,Polynomial.coeff_X_mul]
  | true =>
      apply Prod.ext
      · simp only [chartY,ite_true,ExecutablePolynomial.monomial_eq,Polynomial.monomial_zero_left,
          Polynomial.aeval_C]
        change _ = (Polynomial.reflect (F.val.mu+1) F.val.q).coeff k
        rw [hd,Polynomial.coeff_reflect]
        by_cases hk : k ≤ d
        · rw [ite_eq_left hk,Polynomial.revAt_le hk,hq,Polynomial.coeff_map]
        · rw [ite_eq_right hk,Polynomial.revAt_eq_self_of_lt (by omega),hq]
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show q.natDegree < k from lt_of_le_of_lt hqn (by omega))]
      · cases k with
        | zero => simp [chartZ,HomogeneousField.chartAt,ChartField.second]
        | succ k =>
            simp only [chartZ,ite_true,ExecutablePolynomial.monomial_eq,Polynomial.monomial_zero_left,
              Polynomial.aeval_C]
            change _ = (X * Polynomial.reflect (F.val.mu+1) F.val.p).coeff (k+1)
            rw [Polynomial.coeff_X_mul,hd,Polynomial.coeff_reflect]
            by_cases hk : k ≤ d
            · rw [ite_eq_left (by omega : 0 < k+1 ∧ k+1 ≤ d+1),Polynomial.revAt_le hk,hp,
                Polynomial.coeff_map]
              simp only [Nat.add_sub_add_right]
            · rw [ite_eq_right (by omega : ¬ (0 < k+1 ∧ k+1 ≤ d+1)),
                Polynomial.revAt_eq_self_of_lt (by omega),hp]
              simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < k from lt_of_le_of_lt hpn (by omega))]

@[simp] theorem kappaQ_eval (A : QP × QP) (d k : ℕ) (z : ℂ) :
    aeval z (kappaQ A d k) =
      NegativeCover.rawKappa (aeval z A.1,aeval z A.2) d k := by
  simp [kappaQ,NegativeCover.rawKappa,Polynomial.monomial_zero_left]

@[simp] theorem bracketQ_eval (A B : QP × QP) (d k e l : ℕ) (z : ℂ) :
    (aeval z (bracketQ A B d k e l).1,aeval z (bracketQ A B d k e l).2) =
      NegativeCover.rawBracket (aeval z A.1,aeval z A.2)
        (aeval z B.1,aeval z B.2) d k e l := by
  simp [bracketQ,NegativeCover.rawBracket]

/-- Each checked quotient identity forces a vanished lower chart coefficient. -/
theorem lowerCheck_sound (f p q : QP) (d k : ℕ) (inf : Bool) (qs : List (QP × QP))
    (h : lowerCheck f p q d k inf qs = true) (z : ℂ) (hz : aeval z f = 0) :
    ∀ j : ℕ, j < k → aeval z (chartY p q d j inf) = 0 ∧
      aeval z (chartZ p q d j inf) = 0 := by
  intro j hj
  have hh := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  obtain ⟨hy,hz'⟩ := Bool.and_eq_true_iff.mp hh
  have heY := eqCheck_iff _ _ |>.mp hy
  have heZ := eqCheck_iff _ _ |>.mp hz'
  constructor
  · rw [heY,ExecutablePolynomial.mul_eq,map_mul,hz,zero_mul]
  · rw [heZ,ExecutablePolynomial.mul_eq,map_mul,hz,zero_mul]

/-- Minimal-polynomial divisibility supplies finite witnesses for every
vanished coefficient in the checked finite prefix. -/
theorem lowerCheck_complete (z : ℂ) (p q : QP) (d k : ℕ) (inf : Bool)
    (h : ∀ j : ℕ, j < k → aeval z (chartY p q d j inf) = 0 ∧
      aeval z (chartZ p q d j inf) = 0) :
    ∃ qs : List (QP × QP), lowerCheck (minpoly ℚ z) p q d k inf qs = true := by
  classical
  choose ys hys using fun j : Fin k => minpoly.dvd ℚ z (h j.val j.isLt).1
  choose zs hzs using fun j : Fin k => minpoly.dvd ℚ z (h j.val j.isLt).2
  let qs : List (QP × QP) := List.ofFn (fun j : Fin k => (ys j,zs j))
  refine ⟨qs,List.all_eq_true.mpr ?_⟩
  intro j hj
  have hj' : j < k := List.mem_range.mp hj
  have hget : qs.getD j (ExecutablePolynomial.zero,ExecutablePolynomial.zero) =
      (ys ⟨j,hj'⟩,zs ⟨j,hj'⟩) := by
    simp [qs,List.getD_eq_getElem?_getD,hj']
  simp only [Bool.and_eq_true,eqCheck_iff,ExecutablePolynomial.mul_eq,hget]
  exact ⟨hys ⟨j,hj'⟩,hzs ⟨j,hj'⟩⟩

/-- Checked algebraic arithmetic yields the exact raw symbol witness at
every root, even when the supplied defining polynomial is reducible. -/
theorem goodCheck_sound (f : QP) (A B : QP × QP) (d k e l : ℕ)
    (second : Bool) (b : BezoutData) (r : ResonanceData)
    (h : goodCheck f A B d k e l second b r = true)
    (z : ℂ) (hz : aeval z f = 0) :
    NegativeCover.RawGood (aeval z A.1,aeval z A.2) (aeval z B.1,aeval z B.2) d k e l := by
  obtain ⟨hb,hr⟩ := Bool.and_eq_true_iff.mp h
  have hn := b.nonzero_at_root _ _ hb z hz
  have hres := r.sound _ _ _ hr z hz
  constructor
  · have he := bracketQ_eval A B d k e l z
    cases second with
    | false =>
        left
        simpa only [Bool.false_eq_true,ite_false,← congrArg Prod.fst he] using hn
    | true =>
        right
        simpa only [ite_true,← congrArg Prod.snd he] using hn
  · simpa only [kappaQ_eval] using hres

/-- Nonvanishing and nonresonance at an algebraic direction have finite
Bezout and integer-annihilator certificates. -/
theorem goodCheck_complete (z : ℂ) (hz : IsAlgebraic ℚ z)
    (A B : QP × QP) (d k e l : ℕ)
    (h : NegativeCover.RawGood (aeval z A.1,aeval z A.2)
      (aeval z B.1,aeval z B.2) d k e l) :
    ∃ (second : Bool) (b : BezoutData) (r : ResonanceData),
      goodCheck (minpoly ℚ z) A B d k e l second b r = true := by
  have hres : ∀ j : ℕ, aeval z (kappaQ A e l) + (j : ℂ) * aeval z (kappaQ A d k) ≠ 0 := by
    simpa only [kappaQ_eval] using h.2
  obtain ⟨r,hr⟩ := exists_resonance_data z hz (kappaQ A e l) (kappaQ A d k) hres
  have he := bracketQ_eval A B d k e l z
  rcases h.1 with hy | hz'
  · have hny : aeval z (bracketQ A B d k e l).1 ≠ 0 := by
      simpa only [← congrArg Prod.fst he] using hy
    obtain ⟨b,hb⟩ := exists_bezout_minpoly z hz (bracketQ A B d k e l).1 hny
    exact ⟨false,b,r,by simp [goodCheck,hb,hr]⟩
  · have hnz : aeval z (bracketQ A B d k e l).2 ≠ 0 := by
      simpa only [← congrArg Prod.snd he] using hz'
    obtain ⟨b,hb⟩ := exists_bezout_minpoly z hz (bracketQ A B d k e l).2 hnz
    exact ⟨true,b,r,by simp [goodCheck,hb,hr]⟩

/-- The stored chart input denotes the chart of the actual rational head. -/
theorem chartInput_sound (point : ℚ × ℚ) (D : FieldData) (d : ℕ)
    (F : HomogeneousField)
    (hF : F.val.toDerivation = complexField
      (PlanarC1TaylorData.headField d (PlanarC1TaylorData.translateField point D)).value) :
    F.val.p = (chartInput point D d).1.map (algebraMap ℚ ℂ) ∧
    F.val.q = (chartInput point D d).2.map (algebraMap ℚ ℂ) := by
  constructor
  · rw [← ChartField.dehom_toDerivation_X0 F.val F.property,hF]
    simp only [complexField,Generic.coefficientMap_X,FieldData.value_x,chartInput]
    exact (PlanarC1TaylorData.dehom_map _).symm
  · rw [← ChartField.dehom_toDerivation_X1 F.val F.property,hF]
    simp only [complexField,Generic.coefficientMap_X,FieldData.value_y,chartInput]
    exact (PlanarC1TaylorData.dehom_map _).symm

/-- Any nonconstant rational polynomial has a complex root; the verifier
uses only its degree, with no asserted root or irreducibility proof. -/
theorem defining_has_root (f : QP) (hf : 0 < f.natDegree) :
    ∃ z : ℂ, aeval z f = 0 := by
  have hdeg : (f.map (algebraMap ℚ ℂ)).degree ≠ 0 := by
    apply ne_of_gt
    apply Polynomial.natDegree_pos_iff_degree_pos.mp
    simpa using hf
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (f.map (algebraMap ℚ ℂ)) hdeg
  exact ⟨z,by simpa only [Polynomial.IsRoot,Polynomial.eval_map,Polynomial.aeval_def] using hz⟩

/-- An accepted finite C1 calculation proves an actual local witness for
the same input words and the stored rational affine point. -/
theorem check_localWitness (ds : List FieldData) (u v : Word (Fin ds.length))
    (q : Data) (hc : check ds u v q = true) :
    LocalWitness (complexPoint ![q.x,q.y])
      (complexField (eval ds u).value) (complexField (eval ds v).value) := by
  let point : ℚ × ℚ := (q.x,q.y)
  let P := chartInput point (eval ds u) q.d
  let Q := chartInput point (eval ds v) q.e
  let A := chartPair P.1 P.2 q.d q.k q.inf
  let B := chartPair Q.1 Q.2 q.e q.l q.inf
  have hh : (2 ≤ q.d ∧ 2 ≤ q.e ∧ 0 < q.defining.natDegree) ∧
      PlanarC1TaylorData.leadingCheck point (eval ds u) q.d = true ∧
      PlanarC1TaylorData.leadingCheck point (eval ds v) q.e = true ∧
      lowerCheck q.defining P.1 P.2 q.d q.k q.inf q.lowerFirst = true ∧
      lowerCheck q.defining Q.1 Q.2 q.e q.l q.inf q.lowerSecond = true ∧
      goodCheck q.defining A B q.d q.k q.e q.l q.bracketSecond q.bracketBezout q.resonance = true := by
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq,point,P,Q,A,B] using hc
  obtain ⟨⟨hd,he,hf⟩,hD,hE,hL,hM,hG⟩ := hh
  obtain ⟨z,hz⟩ := defining_has_root q.defining hf
  obtain ⟨F,hdF,hF⟩ := PlanarC1TaylorData.leadingCheck_charts point (eval ds u) q.d hd hD
  obtain ⟨G,heG,hGG⟩ := PlanarC1TaylorData.leadingCheck_charts point (eval ds v) q.e he hE
  obtain ⟨hp,hq⟩ := chartInput_sound point (eval ds u) q.d F hF
  obtain ⟨hr,hs⟩ := chartInput_sound point (eval ds v) q.e G hGG
  have hcf (j : ℕ) := chartPair_eval F P.1 P.2 hp hq q.d j hdF z q.inf
  have hcg (j : ℕ) := chartPair_eval G Q.1 Q.2 hr hs q.e j heG z q.inf
  have hlowF : ∀ j : ℕ, j < q.k →
      (HomogeneousField.chartAt F (if q.inf then none else some z)).p.coeff j = 0 ∧
      (HomogeneousField.chartAt F (if q.inf then none else some z)).second.coeff j = 0 := by
    intro j hj
    obtain ⟨hy,hz'⟩ := lowerCheck_sound _ _ _ _ _ _ _ hL z hz j hj
    exact ⟨(congrArg Prod.fst (hcf j)).symm.trans hy,(congrArg Prod.snd (hcf j)).symm.trans hz'⟩
  have hlowG : ∀ j : ℕ, j < q.l →
      (HomogeneousField.chartAt G (if q.inf then none else some z)).p.coeff j = 0 ∧
      (HomogeneousField.chartAt G (if q.inf then none else some z)).second.coeff j = 0 := by
    intro j hj
    obtain ⟨hy,hz'⟩ := lowerCheck_sound _ _ _ _ _ _ _ hM z hz j hj
    exact ⟨(congrArg Prod.fst (hcg j)).symm.trans hy,(congrArg Prod.snd (hcg j)).symm.trans hz'⟩
  have hgood := goodCheck_sound _ _ _ _ _ _ _ _ _ _ hG z hz
  have hw := PlanarC1FiniteSymbolBridge.witnessAt_of_coefficients F G
    (if q.inf then none else some z) q.d q.k q.e q.l hdF heG
    (aeval z A.1,aeval z A.2) (aeval z B.1,aeval z B.2)
    hlowF hlowG (hcf q.k).symm (hcg q.l).symm hgood
  refine ⟨F,G,(if q.inf then none else some z),?_,?_,hw⟩
  · rw [hdF,hF]
    exact (PlanarC1TaylorData.leadingCheck_sound point (eval ds u) q.d hD).toComplex
  · rw [heG,hGG]
    exact (PlanarC1TaylorData.leadingCheck_sound point (eval ds v) q.e hE).toComplex

/-- Kernel soundness is bound to the original generated Lie algebra. -/
theorem check_sound (ds : List FieldData) (u v : Word (Fin ds.length))
    (q : Data) (hc : check ds u v q = true) : PlanarUnifiedCertificate.Valid ds .c1 := by
  refine .localWitness (complexPoint ![q.x,q.y])
    (complexField (eval ds u).value) (complexField (eval ds v).value) ?_ ?_
    (check_localWitness ds u v q hc)
  · exact Generic.changeCoefficients_mem_baseAlgebra (K := ℂ)
      (PlanarPolynomialClosure.generated ds) (Closure.PlanarC1.eval_mem_generated ds u)
  · exact Generic.changeCoefficients_mem_baseAlgebra (K := ℂ)
      (PlanarPolynomialClosure.generated ds) (Closure.PlanarC1.eval_mem_generated ds v)

/-- Actual leading data identifies the computed rational chart. -/
theorem chartInput_of_leading (point : ℚ × ℚ) (D : FieldData) (d : ℕ)
    (F : HomogeneousField)
    (h : HasLeadingAt (complexPoint ![point.1,point.2]) (complexField D.value)
      d F.val.toDerivation) :
    F.val.p = (chartInput point D d).1.map (algebraMap ℚ ℂ) ∧
    F.val.q = (chartInput point D d).2.map (algebraMap ℚ ℂ) := by
  apply chartInput_sound point D d F
  rw [PlanarC1TaylorData.headField_value,PlanarC1TaylorData.translateField_value,
    complexField_component,complexField_translate]
  exact h.2.1.symm

/-- Every algebraic local witness for rational input words is accepted by
some finite data record. Minimal polynomials are used only in this proof. -/
theorem check_complete (ds : List FieldData) (u v : Word (Fin ds.length))
    (p : Fin 2 → ℚ)
    (h : PlanarC1AlgebraicExistence.AlgebraicLocalWitness p
      (eval ds u).value (eval ds v).value) :
    ∃ q : Data, check ds u v q = true := by
  classical
  obtain ⟨F,G,line,hD,hE,hw,halg⟩ := h
  let point : ℚ × ℚ := (p 0,p 1)
  let d := F.val.mu+1
  let e := G.val.mu+1
  let CF := HomogeneousField.chartAt F line
  let CG := HomogeneousField.chartAt G line
  let k := CF.lowestIndex
  let l := CG.lowestIndex
  let z := line.getD 0
  let inf := line.isNone
  have hline : (if inf then none else some z) = line := by cases line <;> rfl
  have hzalg : IsAlgebraic ℚ z := by
    cases line with
    | none => simpa [z] using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (0 : ℚ))
    | some a => exact halg
  have hp : ![point.1,point.2] = p := by
    funext i
    fin_cases i <;> rfl
  have hD' : HasLeadingAt (complexPoint ![point.1,point.2])
      (complexField (eval ds u).value) d F.val.toDerivation := by
    rw [hp]
    exact hD
  have hE' : HasLeadingAt (complexPoint ![point.1,point.2])
      (complexField (eval ds v).value) e G.val.toDerivation := by
    rw [hp]
    exact hE
  have hLC1 := PlanarC1TaylorData.leadingCheck_complete point (eval ds u) d F.val.toDerivation hD'
  have hLC2 := PlanarC1TaylorData.leadingCheck_complete point (eval ds v) e G.val.toDerivation hE'
  let P := chartInput point (eval ds u) d
  let Q := chartInput point (eval ds v) e
  obtain ⟨hFp,hFq⟩ := chartInput_of_leading point (eval ds u) d F hD'
  obtain ⟨hGp,hGq⟩ := chartInput_of_leading point (eval ds v) e G hE'
  have hcf (j : ℕ) :
      (aeval z (chartY P.1 P.2 d j inf),aeval z (chartZ P.1 P.2 d j inf)) =
      (CF.p.coeff j,CF.second.coeff j) := by
    have heq := chartPair_eval F P.1 P.2 hFp hFq d j rfl z inf
    rw [hline] at heq
    exact heq
  have hcg (j : ℕ) :
      (aeval z (chartY Q.1 Q.2 e j inf),aeval z (chartZ Q.1 Q.2 e j inf)) =
      (CG.p.coeff j,CG.second.coeff j) := by
    have heq := chartPair_eval G Q.1 Q.2 hGp hGq e j rfl z inf
    rw [hline] at heq
    exact heq
  have hloF : ∀ j : ℕ, j < k → aeval z (chartY P.1 P.2 d j inf) = 0 ∧
      aeval z (chartZ P.1 P.2 d j inf) = 0 := by
    intro j hj
    have hz := CF.coefficients_below hj
    exact ⟨(congrArg Prod.fst (hcf j)).trans hz.1,(congrArg Prod.snd (hcf j)).trans hz.2⟩
  have hloG : ∀ j : ℕ, j < l → aeval z (chartY Q.1 Q.2 e j inf) = 0 ∧
      aeval z (chartZ Q.1 Q.2 e j inf) = 0 := by
    intro j hj
    have hz := CG.coefficients_below hj
    exact ⟨(congrArg Prod.fst (hcg j)).trans hz.1,(congrArg Prod.snd (hcg j)).trans hz.2⟩
  obtain ⟨lowerFirst,hLF⟩ := lowerCheck_complete z P.1 P.2 d k inf hloF
  obtain ⟨lowerSecond,hLG⟩ := lowerCheck_complete z Q.1 Q.2 e l inf hloG
  let A := chartPair P.1 P.2 d k inf
  let B := chartPair Q.1 Q.2 e l inf
  have hA : (aeval z A.1,aeval z A.2) = (CF.symbol.uy,CF.symbol.uz) := hcf k
  have hB : (aeval z B.1,aeval z B.2) = (CG.symbol.uy,CG.symbol.uz) := hcg l
  have hraw : NegativeCover.RawGood (aeval z A.1,aeval z A.2)
      (aeval z B.1,aeval z B.2) d k e l := by
    rw [hA,hB]
    exact NegativeCover.rawGood_of_symbolWitness CF.symbol CG.symbol d k e l
      (by simp [CF,d]) rfl (by simp [CG,e]) rfl hw
  obtain ⟨second,b,r,hgood⟩ := goodCheck_complete z hzalg A B d k e l hraw
  let q : Data :=
    { x := p 0, y := p 1, d := d, e := e, k := k, l := l, inf := inf,
      defining := minpoly ℚ z, lowerFirst := lowerFirst, lowerSecond := lowerSecond,
      bracketSecond := second, bracketBezout := b, resonance := r }
  have hd : 2 ≤ d := by have := F.val.mu_pos; omega
  have he : 2 ≤ e := by have := G.val.mu_pos; omega
  have hdeg : 0 < (minpoly ℚ z).natDegree := minpoly.natDegree_pos hzalg.isIntegral
  refine ⟨q,?_⟩
  simp only [check,q,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hd,he,hdeg⟩,hLC1,hLC2,hLF,hLG,hgood⟩

end
end Closure.PlanarC1AlgebraicFiniteCheck
