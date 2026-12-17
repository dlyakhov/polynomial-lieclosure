module

public import Closure.PlaneC1PointStratification
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! Stage37F: finite negative cover, independent polynomial-identity checking.
The coefficient model below is explicit; a later bridge to arbitrary actual
`LocalWitness`/Lie-word stages is not asserted here. -/
namespace Closure.Plane.C1.NegativeCover
open Closure.Plane.C1.PointStratification
noncomputable section

/-- Every leaf must have a checked proof, not just a Python status. -/
def Closed {α : Type} (P : α → Prop) : Plan α → Cell α → Prop
  | .leaf, C => ∀ z, C.Holds z → ¬ P z
  | .split p l r, C => Closed P l (C.zeroChild p) ∧ Closed P r (C.nonzeroChild p)

theorem closed_sound {α : Type} (P : α → Prop) (tree : Plan α) (C : Cell α)
    (h : Closed P tree C) (z : α) (hz : C.Holds z) : ¬ P z := by
  induction tree generalizing C with
  | leaf => exact h z hz
  | split p l r ihl ihr =>
      change Closed P l (C.zeroChild p) ∧ Closed P r (C.nonzeroChild p) at h
      rcases (children_cover C p z).mp hz with h0 | h1
      · exact ihl (C.zeroChild p) h.1 h0
      · exact ihr (C.nonzeroChild p) h.2 h1

/-- A cleared Nullstellensatz identity is enough to contradict nonvanishing. -/
theorem power_identity_closes (g : ℂ) (n : ℕ) (hg : g ≠ 0)
    (h : g ^ n = 0) : False := (pow_ne_zero n hg) h

/-- Raw input term; slot selects the original field in the finite span. -/
structure Term where
  slot : ℕ
  component : ℕ
  i : ℕ
  j : ℕ
  coefficient : ℚ

/-- All parameters, including completely unrestricted complex combinations. -/
structure Params where
  x : ℂ
  y : ℂ
  s : ℂ
  left : ℕ → ℂ
  right : ℕ → ℂ

def jetTerm (t : Term) (z : Params) (u : ℕ → ℂ) (c i j : ℕ) : ℂ :=
  if t.component = c ∧ i ≤ t.i ∧ j ≤ t.j then
    (t.coefficient : ℂ) * u t.slot * (Nat.choose t.i i : ℂ) *
      (Nat.choose t.j j : ℂ) * z.x ^ (t.i - i) * z.y ^ (t.j - j)
  else 0

def jet (ds : List Term) (z : Params) (u : ℕ → ℂ) (c i j : ℕ) : ℂ :=
  match ds with
  | [] => 0
  | t :: ts => jetTerm t z u c i j + jet ts z u c i j

def hasseTerm (J : ℕ → ℕ → ℕ → ℂ) (d c k : ℕ) (s : ℂ) (i : ℕ) : ℂ :=
  if k ≤ i ∧ i ≤ d then J c i (d-i) * (Nat.choose i k : ℂ) * s ^ (i-k) else 0

def hasseSum (J : ℕ → ℕ → ℕ → ℂ) (d c k : ℕ) (s : ℂ) : ℕ → ℂ
  | 0 => hasseTerm J d c k s 0
  | i+1 => hasseSum J d c k s i + hasseTerm J d c k s (i+1)

/-- The two chart coefficients of P(s+Z,1)-s Q(s+Z,1), Z Q(s+Z,1),
    or the swapped chart at infinity. -/
def chart (J : ℕ → ℕ → ℕ → ℂ) (s : ℂ) (inf : Bool) (d k c : ℕ) : ℂ :=
  if inf then
    if c = 0 then (if k ≤ d then J 1 (d-k) k else 0)
    else (if 0 < k ∧ k ≤ d+1 then J 0 (d+1-k) (k-1) else 0)
  else
    if c = 0 then hasseSum J d 0 k s d - s * hasseSum J d 1 k s d
    else (if k = 0 then 0 else hasseSum J d 1 (k-1) s d)

def symbolCoords (ds : List Term) (z : Params) (u : ℕ → ℂ)
    (inf : Bool) (d k : ℕ) : ℂ × ℂ :=
  (chart (jet ds z u) z.s inf d k 0, chart (jet ds z u) z.s inf d k 1)

def rawKappa (A : ℂ × ℂ) (d k : ℕ) : ℂ :=
  A.1 * ((k : ℂ)-1) + A.2 * ((d : ℂ)-(k : ℂ))

def rawBracket (A B : ℂ × ℂ) (d k e l : ℕ) : ℂ × ℂ :=
  (rawKappa A e l * B.1 - rawKappa B d k * A.1,
   rawKappa A e l * B.2 - rawKappa B d k * A.2)

def RawGood (A B : ℂ × ℂ) (d k e l : ℕ) : Prop :=
  ((rawBracket A B d k e l).1 ≠ 0 ∨ (rawBracket A B d k e l).2 ≠ 0) ∧
    ∀ j : ℕ, rawKappa A e l + (j : ℂ) * rawKappa A d k ≠ 0

def LowerTaylor (J : ℕ → ℕ → ℕ → ℂ) (d : ℕ) : Prop :=
  ∀ c i j : ℕ, c < 2 → i+j < d → J c i j = 0

def LowerChart (J : ℕ → ℕ → ℕ → ℂ) (s : ℂ) (inf : Bool) (d k : ℕ) : Prop :=
  ∀ i : ℕ, i < k → chart J s inf d i 0 = 0 ∧ chart J s inf d i 1 = 0

/-- Direct coefficient encoding of a candidate. Nonzero bracket forces
    both leading symbol vectors to be nonzero, so no additional head
    nonvanishing assumption is needed. -/
def WitnessAt (ds : List Term) (z : Params) (inf : Bool) (d k e l : ℕ) : Prop :=
  LowerTaylor (jet ds z z.left) d ∧ LowerTaylor (jet ds z z.right) e ∧
  LowerChart (jet ds z z.left) z.s inf d k ∧ LowerChart (jet ds z z.right) z.s inf e l ∧
  RawGood (symbolCoords ds z z.left inf d k) (symbolCoords ds z z.right inf e l) d k e l

/-- A term table of bounded total degree cannot have higher Taylor heads. -/
def DegreeBound (ds : List Term) (D : ℕ) : Prop :=
  ∀ t ∈ ds, t.i + t.j ≤ D

theorem jet_zero_above (ds : List Term) (z : Params) (u : ℕ → ℂ)
    (D c i j : ℕ) (h : DegreeBound ds D) (hij : D < i+j) :
    jet ds z u c i j = 0 := by
  induction ds with
  | nil => rfl
  | cons t ts ih =>
      have ht := h t (by simp)
      have hs : DegreeBound ts D := by
        intro q hq
        exact h q (List.mem_cons_of_mem t hq)
      have hbad : ¬ (t.component = c ∧ i ≤ t.i ∧ j ≤ t.j) := by
        rintro ⟨_, hi, hj⟩
        omega
      simp [jet, jetTerm, hbad, ih hs]

theorem hasseSum_zero_of_terms (J : ℕ → ℕ → ℕ → ℂ) (d c k : ℕ) (s : ℂ)
    (n : ℕ) (h : ∀ i, hasseTerm J d c k s i = 0) : hasseSum J d c k s n = 0 := by
  induction n with
  | zero => exact h 0
  | succ n ih => simpa only [hasseSum, ih, zero_add] using h (n+1)

theorem hasseSum_zero_of_head (J : ℕ → ℕ → ℕ → ℂ) (d c k : ℕ) (s : ℂ)
    (n : ℕ) (h : ∀ i, i ≤ d → J c i (d-i) = 0) : hasseSum J d c k s n = 0 := by
  apply hasseSum_zero_of_terms
  intro i
  unfold hasseTerm
  split
  · rename_i hi
    rw [h i hi.2] <;> simp
  · rfl

theorem hasseSum_zero_high (J : ℕ → ℕ → ℕ → ℂ) (d c k : ℕ) (s : ℂ)
    (n : ℕ) (hk : d < k) : hasseSum J d c k s n = 0 := by
  apply hasseSum_zero_of_terms
  intro i
  have hbad : ¬ (k ≤ i ∧ i ≤ d) := by omega
  simp [hasseTerm, hbad]

theorem chart_zero_of_head (J : ℕ → ℕ → ℕ → ℂ) (s : ℂ) (inf : Bool)
    (d k c : ℕ) (h : ∀ c i, i ≤ d → J c i (d-i) = 0) : chart J s inf d k c = 0 := by
  have hs : ∀ c k, hasseSum J d c k s d = 0 := by
    intro c' k'
    exact hasseSum_zero_of_head J d c' k' s d (h c')
  cases inf with
  | false =>
      by_cases hc : c = 0
      · simp [chart, hc, hs]
      · by_cases hk : k = 0 <;> simp [chart, hc, hk, hs]
  | true =>
      by_cases hc : c = 0
      · by_cases hk : k ≤ d
        · have h0 := h 1 (d-k) (by omega)
          have hsub : d-(d-k) = k := by omega
          rw [hsub] at h0
          simp [chart, hc, hk, h0]
        · simp [chart, hc, hk]
      · by_cases hk : 0 < k ∧ k ≤ d+1
        · have h0 := h 0 (d+1-k) (by omega)
          have hsub : d-(d+1-k) = k-1 := by omega
          rw [hsub] at h0
          simp [chart, hc, hk, h0]
        · simp [chart, hc, hk]

theorem chart_zero_high (J : ℕ → ℕ → ℕ → ℂ) (s : ℂ) (inf : Bool)
    (d k c : ℕ) (h : d+1 < k) : chart J s inf d k c = 0 := by
  have h0 : k ≠ 0 := by omega
  have h1 : ¬ k ≤ d := by omega
  have h2 : ¬ (0 < k ∧ k ≤ d+1) := by omega
  have hs0 := hasseSum_zero_high J d 0 k s d (by omega)
  have hs1 := hasseSum_zero_high J d 1 k s d (by omega)
  have hs2 := hasseSum_zero_high J d 1 (k-1) s d (by omega)
  cases inf <;> by_cases hc : c = 0 <;> simp [chart, hc, h0, h1, h2, hs0, hs1, hs2]

theorem symbolCoords_zero_above (ds : List Term) (z : Params) (u : ℕ → ℂ)
    (inf : Bool) (D d k : ℕ) (h : DegreeBound ds D) (hd : D < d) :
    symbolCoords ds z u inf d k = (0,0) := by
  have hj : ∀ c i, i ≤ d → jet ds z u c i (d-i) = 0 := by
    intro c i hi
    exact jet_zero_above ds z u D c i (d-i) h (by omega)
  unfold symbolCoords
  rw [chart_zero_of_head (jet ds z u) z.s inf d k 0 hj,
    chart_zero_of_head (jet ds z u) z.s inf d k 1 hj]

theorem symbolCoords_zero_high (ds : List Term) (z : Params) (u : ℕ → ℂ)
    (inf : Bool) (d k : ℕ) (hk : d+1 < k) : symbolCoords ds z u inf d k = (0,0) := by
  unfold symbolCoords
  rw [chart_zero_high (jet ds z u) z.s inf d k 0 hk,
    chart_zero_high (jet ds z u) z.s inf d k 1 hk]

theorem rawGood_left_ne_zero (A B : ℂ × ℂ) (d k e l : ℕ) (h : RawGood A B d k e l) :
    A ≠ (0,0) := by
  intro hA
  subst A
  unfold RawGood at h
  have hbr := h.1
  simp [rawBracket, rawKappa] at hbr

theorem rawGood_right_ne_zero (A B : ℂ × ℂ) (d k e l : ℕ) (h : RawGood A B d k e l) :
    B ≠ (0,0) := by
  intro hB
  subst B
  unfold RawGood at h
  have hbr := h.1
  simp [rawBracket, rawKappa] at hbr

/-- The finite weight enumeration is forced by the coefficient table itself. -/
theorem witness_bounds (ds : List Term) (z : Params) (inf : Bool) (D d k e l : ℕ)
    (hdeg : DegreeBound ds D) (h : WitnessAt ds z inf d k e l) :
    d ≤ D ∧ k ≤ d+1 ∧ e ≤ D ∧ l ≤ e+1 := by
  unfold WitnessAt at h
  have hg := h.2.2.2.2
  have hA := rawGood_left_ne_zero _ _ d k e l hg
  have hB := rawGood_right_ne_zero _ _ d k e l hg
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hd
    exact hA (symbolCoords_zero_above ds z z.left inf D d k hdeg (by omega))
  · by_contra hk
    exact hA (symbolCoords_zero_high ds z z.left inf d k (by omega))
  · by_contra he
    exact hB (symbolCoords_zero_above ds z z.right inf D e l hdeg (by omega))
  · by_contra hl
    exact hB (symbolCoords_zero_high ds z z.right inf e l (by omega))

/-- Arithmetic link to the existing Symbol.Witness, with the exact weights. -/
theorem rawKappa_eq (A B : Closure.Plane.Symbol) (e l : ℕ)
    (he : B.mu + 1 = e) (hl : B.w = (l : ℤ) - 1) :
    rawKappa (A.uy,A.uz) e l = A.kappa B := by
  have he' : (B.mu : ℂ) + 1 = (e : ℂ) := by exact_mod_cast he
  have hl' : (B.w : ℂ) = (l : ℂ) - 1 := by exact_mod_cast hl
  unfold rawKappa Closure.Plane.Symbol.kappa
  rw [hl']
  linear_combination -A.uz * he'

theorem rawGood_of_symbolWitness (A B : Closure.Plane.Symbol) (d k e l : ℕ)
    (hd : A.mu + 1 = d) (hk : A.w = (k : ℤ) - 1)
    (he : B.mu + 1 = e) (hl : B.w = (l : ℤ) - 1)
    (h : A.Witness B) : RawGood (A.uy,A.uz) (B.uy,B.uz) d k e l := by
  unfold RawGood rawBracket
  rw [rawKappa_eq A B e l he hl, rawKappa_eq B A d k hd hk,
    rawKappa_eq A A d k hd hk]
  constructor
  · by_contra hn
    push_neg at hn
    apply h.1
    exact ⟨sub_eq_zero.mp hn.1, sub_eq_zero.mp hn.2⟩
  · exact h.2

/-- The remaining geometric obligations are explicit, not assumed by the
negative certificate. A future general Taylor/chart bridge must provide them. -/
theorem witnessAt_of_symbols (ds : List Term) (z : Params) (inf : Bool)
    (d k e l : ℕ) (A B : Closure.Plane.Symbol)
    (hda : A.mu + 1 = d) (hka : A.w = (k : ℤ)-1)
    (heb : B.mu + 1 = e) (hlb : B.w = (l : ℤ)-1)
    (ha : LowerTaylor (jet ds z z.left) d)
    (hb : LowerTaylor (jet ds z z.right) e)
    (hca : LowerChart (jet ds z z.left) z.s inf d k)
    (hcb : LowerChart (jet ds z z.right) z.s inf e l)
    (hA : symbolCoords ds z z.left inf d k = (A.uy,A.uz))
    (hB : symbolCoords ds z z.right inf e l = (B.uy,B.uz))
    (hw : A.Witness B) : WitnessAt ds z inf d k e l := by
  refine ⟨ha, hb, hca, hcb, ?_⟩
  rw [hA, hB]
  exact rawGood_of_symbolWitness A B d k e l hda hka heb hlb hw

end
end Closure.Plane.C1.NegativeCover
