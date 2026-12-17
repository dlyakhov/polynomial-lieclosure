module

public import Closure.PlaneSymbols
public import Closure.PlanePolynomialJets

@[expose] public section

/-!
# Actual polynomial coefficients and their lowest symbols

In the chart t=y/z a homogeneous vector field of degree mu+1 is
represented by z^(mu+1) (p(t) d/dy + q(t) d/dz).
This file extracts its lowest symbol from the coefficients of p and X*q.
No assumptions about a preselected lowest coefficient are made.
-/

namespace Closure.Plane

open Polynomial

noncomputable section

structure ChartField where
  mu : ℕ
  mu_pos : 0 < mu
  p : Polynomial ℂ
  q : Polynomial ℂ
  ne_zero : p ≠ 0 ∨ q ≠ 0

namespace ChartField

def second (F : ChartField) : Polynomial ℂ := X * F.q

theorem exists_coefficient (F : ChartField) :
    ∃ n : ℕ, F.p.coeff n ≠ 0 ∨ F.second.coeff n ≠ 0 := by
  by_contra hn
  have hp : F.p = 0 := by
    ext n
    simp only [coeff_zero]
    by_contra h
    exact hn ⟨n, Or.inl h⟩
  have hq : F.second = 0 := by
    ext n
    simp only [coeff_zero]
    by_contra h
    exact hn ⟨n, Or.inr h⟩
  have hq' : F.q = 0 := (mul_eq_zero.mp hq).resolve_left X_ne_zero
  exact F.ne_zero.elim (fun h => h hp) (fun h => h hq')

def lowestIndex (F : ChartField) : ℕ := Nat.find F.exists_coefficient

theorem lowest_nonzero (F : ChartField) :
    F.p.coeff F.lowestIndex ≠ 0 ∨ F.second.coeff F.lowestIndex ≠ 0 :=
  Nat.find_spec F.exists_coefficient

theorem coefficients_below (F : ChartField) {n : ℕ} (hn : n < F.lowestIndex) :
    F.p.coeff n = 0 ∧ F.second.coeff n = 0 := by
  have h := Nat.find_min F.exists_coefficient hn
  simpa only [not_or, not_not] using h

def symbol (F : ChartField) : Symbol where
  mu := F.mu
  mu_pos := F.mu_pos
  w := (F.lowestIndex : ℤ) - 1
  uy := F.p.coeff F.lowestIndex
  uz := F.second.coeff F.lowestIndex
  direction_ne_zero := F.lowest_nonzero

def tangency (F : ChartField) : Polynomial ℂ := F.p - F.second

theorem tangency_ne_zero_of_nonradial (F : ChartField)
    (h : Symbol.Nonradial F.symbol) : F.tangency ≠ 0 := by
  intro heq
  have hc := congrArg (fun f : Polynomial ℂ => f.coeff F.lowestIndex) heq
  simp only [tangency, coeff_sub, coeff_zero] at hc
  apply h
  change F.second.coeff F.lowestIndex - F.p.coeff F.lowestIndex = 0
  linear_combination -hc

theorem tangency_trailingDegree (F : ChartField)
    (h : Symbol.Nonradial F.symbol) : F.tangency.natTrailingDegree = F.lowestIndex := by
  have hc : F.tangency.coeff F.lowestIndex ≠ 0 := by
    intro hz
    apply h
    change F.second.coeff F.lowestIndex - F.p.coeff F.lowestIndex = 0
    simp only [tangency, coeff_sub] at hz
    linear_combination -hz
  apply le_antisymm (natTrailingDegree_le_of_ne_zero hc)
  by_contra hn
  have hbelow := F.coefficients_below (Nat.lt_of_not_ge hn)
  have hz : F.tangency.coeff F.tangency.natTrailingDegree = 0 := by
    change (F.p - F.second).coeff F.tangency.natTrailingDegree = 0
    rw [coeff_sub, hbelow.1, hbelow.2, sub_self]
  exact (coeff_natTrailingDegree_ne_zero.mpr (F.tangency_ne_zero_of_nonradial h)) hz

/-- The tangency multiplicity is exactly the lowest weight plus one. -/
theorem tangency_multiplicity (F : ChartField)
    (h : Symbol.Nonradial F.symbol) :
    (F.tangency.rootMultiplicity 0 : ℤ) = F.symbol.w + 1 := by
  rw [rootMultiplicity_eq_natTrailingDegree', F.tangency_trailingDegree h]
  simp [symbol]

/-- An identically zero tangency form has radial lowest symbol. -/
theorem radial_of_tangency_zero (F : ChartField) (h : F.tangency = 0) :
    Symbol.Radial F.symbol := by
  have hc := congrArg (fun f : Polynomial ℂ => f.coeff F.lowestIndex) h
  simp only [tangency, coeff_sub, coeff_zero, sub_eq_zero] at hc
  exact hc

def bracketP (F G : ChartField) : Polynomial ℂ :=
  (F.p - F.second) * G.p.derivative - (G.p - G.second) * F.p.derivative +
    C ((G.mu : ℂ) + 1) * (F.q * G.p) - C ((F.mu : ℂ) + 1) * (G.q * F.p)

def bracketQ (F G : ChartField) : Polynomial ℂ :=
  (F.p - F.second) * G.q.derivative - (G.p - G.second) * F.q.derivative +
    C ((G.mu : ℂ) - (F.mu : ℂ)) * (F.q * G.q)

def bracketNumeratorP (F G : ChartField) : Polynomial ℂ :=
  (F.p - F.second) * eulerDerivative G.p -
    (G.p - G.second) * eulerDerivative F.p +
    C ((G.mu : ℂ) + 1) * (F.second * G.p) -
    C ((F.mu : ℂ) + 1) * (G.second * F.p)

def bracketNumeratorQ (F G : ChartField) : Polynomial ℂ :=
  (F.p - F.second) * eulerDerivative G.second -
    (G.p - G.second) * eulerDerivative F.second - F.p * G.second +
    G.p * F.second + C ((G.mu : ℂ) - (F.mu : ℂ)) * (F.second * G.second)

theorem numeratorP_eq (F G : ChartField) :
    bracketNumeratorP F G = X * bracketP F G := by
  simp only [bracketNumeratorP, bracketP, second, eulerDerivative]
  ring

theorem numeratorQ_eq (F G : ChartField) :
    bracketNumeratorQ F G = X * (X * bracketQ F G) := by
  simp only [bracketNumeratorQ, bracketQ, second, eulerDerivative,
    derivative_mul, derivative_X, one_mul, map_add, map_sub, map_one]
  ring

theorem p_below (F : ChartField) : VanishesBelow F.p F.lowestIndex :=
  fun _ h => (F.coefficients_below h).1

theorem second_below (F : ChartField) : VanishesBelow F.second F.lowestIndex :=
  fun _ h => (F.coefficients_below h).2

theorem numeratorP_below (F G : ChartField) :
    VanishesBelow (bracketNumeratorP F G) (F.lowestIndex + G.lowestIndex) := by
  have hswap : VanishesBelow
      ((G.p - G.second) * eulerDerivative F.p) (F.lowestIndex + G.lowestIndex) := by
    simpa only [Nat.add_comm] using (G.p_below.sub G.second_below).mul F.p_below.euler
  have hswap' : VanishesBelow (G.second * F.p) (F.lowestIndex + G.lowestIndex) := by
    simpa only [Nat.add_comm] using G.second_below.mul F.p_below
  exact (((F.p_below.sub F.second_below).mul G.p_below.euler).sub hswap).add
    ((F.second_below.mul G.p_below).C_mul _) |>.sub (hswap'.C_mul _)

theorem numeratorQ_below (F G : ChartField) :
    VanishesBelow (bracketNumeratorQ F G) (F.lowestIndex + G.lowestIndex) := by
  have hswap : VanishesBelow
      ((G.p - G.second) * eulerDerivative F.second)
      (F.lowestIndex + G.lowestIndex) := by
    simpa only [Nat.add_comm] using (G.p_below.sub G.second_below).mul F.second_below.euler
  have hswap' : VanishesBelow (G.p * F.second) (F.lowestIndex + G.lowestIndex) := by
    simpa only [Nat.add_comm] using G.p_below.mul F.second_below
  exact ((((F.p_below.sub F.second_below).mul G.second_below.euler).sub hswap).sub
    (F.p_below.mul G.second_below)).add hswap' |>.add
    ((F.second_below.mul G.second_below).C_mul _)

/-- Direct differentiation gives exactly the monomial bracket vector. -/
theorem numerator_leading (F G : ChartField) :
    ((bracketNumeratorP F G).coeff (F.lowestIndex + G.lowestIndex),
      (bracketNumeratorQ F G).coeff (F.lowestIndex + G.lowestIndex)) =
        Symbol.bracketVector F.symbol G.symbol := by
  have hswapP := (G.p_below.sub G.second_below).coeff_mul F.p_below.euler
  have hswapQ := (G.p_below.sub G.second_below).coeff_mul F.second_below.euler
  have hswapSP := G.second_below.coeff_mul F.p_below
  have hswapPS := G.p_below.coeff_mul F.second_below
  rw [Nat.add_comm G.lowestIndex F.lowestIndex] at hswapP hswapQ hswapSP hswapPS
  ext
  · simp only [bracketNumeratorP, coeff_sub, coeff_add, coeff_C_mul,
      (F.p_below.sub F.second_below).coeff_mul G.p_below.euler, hswapP,
      F.second_below.coeff_mul G.p_below, hswapSP, coeff_eulerDerivative,
      Symbol.bracketVector, Symbol.kappa, symbol, Prod.fst]
    push_cast
    ring
  · simp only [bracketNumeratorQ, coeff_sub, coeff_add, coeff_C_mul,
      (F.p_below.sub F.second_below).coeff_mul G.second_below.euler, hswapQ,
      F.p_below.coeff_mul G.second_below, hswapPS,
      F.second_below.coeff_mul G.second_below, coeff_eulerDerivative,
      Symbol.bracketVector, Symbol.kappa, symbol, Prod.snd]
    push_cast
    ring

def shiftedCoefficient (F : ChartField) (i : ℕ) : ℂ × ℂ :=
  ((X * F.p).coeff i, (X * F.second).coeff i)

theorem shiftedCoefficient_lowest (F : ChartField) :
    F.shiftedCoefficient (F.lowestIndex + 1) = (F.symbol.uy, F.symbol.uz) := by
  simp [shiftedCoefficient, symbol, coeff_X_mul]

theorem shiftedCoefficient_lowest_ne_zero (F : ChartField) :
    F.shiftedCoefficient (F.lowestIndex + 1) ≠ 0 := by
  rw [F.shiftedCoefficient_lowest]
  intro h
  have hy := congrArg Prod.fst h
  have hz := congrArg Prod.snd h
  exact F.lowest_nonzero.elim (fun hn => hn hy) (fun hn => hn hz)

theorem shiftedCoefficient_below (F : ChartField) {i : ℕ}
    (hi : i < F.lowestIndex + 1) : F.shiftedCoefficient i = 0 := by
  cases i with
  | zero => simp [shiftedCoefficient]
  | succ i =>
    have h := F.coefficients_below (show i < F.lowestIndex by omega)
    simp [shiftedCoefficient, coeff_X_mul, h.1, h.2]

/-- The concrete chart bracket has the expected lowest-weight behavior. -/
theorem bracket_symbol_laws (F G Z : ChartField)
    (hp : Z.p = bracketP F G) (hq : Z.q = bracketQ F G) :
    (Symbol.BracketZero F.symbol G.symbol →
      F.symbol.w + G.symbol.w + 1 ≤ Z.symbol.w) ∧
    (¬ Symbol.BracketZero F.symbol G.symbol →
      Z.symbol.w = F.symbol.w + G.symbol.w ∧
        (Z.symbol.uy, Z.symbol.uz) = Symbol.bracketVector F.symbol G.symbol) := by
  have hnumP : bracketNumeratorP F G = X * Z.p := by
    rw [numeratorP_eq, hp]
  have hnumQ : bracketNumeratorQ F G = X * Z.second := by
    rw [numeratorQ_eq, second, hq]
  have hK : Z.shiftedCoefficient (F.lowestIndex + G.lowestIndex) =
      Symbol.bracketVector F.symbol G.symbol := by
    simpa only [hnumP, hnumQ, shiftedCoefficient] using F.numerator_leading G
  have hmin : F.lowestIndex + G.lowestIndex ≤ Z.lowestIndex + 1 := by
    by_contra hn
    have hp0 := F.numeratorP_below G (Z.lowestIndex + 1) (by omega)
    have hq0 := F.numeratorQ_below G (Z.lowestIndex + 1) (by omega)
    apply Z.shiftedCoefficient_lowest_ne_zero
    change ((X * Z.p).coeff _, (X * Z.second).coeff _) = 0
    rw [← hnumP, ← hnumQ, hp0, hq0]
    rfl
  constructor
  · intro hz
    have hstrict : F.lowestIndex + G.lowestIndex < Z.lowestIndex + 1 := by
      by_contra hn
      have heq : F.lowestIndex + G.lowestIndex = Z.lowestIndex + 1 := by omega
      have hz' := (Symbol.bracketZero_iff F.symbol G.symbol).mp hz
      rw [heq, hz'] at hK
      exact Z.shiftedCoefficient_lowest_ne_zero hK
    dsimp [symbol]
    omega
  · intro hnz
    have heq : F.lowestIndex + G.lowestIndex = Z.lowestIndex + 1 := by
      apply le_antisymm hmin
      by_contra hn
      have hz := Z.shiftedCoefficient_below (show
        F.lowestIndex + G.lowestIndex < Z.lowestIndex + 1 by omega)
      rw [hz] at hK
      exact hnz ((Symbol.bracketZero_iff F.symbol G.symbol).mpr hK.symm)
    refine ⟨?_, ?_⟩
    · dsimp [symbol]
      omega
    · rw [heq, Z.shiftedCoefficient_lowest] at hK
      exact hK

end ChartField

end
end Closure.Plane
