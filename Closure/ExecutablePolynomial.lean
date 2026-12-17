module

public import Closure.RationalInfinityInput
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

/-!
# Executable rational polynomial arithmetic

The finite coefficient constructor below avoids the noncomputable algebraic
instances used by the abstract polynomial ring.  Each executable operation
is proved equal to its usual polynomial counterpart.
-/

namespace Closure.ExecutablePolynomial

open Polynomial

/-- Build a polynomial by materializing the coefficients below `N` once.
The finite list prevents later coefficient lookups from re-running nested
arithmetic expressions captured by the coefficient function. -/
def ofCoeff (N : ℕ) (f : ℕ → ℚ) : ℚ[X] :=
  RationalInfinityInput.polynomialOfList ((List.range N).map f)

@[simp] theorem coeff_ofCoeff (N : ℕ) (f : ℕ → ℚ) (i : ℕ) :
    (ofCoeff N f).coeff i = if i < N then f i else 0 := by
  rw [ofCoeff, RationalInfinityInput.polynomialOfList_coeff, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  by_cases hi : i < N <;> simp [hi]

def zero : ℚ[X] := ofCoeff 0 (fun _ => 0)
def one : ℚ[X] := ofCoeff 1 (fun _ => 1)

def monomial (n : ℕ) (c : ℚ) : ℚ[X] :=
  ofCoeff (n + 1) (fun i => if i = n then c else 0)

def add (p q : ℚ[X]) : ℚ[X] :=
  ofCoeff (max p.natDegree q.natDegree + 1) (fun i => p.coeff i + q.coeff i)

def sub (p q : ℚ[X]) : ℚ[X] :=
  ofCoeff (max p.natDegree q.natDegree + 1) (fun i => p.coeff i - q.coeff i)

def mul (p q : ℚ[X]) : ℚ[X] :=
  ofCoeff (p.natDegree + q.natDegree + 1) (fun n =>
    (Finset.range (n + 1)).sum (fun i => p.coeff i * q.coeff (n - i)))

def pow (p : ℚ[X]) : ℕ → ℚ[X]
  | 0 => one
  | n + 1 => mul (pow p n) p

def derivative (p : ℚ[X]) : ℚ[X] :=
  ofCoeff p.natDegree (fun n => p.coeff (n + 1) * ((n + 1 : ℕ) : ℚ))

@[simp] theorem zero_eq : zero = (0 : ℚ[X]) := by
  ext i
  simp [zero]

@[simp] theorem one_eq : one = (1 : ℚ[X]) := by
  ext i
  by_cases hi : i = 0 <;> simp [one, hi, Polynomial.coeff_one]

@[simp] theorem monomial_eq (n : ℕ) (c : ℚ) :
    monomial n c = Polynomial.monomial n c := by
  ext i
  by_cases hi : i = n
  · subst i
    simp [monomial]
  · simp [monomial, Polynomial.coeff_monomial, hi, Ne.symm hi]

@[simp] theorem add_eq (p q : ℚ[X]) : add p q = p + q := by
  ext i
  by_cases hi : i < max p.natDegree q.natDegree + 1
  · simp [add, hi]
  · have hp : p.natDegree < i := by omega
    have hq : q.natDegree < i := by omega
    simp [add, hi, coeff_eq_zero_of_natDegree_lt hp, coeff_eq_zero_of_natDegree_lt hq]

@[simp] theorem sub_eq (p q : ℚ[X]) : sub p q = p - q := by
  ext i
  by_cases hi : i < max p.natDegree q.natDegree + 1
  · simp [sub, hi]
  · have hp : p.natDegree < i := by omega
    have hq : q.natDegree < i := by omega
    simp [sub, hi, coeff_eq_zero_of_natDegree_lt hp, coeff_eq_zero_of_natDegree_lt hq]

@[simp] theorem mul_eq (p q : ℚ[X]) : mul p q = p * q := by
  ext n
  by_cases hn : n < p.natDegree + q.natDegree + 1
  · simp only [mul, coeff_ofCoeff, hn, ite_true, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  · have hd : (p * q).natDegree < n :=
      lt_of_le_of_lt (Polynomial.natDegree_mul_le (p := p) (q := q)) (by omega)
    simp only [mul, coeff_ofCoeff, hn, ite_false,
      Polynomial.coeff_eq_zero_of_natDegree_lt hd]

@[simp] theorem pow_eq (p : ℚ[X]) (n : ℕ) : pow p n = p ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp [pow, ih, pow_succ]

@[simp] theorem derivative_eq (p : ℚ[X]) : derivative p = p.derivative := by
  ext n
  by_cases hn : n < p.natDegree
  · simp [derivative, hn, Polynomial.coeff_derivative]
  · have hp : p.natDegree < n + 1 := by omega
    simp [derivative, hn, Polynomial.coeff_derivative, coeff_eq_zero_of_natDegree_lt hp]

end Closure.ExecutablePolynomial
