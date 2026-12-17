module

public import Closure.PlanarPolynomialCoordinatesData
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

/-!
# Finite monomial rectangles for effective scalar extraction

The coefficient square is materialized as raw polynomial data. Its semantic
reconstruction is injective, so the stored unit columns are independent.
Every bivariate polynomial lies in one finite square; no external degree
bound or certificate enumeration is needed to obtain this coverage theorem.
-/

namespace Closure.PlanarPolynomialGrid

open Polynomial
open Closure.PlanarPolynomial
open scoped BigOperators

/-- Materialize an `N` by `N` rational coefficient square. -/
def polynomial (N : ℕ) (c : Fin (N * N) → ℚ) : BivariateData :=
  ofCoeff N fun j => ExecutablePolynomial.ofCoeff N fun i =>
    if hj : j < N then
      if hi : i < N then c (finProdFinEquiv (⟨j,hj⟩,⟨i,hi⟩)) else 0
    else 0

/-- Stored standard monomials, ordered by powers of `y`, then powers of `x`. -/
def monomials (N : ℕ) : List BivariateData :=
  List.ofFn fun z : Fin (N * N) => polynomial N (Pi.single z 1)

@[simp] theorem monomials_length (N : ℕ) : (monomials N).length = N * N := by
  simp [monomials]

theorem inner_degree_lt (N : ℕ) (hN : 0 < N) (f : ℕ → ℚ) :
    (ExecutablePolynomial.ofCoeff N f).natDegree < N := by
  have hle : (ExecutablePolynomial.ofCoeff N f).natDegree ≤ N - 1 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    have hin : ¬ i < N := by omega
    simp [ExecutablePolynomial.coeff_ofCoeff, hin]
  omega

noncomputable section

/-- The faithful semantic linear map of a coefficient square. -/
def reconstruction (N : ℕ) : (Fin (N * N) → ℚ) →ₗ[ℚ] Generic.Poly ℚ :=
  (Polynomial.Bivariate.equivMvPolynomial ℚ).toLinearMap.comp
    (PlanarFieldIndependence.vectorBivariate N N)

theorem reconstruction_injective (N : ℕ) : Function.Injective (reconstruction N) :=
  (Polynomial.Bivariate.equivMvPolynomial ℚ).injective.comp
    (PlanarFieldIndependence.vectorBivariate_injective N N)

theorem decode_polynomial (N : ℕ) (hN : 0 < N) (c : Fin (N * N) → ℚ) :
    decode (polynomial N c) = PlanarFieldIndependence.vectorBivariate N N c := by
  have hy : ∀ j : ℕ, N ≤ j → (decode (polynomial N c)).coeff j = 0 := by
    intro j hj
    simp [polynomial, coeff_ofCoeff, Nat.not_lt.mpr hj]
  have hx : ∀ j : Fin N, ((decode (polynomial N c)).coeff j.val).natDegree < N := by
    intro j
    simp only [polynomial, decode_coeff, coeff_ofCoeff, j.isLt, ite_eq_left]
    exact inner_degree_lt N hN _
  have h := PlanarFieldIndependence.vectorBivariate_coefficients N N
    (decode (polynomial N c)) hy hx
  have hc : (fun z : Fin (N * N) =>
      let ji := finProdFinEquiv.symm z
      ((decode (polynomial N c)).coeff ji.1.val).coeff ji.2.val) = c := by
    funext z
    obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective z
    simp [polynomial, j.isLt, i.isLt]
  rw [hc] at h
  exact h.symm

theorem polynomial_value (N : ℕ) (hN : 0 < N) (c : Fin (N * N) → ℚ) :
    polynomialValue (polynomial N c) = reconstruction N c := by
  simp only [polynomialValue, decode_polynomial N hN, reconstruction, LinearMap.comp_apply,
    AlgEquiv.toLinearMap_apply]

theorem monomials_get_value (N : ℕ) (hN : 0 < N) (i : Fin (monomials N).length) :
    polynomialValue ((monomials N).get i) =
      reconstruction N (Pi.single (Fin.cast (monomials_length N) i) 1) := by
  exact (congrArg polynomialValue
    (List.get_ofFn (fun z : Fin (N * N) => polynomial N (Pi.single z 1)) i)).trans
      (polynomial_value N hN _)

/-- The coefficient-square monomials are independent over the rationals. -/
theorem monomials_linearIndependent (N : ℕ) (hN : 0 < N) :
    LinearIndependent ℚ (GreedyBasis.family polynomialValue (monomials N)) := by
  have h := (reconstruction N).linearIndependent_iff
    (v := fun i : Fin (N*N) => (Pi.basisFun ℚ (Fin (N*N))) i)
    (LinearMap.ker_eq_bot.mpr (reconstruction_injective N))
  have hi : LinearIndependent ℚ
      (fun i : Fin (N*N) => reconstruction N (Pi.single i 1)) := by
    simpa only [Function.comp_def, Pi.basisFun_apply] using h.mpr
      (Pi.basisFun ℚ (Fin (N*N))).linearIndependent
  let e : Fin (monomials N).length ≃ Fin (N*N) := finCongr (monomials_length N)
  have he : (fun i : Fin (N*N) => reconstruction N (Pi.single i 1)) ∘ e =
      GreedyBasis.family polynomialValue (monomials N) := by
    funext i
    exact (monomials_get_value N hN i).symm
  exact (linearIndependent_equiv' e he).mpr hi

/-- Every vector reconstructed from the square is in the span of its monomials. -/
theorem reconstruction_mem_span (N : ℕ) (hN : 0 < N) (c : Fin (N*N) → ℚ) :
    reconstruction N c ∈ GreedyBasis.listSpan (k := ℚ) polynomialValue (monomials N) := by
  have he : (∑ i : Fin (N*N), c i • reconstruction N (Pi.single i 1)) =
      reconstruction N c := by
    simp_rw [← map_smul]
    rw [← map_sum]
    congr 1
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using
      (Pi.basisFun ℚ (Fin (N*N))).sum_repr c
  rw [← he]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨Fin.cast (monomials_length N).symm i,?_⟩
  simp only [GreedyBasis.family, monomials_get_value N hN]
  rfl

/-- Existing raw degree bounds suffice for exact membership in a monomial square. -/
theorem value_mem_span (p : BivariateData) (N : ℕ) (hN : 0 < N)
    (hy : p.length ≤ N) (hx : PlanarFieldIndependence.rowDegree p < N) :
    polynomialValue p ∈ GreedyBasis.listSpan (k := ℚ) polynomialValue (monomials N) := by
  let c : Fin (N*N) → ℚ := fun z =>
    let ji := finProdFinEquiv.symm z
    (coeff p ji.1.val).coeff ji.2.val
  have he : reconstruction N c = polynomialValue p := by
    have hh := PlanarFieldIndependence.vectorBivariate_coefficients N N (decode p)
      (by
        intro j hj
        rw [decode_coeff]
        exact coeff_eq_zero_of_length_le p j (hy.trans hj))
      (by
        intro j
        rw [decode_coeff]
        exact (PlanarFieldIndependence.coeff_natDegree_le_rowDegree p j.val).trans_lt hx)
    simp only [decode_coeff] at hh
    exact congrArg (Polynomial.Bivariate.equivMvPolynomial ℚ) hh
  rw [← he]
  exact reconstruction_mem_span N hN c

/-- Every polynomial is covered by some effectively described finite degree square. -/
theorem exists_monomial_span (p : BivariateData) :
    ∃ n, polynomialValue p ∈
      GreedyBasis.listSpan (k := ℚ) polynomialValue (monomials (n+1)) := by
  refine ⟨max p.length (PlanarFieldIndependence.rowDegree p),?_⟩
  apply value_mem_span p _ (Nat.succ_pos _)
  · omega
  · omega

end
end Closure.PlanarPolynomialGrid
