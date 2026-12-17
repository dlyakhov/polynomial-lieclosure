module

public import Closure.GenericParameters
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section

/-!
# Primitive polynomial representatives of rational directions

A common denominator gives a polynomial coefficient pair.  Removing its
greatest common divisor yields a primitive representative over the original
coefficient field.  Primitivity is the intrinsic `IsRelPrime` predicate.
-/

namespace Closure.Generic

noncomputable section

variable {k : Type*} [Field k]

def PrimitiveField (V : PolyDer k) : Prop :=
  IsRelPrime (V (MvPolynomial.X 0)) (V (MvPolynomial.X 1))

/-- A nonzero rational direction has a primitive polynomial representative
over the same coefficient field. -/
theorem exists_primitive_polynomial_direction (T : Fin 2 → ParamField k) (hT : T ≠ 0) :
    ∃ V : PolyDer k, ∃ c : ParamField k,
      V ≠ 0 ∧ PrimitiveField V ∧ c ≠ 0 ∧
      (fun i : Fin 2 => parameterEmbedding k (V (MvPolynomial.X i))) = c • T := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Poly k)) T
  have hpoly : ∀ i : Fin 2, ∃ P : Poly k,
      parameterEmbedding k P = parameterEmbedding k (b : Poly k) * T i := by
    intro i
    obtain ⟨P, hP⟩ := hb i
    exact ⟨P, by simpa [parameterEmbedding, Algebra.smul_def] using hP⟩
  choose P hP using hpoly
  let s : ParamField k := parameterEmbedding k (b : Poly k)
  have hs : s ≠ 0 := by
    intro hz
    have hz' : (b : Poly k) = 0 := (parameterEmbedding_injective k) (by simpa [s] using hz)
    exact nonZeroDivisors.ne_zero b.property hz'
  have hpair : P 0 ≠ 0 ∨ P 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hT
    funext i
    have hz : P i = 0 := by fin_cases i <;> simp [h.1, h.2]
    have he : s * T i = 0 := by rw [← hP i, hz, map_zero]
    exact (mul_eq_zero.mp he).resolve_left hs
  let : GCDMonoid (Poly k) := UniqueFactorizationMonoid.toGCDMonoid (Poly k)
  let g : Poly k := gcd (P 0) (P 1)
  have hg : g ≠ 0 := by
    rcases hpair with h | h
    · exact gcd_ne_zero_of_left h
    · exact gcd_ne_zero_of_right h
  obtain ⟨a₀, a₁, ha₀, ha₁, hunit⟩ := extract_gcd (P 0) (P 1)
  let V : PolyDer k := MvPolynomial.mkDerivation k ![a₀,a₁]
  have hfactor : ∀ i : Fin 2, g * V (MvPolynomial.X i) = P i := by
    intro i
    fin_cases i
    · simpa [V, g] using ha₀.symm
    · simpa [V, g] using ha₁.symm
  have hprimitive : PrimitiveField V := by
    change IsRelPrime (V (MvPolynomial.X 0)) (V (MvPolynomial.X 1))
    simpa [V] using (gcd_isUnit_iff_isRelPrime.mp hunit)
  have hge : parameterEmbedding k g ≠ 0 := by
    intro hz
    exact hg ((parameterEmbedding_injective k) (by simpa using hz))
  let c : ParamField k := s / parameterEmbedding k g
  have hc : c ≠ 0 := div_ne_zero hs hge
  have hgc : parameterEmbedding k g * c = s := by
    rw [mul_comm]
    exact div_mul_cancel₀ s hge
  have hrep : (fun i : Fin 2 => parameterEmbedding k (V (MvPolynomial.X i))) = c • T := by
    funext i
    change parameterEmbedding k (V (MvPolynomial.X i)) = c * T i
    apply mul_left_cancel₀ hge
    rw [← map_mul, hfactor i, hP i, ← mul_assoc, hgc]
  have hV : V ≠ 0 := by
    intro hz
    apply hT
    funext i
    have he := congrFun hrep i
    simp only [hz, Derivation.zero_apply, map_zero, Pi.smul_apply, smul_eq_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hc
  exact ⟨V,c,hV,hprimitive,hc,hrep⟩

end
end Closure.Generic
