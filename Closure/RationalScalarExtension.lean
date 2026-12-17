module

public import Closure.RationalDifferentialOperator
public import Closure.CyclicOrbitRelations

@[expose] public section

/-!
# Change of coefficient field for genuine rational differential operators

An injective field map extends by applying it to polynomial numerators and
denominators. It commutes with differentiation. Mapping a nonzero annihilating
polynomial proves that a finite cyclic orbit remains finite after extending
the coefficient field. No scalar-extension assumption on the orbit is made.
-/

namespace Closure.RationalScalarExtension

noncomputable section
open Polynomial
open Closure.CyclicOperators

variable {k K : Type*} [Field k] [Field K]

/-- Extend a field homomorphism to the rational function fields. -/
def embed (φ : k →+* K) : RatFunc k →+* RatFunc K :=
  RatFunc.mapRingHom (Polynomial.mapRingHom φ)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective φ φ.injective))

theorem embed_injective (φ : k →+* K) : Function.Injective (embed φ) :=
  (embed φ).injective

@[simp] theorem embed_polynomial (φ : k →+* K) (p : k[X]) :
    embed φ (algebraMap k[X] (RatFunc k) p) =
      algebraMap K[X] (RatFunc K) (p.map φ) := by
  have h := RatFunc.map_apply_div (Polynomial.mapRingHom φ)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective φ φ.injective)) p 1
  simpa [embed, RatFunc.coe_mapRingHom_eq_coe_map] using h

@[simp] theorem embed_X (φ : k →+* K) : embed φ (RatFunc.X : RatFunc k) = RatFunc.X := by
  change embed φ (algebraMap k[X] (RatFunc k) Polynomial.X) = _
  rw [embed_polynomial, Polynomial.map_X]
  rfl

@[simp] theorem embed_C (φ : k →+* K) (c : k) :
    embed φ (RatFunc.C c) = RatFunc.C (φ c) := by
  change embed φ (algebraMap k[X] (RatFunc k) (Polynomial.C c)) = _
  rw [embed_polynomial, Polynomial.map_C]
  rfl

/-- Coefficient-field extension commutes with the actual rational derivative. -/
theorem derivative_embed (φ : k →+* K) (f : RatFunc k) :
    RationalDifferential.derivative K (embed φ f) =
      embed φ (RationalDifferential.derivative k f) := by
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective k[X] f
  rw [map_div₀, RationalDifferential.derivative_div, RationalDifferential.derivative_div]
  simp only [embed_polynomial, RationalDifferential.derivative_polynomial,
    Polynomial.derivative_map, map_div₀, map_sub, map_mul, map_pow]

theorem embed_differentialOperator (φ : k →+* K) (lam a f : RatFunc k) :
    embed φ (RationalDifferential.differentialOperator k lam a f) =
      RationalDifferential.differentialOperator K (embed φ lam) (embed φ a) (embed φ f) := by
  simp only [RationalDifferential.differentialOperator_apply, map_add, map_mul,
    derivative_embed]

theorem embed_differentialOperator_pow (φ : k →+* K) (lam a f : RatFunc k) (n : ℕ) :
    embed φ ((RationalDifferential.differentialOperator k lam a ^ n) f) =
      (RationalDifferential.differentialOperator K (embed φ lam) (embed φ a) ^ n)
        (embed φ f) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ', Module.End.mul_apply, embed_differentialOperator, ih]

/-- Extension of coefficients maps every original orbit element into the
extended cyclic span, with no finite-dimensionality assumption. -/
theorem embed_mem_cyclicSpan (φ : k →+* K) (lam a f g : RatFunc k)
    (hg : g ∈ cyclicSpan (RationalDifferential.differentialOperator k lam a) f) :
    embed φ g ∈ cyclicSpan
      (RationalDifferential.differentialOperator K (embed φ lam) (embed φ a)) (embed φ f) := by
  rw [cyclicSpan_eq_span_powers] at hg
  induction hg using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨n, rfl⟩ := hz
    rw [embed_differentialOperator_pow]
    exact pow_mem_cyclicSpan _ _ n
  | zero => simpa only [map_zero] using (cyclicSpan _ _).zero_mem
  | add z w hz hw ihz ihw =>
    simpa only [map_add] using (cyclicSpan _ _).add_mem ihz ihw
  | smul c z hz ih =>
    simpa only [Algebra.smul_def, RatFunc.algebraMap_eq_C, map_mul, embed_C] using
      (cyclicSpan _ _).smul_mem (φ c) ih

/-- A polynomial relation is preserved under the coefficient map. -/
theorem embed_aeval_apply (φ : k →+* K) (lam a f : RatFunc k) (p : k[X]) :
    embed φ (Polynomial.aeval (RationalDifferential.differentialOperator k lam a) p f) =
      Polynomial.aeval (RationalDifferential.differentialOperator K (embed φ lam) (embed φ a))
        (p.map φ) (embed φ f) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [Polynomial.map_add, LinearMap.add_apply, map_add, hp, hq]
  | monomial n c =>
      simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, Module.End.mul_apply]
      change embed φ (c • ((RationalDifferential.differentialOperator k lam a ^ n) f)) =
        (φ c) • ((RationalDifferential.differentialOperator K (embed φ lam)
          (embed φ a) ^ n) (embed φ f))
      simp only [Algebra.smul_def, RatFunc.algebraMap_eq_C,
        map_mul, embed_C, embed_differentialOperator_pow]

/-- A finite orbit over the original field is finite over any extension field. -/
theorem cyclicSpan_finiteDimensional_image (φ : k →+* K) (lam a f : RatFunc k)
    [FiniteDimensional k (cyclicSpan (RationalDifferential.differentialOperator k lam a) f)] :
    FiniteDimensional K
      (cyclicSpan (RationalDifferential.differentialOperator K (embed φ lam) (embed φ a))
        (embed φ f)) := by
  obtain ⟨p, hp, hpf⟩ :=
    (cyclicSpan_finiteDimensional_iff_exists_annihilating_polynomial
      (RationalDifferential.differentialOperator k lam a) f).mp inferInstance
  apply cyclicSpan_finiteDimensional_of_aeval_eq_zero _ _ (p.map φ)
  · exact (Polynomial.map_ne_zero_iff φ.injective).mpr hp
  · rw [← embed_aeval_apply, hpf, map_zero]

end
end Closure.RationalScalarExtension
