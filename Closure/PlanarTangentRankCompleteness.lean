module

public import Closure.PlanarUnifiedCertificate
public import Closure.TangentFiniteReduction
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Data.Fin.Embedding

@[expose] public section

/-!
# Completeness of the tangent rank split

An infinite-dimensional tangent coefficient space either provides the finite
C2 witness or has constants-field rank exactly one or two. Finite-dimensionality
of the constants-field span is proved before using its natural-number finrank.
-/

namespace Closure.PlanarTangentRankCompleteness

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8192

section LinearAlgebra

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- If a generating set has no independent triple, its span is genuinely
finite-dimensional of rank at most two, even when the set is infinite. -/
theorem finite_rank_two_or_independent_three (s : Set M) :
    (FiniteDimensional K (Submodule.span K s) ∧
      Module.finrank K (Submodule.span K s) ≤ 2) ∨
    ∃ f : Fin 3 → M, (∀ i, f i ∈ s) ∧ LinearIndependent K f := by
  classical
  by_cases he : ∃ f : Fin 3 → M, (∀ i, f i ∈ s) ∧ LinearIndependent K f
  · exact Or.inr he
  · left
    obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent K s
    have hno : ¬ Nonempty (Fin 3 ↪ b) := by
      rintro ⟨e⟩
      exact he ⟨fun i => (e i : M), fun i => hbs (e i).property,
        hli.comp e e.injective⟩
    have hbfinite : Finite b := by
      by_contra h
      letI : Infinite b := not_finite_iff_infinite.mp h
      exact hno ⟨Fin.valEmbedding.trans (Infinite.natEmbedding b)⟩
    letI : Finite b := hbfinite
    letI : Fintype b := Fintype.ofFinite b
    have hcard : Fintype.card b ≤ 2 := by
      by_contra h
      have hthree : 3 ≤ Fintype.card b := by omega
      exact hno ⟨(Fin.castLEEmb hthree).trans (Fintype.equivFin b).symm.toEmbedding⟩
    have hfd : FiniteDimensional K (Submodule.span K s) := by
      rw [← hspan]
      exact FiniteDimensional.span_of_finite K (Set.toFinite b)
    refine ⟨hfd, ?_⟩
    have hr := finrank_span_eq_card hli
    have hrange : Set.range (fun x : b => (x : M)) = b := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact y.property
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
    have heq : Module.finrank K (Submodule.span K s) = Fintype.card b := by
      rwa [hrange, hspan] at hr
    omega

end LinearAlgebra

open Closure.Generic
open Closure.Tangent
open Closure.DifferentialTangent
open Closure.PlanarPolynomial (FieldData)
open Closure.PlanarUnifiedCertificate (Valid)

abbrev parameterFieldAlgebra (k : Type*) [Field k] : Algebra k (Generic.ParamField k) :=
  inferInstance

local instance parameterRationalAlgebra : Algebra ℚ (Generic.ParamField ℚ) :=
  parameterFieldAlgebra ℚ

/-- An independent constants-field triple can be extended inside an infinite
polynomial coefficient space to the four-field, three-Wronskian C2 witness. -/
theorem c2_of_independent_triple
    (ds : List FieldData) (V : PolyDer ℚ) (hV : V ≠ 0)
    (hinf : ¬ FiniteDimensional ℚ
      (tangentCoefficients (PlanarPolynomialClosure.generated ds) V))
    (g : Fin 3 → ParamField ℚ)
    (hg : ∀ i, g i ∈ tangentRationalCoefficients
      (PlanarPolynomialClosure.generated ds) V)
    (hli : LinearIndependent (constantsField (rationalExtension V)) g) :
    Valid ds .c2 := by
  classical
  choose p hp hpg using hg
  have hpeq : (fun i => parameterEmbedding ℚ (p i)) = g := by
    funext i
    exact hpg i
  have hpk : LinearIndependent (constantsField (rationalExtension V))
      (fun i => parameterEmbedding ℚ (p i)) := by
    rw [hpeq]
    exact hli
  have hpq : LinearIndependent ℚ p :=
    LinearIndependent.of_comp (parameterEmbedding ℚ).toLinearMap (hpk.restrict_scalars' ℚ)
  have hx : ∃ x : Generic.Poly ℚ,
      x ∈ tangentCoefficients (PlanarPolynomialClosure.generated ds) V ∧
      x ∉ Submodule.span ℚ (Set.range p) := by
    by_contra h
    push Not at h
    letI : FiniteDimensional ℚ (Submodule.span ℚ (Set.range p)) :=
      FiniteDimensional.span_of_finite ℚ (Set.finite_range p)
    exact hinf (Submodule.finiteDimensional_of_le h)
  obtain ⟨x, hxmem, hxspan⟩ := hx
  let f : Fin 4 → Generic.Poly ℚ := Fin.snoc p x
  have hf : ∀ i, f i • V ∈ PlanarPolynomialClosure.generated ds := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (Fin.snoc p x : Fin 4 → Generic.Poly ℚ) (Fin.last 3) • V ∈ _
      rw [Fin.snoc_last]
      exact hxmem
    · change (Fin.snoc p x : Fin 4 → Generic.Poly ℚ) j.castSucc • V ∈ _
      rw [Fin.snoc_castSucc]
      exact hp j
  refine Valid.tangentWitness V hV f hf (hpq.finSnoc hxspan) Fin.castSucc ?_
  have hw : polynomialWronskian V p ≠ 0 :=
    (polynomialWronskian_ne_zero_iff_linearIndependent V p).mpr hpk
  simpa only [f, Fin.snoc_castSucc] using hw

/-- With finite transverse quotient, every infinite original algebra either
has C2 or its entire tangent constants-field span has exact rank one or two.
The low-rank branch includes finite-dimensionality explicitly. -/
theorem c2_or_rank_one_or_two
    (ds : List FieldData) (V : PolyDer ℚ) (hV : V ≠ 0)
    (hnorm : NormalizedBy (PlanarPolynomialClosure.generated ds) V)
    (hQ : FiniteDimensional ℚ ((PlanarPolynomialClosure.generated ds) ⧸
      tangentIdeal (PlanarPolynomialClosure.generated ds) V hnorm))
    (hA : ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds)) :
    Valid ds .c2 ∨
      (FiniteDimensional (constantsField (rationalExtension V))
        (constantsSpan (rationalExtension V)
          (tangentRationalCoefficients (PlanarPolynomialClosure.generated ds) V)) ∧
      (Module.finrank (constantsField (rationalExtension V))
        (constantsSpan (rationalExtension V)
          (tangentRationalCoefficients (PlanarPolynomialClosure.generated ds) V)) = 1 ∨
       Module.finrank (constantsField (rationalExtension V))
        (constantsSpan (rationalExtension V)
          (tangentRationalCoefficients (PlanarPolynomialClosure.generated ds) V)) = 2)) := by
  classical
  have hinf : ¬ FiniteDimensional ℚ
      (tangentCoefficients (PlanarPolynomialClosure.generated ds) V) := by
    intro h
    exact hA ((tangent_finiteDimensional_iff_coefficients
      (PlanarPolynomialClosure.generated ds) V hV hnorm hQ).mpr h)
  rcases finite_rank_two_or_independent_three
      (K := constantsField (rationalExtension V))
      (tangentRationalCoefficients (PlanarPolynomialClosure.generated ds) V : Set (ParamField ℚ))
    with ⟨hfd, hdim⟩ | ⟨g, hg, hli⟩
  · right
    have hWne : tangentCoefficients (PlanarPolynomialClosure.generated ds) V ≠ ⊥ := by
      intro hz
      apply hinf
      rw [hz]
      infer_instance
    obtain ⟨p, hp, hp0⟩ :=
      (tangentCoefficients (PlanarPolynomialClosure.generated ds) V).ne_bot_iff.mp hWne
    let J := constantsSpan (rationalExtension V)
      (tangentRationalCoefficients (PlanarPolynomialClosure.generated ds) V)
    letI : FiniteDimensional (constantsField (rationalExtension V)) J := hfd
    have hpmem : parameterEmbedding ℚ p ∈ J :=
      Submodule.subset_span ⟨p, hp, rfl⟩
    have hpne : parameterEmbedding ℚ p ≠ 0 := by
      intro hz
      apply hp0
      apply parameterEmbedding_injective ℚ
      simpa only [map_zero] using hz
    have hpos : 0 < Module.finrank (constantsField (rationalExtension V)) J := by
      apply Module.finrank_pos_iff_exists_ne_zero.mpr
      refine ⟨⟨parameterEmbedding ℚ p, hpmem⟩, ?_⟩
      intro hz
      exact hpne (congrArg (fun z : J => (z : ParamField ℚ)) hz)
    refine ⟨hfd, ?_⟩
    change Module.finrank (constantsField (rationalExtension V)) J = 1 ∨
      Module.finrank (constantsField (rationalExtension V)) J = 2
    change Module.finrank (constantsField (rationalExtension V)) J ≤ 2 at hdim
    omega
  · exact Or.inl (c2_of_independent_triple ds V hV hinf g hg hli)

end
end Closure.PlanarTangentRankCompleteness
