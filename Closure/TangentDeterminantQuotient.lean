module

public import Closure.TangentIdeal
public import Closure.TangentQuotient

@[expose] public section

/-!
# Polynomial determinant coordinates for the transverse quotient

For a primitive direction V, the actual tangent ideal is the kernel of
D ↦ det(V,D) on A. Hence the quotient embeds linearly in the polynomial
coefficient space, and its finite presentation test becomes ordinary linear
algebra over the original coefficient field.
-/

namespace Closure.Tangent

noncomputable section

open MvPolynomial Closure.Generic

variable {k : Type*} [Field k]

def determinantMap (V : PolyDer k) : PolyDer k →ₗ[k] Poly k where
  toFun D := polynomialDeterminant V D
  map_add' D E := by
    simp only [polynomialDeterminant, Derivation.add_apply]
    ring
  map_smul' c D := by
    simp only [polynomialDeterminant, Derivation.smul_apply, smul_sub, mul_smul_comm,
      RingHom.id_apply]

@[simp] theorem determinantMap_apply (V D : PolyDer k) :
    determinantMap V D = polynomialDeterminant V D := rfl

theorem determinantMap_ker {V : PolyDer k} (hV : PrimitiveField V) :
    LinearMap.ker (determinantMap V) = tangentSubspace V := by
  ext D
  exact (tangent_iff_determinant_eq_zero hV).symm

def algebraDeterminantMap (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k) :
    A →ₗ[k] Poly k := (determinantMap V).comp A.toSubmodule.subtype

@[simp] theorem algebraDeterminantMap_apply (A : LieSubalgebra k (PolyDer k))
    (V : PolyDer k) (D : A) :
    algebraDeterminantMap A V D = polynomialDeterminant V (D : PolyDer k) := rfl

theorem algebraDeterminantMap_ker (A : LieSubalgebra k (PolyDer k))
    (V : PolyDer k) (hnorm : NormalizedBy A V) (hV : PrimitiveField V) :
    LinearMap.ker (algebraDeterminantMap A V) = (tangentIdeal A V hnorm).toSubmodule := by
  ext D
  exact (tangent_iff_determinant_eq_zero hV).symm

/-- Faithful linear coordinates on the actual transverse quotient. -/
def transverseCoordinateMap (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V) :
    A ⧸ tangentIdeal A V hnorm →ₗ[k] Poly k :=
  (tangentIdeal A V hnorm).toSubmodule.liftQ (algebraDeterminantMap A V)
    (algebraDeterminantMap_ker A V hnorm hV).symm.le

@[simp] theorem transverseCoordinateMap_projection (A : LieSubalgebra k (PolyDer k))
    (V : PolyDer k) (hnorm : NormalizedBy A V) (hV : PrimitiveField V) (D : A) :
    transverseCoordinateMap A V hnorm hV (quotientProjection (tangentIdeal A V hnorm) D) =
      polynomialDeterminant V (D : PolyDer k) := rfl

theorem transverseCoordinateMap_injective (A : LieSubalgebra k (PolyDer k))
    (V : PolyDer k) (hnorm : NormalizedBy A V) (hV : PrimitiveField V) :
    Function.Injective (transverseCoordinateMap A V hnorm hV) := by
  apply LinearMap.ker_eq_bot.mp
  exact Submodule.ker_liftQ_eq_bot _ _ _ (algebraDeterminantMap_ker A V hnorm hV).le

/-- Independence modulo the tangent ideal is exactly polynomial determinant
independence over k. -/
theorem quotient_independent_iff_determinants (A : LieSubalgebra k (PolyDer k))
    (V : PolyDer k) (hnorm : NormalizedBy A V) (hV : PrimitiveField V)
    {ι : Type*} (Q : ι → A) :
    LinearIndependent k (fun j => quotientProjection (tangentIdeal A V hnorm) (Q j)) ↔
      LinearIndependent k (fun j => polynomialDeterminant V ((Q j : A) : PolyDer k)) := by
  let F := transverseCoordinateMap A V hnorm hV
  have hF : Function.Injective F := transverseCoordinateMap_injective A V hnorm hV
  constructor
  · intro h
    exact h.map' F (LinearMap.ker_eq_bot.mpr hF)
  · intro h
    exact LinearIndependent.of_comp F h

/-- The span-membership check in the quotient is a polynomial coefficient
span-membership check, with constant coefficients in k. -/
theorem quotient_mem_span_iff_determinants (A : LieSubalgebra k (PolyDer k))
    (V : PolyDer k) (hnorm : NormalizedBy A V) (hV : PrimitiveField V)
    {ι : Type*} (Q : ι → A) (D : A) :
    quotientProjection (tangentIdeal A V hnorm) D ∈
        Submodule.span k (Set.range (fun j => quotientProjection (tangentIdeal A V hnorm) (Q j))) ↔
      polynomialDeterminant V (D : PolyDer k) ∈
        Submodule.span k (Set.range (fun j => polynomialDeterminant V ((Q j : A) : PolyDer k))) := by
  let F := transverseCoordinateMap A V hnorm hV
  let q := fun j => quotientProjection (tangentIdeal A V hnorm) (Q j)
  have hF : Function.Injective F := transverseCoordinateMap_injective A V hnorm hV
  have hmap : (Submodule.span k (Set.range q)).map F =
      Submodule.span k (Set.range (fun j => polynomialDeterminant V ((Q j : A) : PolyDer k))) := by
    rw [Submodule.map_span, ← Set.range_comp']
    rfl
  change _ ↔ F (quotientProjection (tangentIdeal A V hnorm) D) ∈ _
  rw [← hmap]
  change _ ↔ quotientProjection (tangentIdeal A V hnorm) D ∈
    Submodule.comap F ((Submodule.span k (Set.range q)).map F)
  rw [Submodule.comap_map_eq_of_injective hF]

/-- The concrete quotient test compares only polynomial coefficient vectors
of the input generators and pairwise brackets of the proposed lifts. -/
def DeterminantQuotientTest (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    {κ ι : Type*} (X : κ → A) (Q : ι → A) : Prop :=
  (∀ r, polynomialDeterminant V ((X r : A) : PolyDer k) ∈
    Submodule.span k (Set.range (fun j => polynomialDeterminant V ((Q j : A) : PolyDer k)))) ∧
  ∀ a b, polynomialDeterminant V ((⁅Q a,Q b⁆ : A) : PolyDer k) ∈
    Submodule.span k (Set.range (fun j => polynomialDeterminant V ((Q j : A) : PolyDer k)))

/-- A successful determinant test is equivalent to the proposed classes
spanning the entire quotient, provided the original inputs generate A. -/
theorem determinant_test_iff_quotient_span
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V)
    {κ ι : Type*} (X : κ → A) (Q : ι → A)
    (hX : LieSubalgebra.lieSpan k A (Set.range X) = ⊤) :
    DeterminantQuotientTest A V X Q ↔
      Submodule.span k (Set.range (fun j =>
        quotientProjection (tangentIdeal A V hnorm) (Q j))) = ⊤ := by
  constructor
  · rintro ⟨hgen,hbr⟩
    apply quotient_span_eq_top_of_generator_relations
      (tangentIdeal A V hnorm) (Set.range X) hX Q
    · rintro D ⟨r,rfl⟩
      exact (quotient_mem_span_iff_determinants A V hnorm hV Q (X r)).mpr (hgen r)
    · intro a b
      exact (quotient_mem_span_iff_determinants A V hnorm hV Q ⁅Q a,Q b⁆).mpr (hbr a b)
  · intro hsp
    constructor
    · intro r
      apply (quotient_mem_span_iff_determinants A V hnorm hV Q (X r)).mp
      rw [hsp]
      trivial
    · intro a b
      apply (quotient_mem_span_iff_determinants A V hnorm hV Q ⁅Q a,Q b⁆).mp
      rw [hsp]
      trivial

theorem tangent_quotient_finiteDimensional_of_test
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V)
    {κ ι : Type*} [Fintype κ] [Fintype ι] (X : κ → A) (Q : ι → A)
    (hX : LieSubalgebra.lieSpan k A (Set.range X) = ⊤)
    (htest : DeterminantQuotientTest A V X Q) :
    FiniteDimensional k (A ⧸ tangentIdeal A V hnorm) := by
  have hsp := (determinant_test_iff_quotient_span A V hnorm hV X Q hX).mp htest
  refine ⟨?_⟩
  rw [← hsp]
  exact Submodule.fg_span (Set.finite_range _)

theorem tangent_quotient_finrank_le_of_test
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V)
    {κ ι : Type*} [Fintype κ] [Fintype ι] (X : κ → A) (Q : ι → A)
    (hX : LieSubalgebra.lieSpan k A (Set.range X) = ⊤)
    (htest : DeterminantQuotientTest A V X Q) :
    Module.finrank k (A ⧸ tangentIdeal A V hnorm) ≤ Fintype.card ι :=
  finrank_le_of_span_eq_top
    ((determinant_test_iff_quotient_span A V hnorm hV X Q hX).mp htest)

/-- The successful finite test, together with determinant independence,
constructs a basis of the actual transverse quotient. -/
def tangentQuotientBasisOfTest
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V)
    {κ ι : Type*} (X : κ → A) (Q : ι → A)
    (hX : LieSubalgebra.lieSpan k A (Set.range X) = ⊤)
    (htest : DeterminantQuotientTest A V X Q)
    (hlin : LinearIndependent k (fun j => polynomialDeterminant V ((Q j : A) : PolyDer k))) :
    Module.Basis ι k (A ⧸ tangentIdeal A V hnorm) :=
  Module.Basis.mk ((quotient_independent_iff_determinants A V hnorm hV Q).mpr hlin)
    (by rw [(determinant_test_iff_quotient_span A V hnorm hV X Q hX).mp htest])

@[simp] theorem tangentQuotientBasisOfTest_apply
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V)
    {κ ι : Type*} (X : κ → A) (Q : ι → A)
    (hX : LieSubalgebra.lieSpan k A (Set.range X) = ⊤)
    (htest : DeterminantQuotientTest A V X Q)
    (hlin : LinearIndependent k (fun j => polynomialDeterminant V ((Q j : A) : PolyDer k)))
    (j : ι) : tangentQuotientBasisOfTest A V hnorm hV X Q hX htest hlin j =
      quotientProjection (tangentIdeal A V hnorm) (Q j) := by
  simp [tangentQuotientBasisOfTest]

theorem tangent_quotient_finrank_eq_of_test
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (hV : PrimitiveField V)
    {κ ι : Type*} [Fintype κ] [Fintype ι] (X : κ → A) (Q : ι → A)
    (hX : LieSubalgebra.lieSpan k A (Set.range X) = ⊤)
    (htest : DeterminantQuotientTest A V X Q)
    (hlin : LinearIndependent k (fun j => polynomialDeterminant V ((Q j : A) : PolyDer k))) :
    Module.finrank k (A ⧸ tangentIdeal A V hnorm) = Fintype.card ι :=
  Module.finrank_eq_card_basis (tangentQuotientBasisOfTest A V hnorm hV X Q hX htest hlin)

end
end Closure.Tangent
