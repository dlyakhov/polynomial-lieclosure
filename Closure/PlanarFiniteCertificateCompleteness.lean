module

public import Closure.PlanarUnifiedCertificate
public import Closure.PlanarPrimitiveExistence

@[expose] public section

/-!
# Completeness of the finite C2 and C4 certificate formats

Every proof-level C2 or C4 certificate has coefficient data and finite words
which the existing executable Boolean checker accepts. The proof first recovers
word provenance for every nonzero generated field. Zero is handled separately,
so the empty-input algebra does not require a nonexistent `Word (Fin 0)`.

These are existence/completeness theorems for the exact formats. No bounded
search is asserted to find the data, and no completeness of the coordinate C3
checker or the C1 point search is assumed.
-/

namespace Closure.PlanarFiniteCertificateCompleteness

open Closure.PlanarPolynomial (FieldData BivariateData polynomialValue)
open Closure.PlanarC1 (Word eval)
open Closure.PlanarUnifiedCertificate (Valid c2Check c4Check)

set_option maxHeartbeats 2000000
set_option Elab.async false

noncomputable section

/-- Exact word provenance, with the zero exception required for empty input. -/
theorem generated_zero_or_word (ds : List FieldData) (D : Generic.PolyDer ℚ)
    (hD : D ∈ PlanarPolynomialClosure.generated ds) :
    D = 0 ∨ ∃ w : Word (Fin ds.length), (eval ds w).value = D := by
  induction hD using LieSubalgebra.lieSpan_induction ℚ with
  | mem D hD =>
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hD
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hd
      exact Or.inr ⟨.generator i, rfl⟩
  | zero => exact Or.inl rfl
  | add D E hD hE ihD ihE =>
      rcases ihD with rfl | ⟨u, hu⟩
      · simpa only [zero_add] using ihE
      · rcases ihE with rfl | ⟨v, hv⟩
        · exact Or.inr ⟨u, by simpa only [add_zero] using hu⟩
        · exact Or.inr ⟨.add u v, by simp only [eval, FieldData.add_value, hu, hv]⟩
  | smul a D hD ihD =>
      rcases ihD with rfl | ⟨u, hu⟩
      · exact Or.inl (smul_zero a)
      · exact Or.inr ⟨.scale a u, by simp only [eval, FieldData.scale_value, hu]⟩
  | lie D E hD hE ihD ihE =>
      rcases ihD with rfl | ⟨u, hu⟩
      · exact Or.inl (zero_lie E)
      · rcases ihE with rfl | ⟨v, hv⟩
        · exact Or.inl (lie_zero D)
        · exact Or.inr ⟨.bracket u v, by simp only [eval, FieldData.bracket_value, hu, hv]⟩

theorem generated_iff_zero_or_word (ds : List FieldData) (D : Generic.PolyDer ℚ) :
    D ∈ PlanarPolynomialClosure.generated ds ↔
      D = 0 ∨ ∃ w : Word (Fin ds.length), (eval ds w).value = D := by
  constructor
  · exact generated_zero_or_word ds D
  · rintro (rfl | ⟨w, rfl⟩)
    · exact (PlanarPolynomialClosure.generated ds).zero_mem
    · exact Closure.PlanarC1.eval_mem_generated ds w

theorem nonzero_generated_has_word (ds : List FieldData) (D : Generic.PolyDer ℚ)
    (hD : D ∈ PlanarPolynomialClosure.generated ds) (hD0 : D ≠ 0) :
    ∃ w : Word (Fin ds.length), (eval ds w).value = D :=
  (generated_zero_or_word ds D hD).resolve_left hD0

/-- Every rational polynomial coefficient has a finite list representation. -/
theorem polynomialValue_surjective : Function.Surjective polynomialValue :=
  (Polynomial.Bivariate.equivMvPolynomial ℚ).surjective.comp
    Closure.PlanarPolynomial.decode_surjective

/-- Completeness direction of the four-factor independence check. -/
theorem independent_four_complete (f : Fin 4 → BivariateData)
    (hi : LinearIndependent ℚ (fun j => polynomialValue (f j))) :
    PlanarPolynomialCoordinates.independent (List.ofFn f) = true := by
  apply (PlanarPolynomialCoordinates.independent_spec (List.ofFn f)).mpr
  let e : Fin (List.ofFn f).length → Fin 4 := fun i => ⟨i.val, by simpa using i.isLt⟩
  have he : Function.Injective e := by
    intro i j hij
    exact Fin.ext (congrArg Fin.val hij)
  have hfamily : ((fun j => polynomialValue (f j)) ∘ e) =
      GreedyBasis.family polynomialValue (List.ofFn f) := by
    funext i
    change polynomialValue (f (e i)) = polynomialValue ((List.ofFn f).get i)
    rw [List.get_ofFn]
    rfl
  simpa only [hfamily] using hi.comp e he

/-- Every actual C2 witness can be expressed by finite words and coefficients
accepted by the unchanged Stage38A Boolean checker. -/
theorem c2Check_complete (ds : List FieldData) (h : Valid ds .c2) :
    ∃ (ws : Fin 4 → Word (Fin ds.length)) (v : FieldData)
      (f : Fin 4 → BivariateData) (pick : Fin 3 → Fin 4),
      c2Check ds ws v f pick = true := by
  classical
  cases h with
  | tangentWitness V hV f hf hi pick hw =>
      obtain ⟨v, hv⟩ := FieldData.value_surjective V
      choose fs hfs using fun j : Fin 4 => polynomialValue_surjective (f j)
      have hnonzero : ∀ j : Fin 4, f j • V ≠ 0 := by
        intro j hz
        apply LinearIndependent.ne_zero j hi
        apply Tangent.polynomial_smul_injective hV
        simpa only [zero_smul] using hz
      choose ws hws using fun j : Fin 4 =>
        nonzero_generated_has_word ds (f j • V) (hf j) (hnonzero j)
      have hz : PlanarDirectionTests.fieldZero v = false :=
        (PlanarDirectionTests.fieldZero_eq_false_iff v).mpr (by simpa only [hv] using hV)
      have ht : ∀ j : Fin 4, PlanarMultiplierCertificates.tangentCoefficientTest
          v (eval ds (ws j)) (fs j) = true := by
        intro j
        apply (PlanarMultiplierCertificates.tangentCoefficientTest_eq_true_iff _ _ _).mpr
        simpa only [hfs, hv] using hws j
      have hi' : PlanarPolynomialCoordinates.independent (List.ofFn fs) = true :=
        independent_four_complete fs (by simpa only [hfs] using hi)
      have hw' : PlanarDirectionTests.polynomialZero
          (PlanarUnifiedCertificate.wronskian3 v (fs (pick 0)) (fs (pick 1))
            (fs (pick 2))) = false := by
        apply (PlanarDirectionTests.polynomialZero_eq_false_iff _).mpr
        rw [PlanarUnifiedCertificate.wronskian3_value]
        simpa only [hv, hfs] using hw
      refine ⟨ws, v, fs, pick, ?_⟩
      simpa only [c2Check, Bool.and_eq_true, Bool.not_eq_true_eq_eq_false,
        decide_eq_true_eq] using And.intro hz (And.intro ht (And.intro hi' hw'))

theorem valid_c2_iff_finite_check (ds : List FieldData) :
    Valid ds .c2 ↔
      ∃ (ws : Fin 4 → Word (Fin ds.length)) (v : FieldData)
        (f : Fin 4 → BivariateData) (pick : Fin 3 → Fin 4),
        c2Check ds ws v f pick = true := by
  constructor
  · exact c2Check_complete ds
  · rintro ⟨ws, v, f, pick, h⟩
    exact PlanarUnifiedCertificate.c2Check_sound ds ws v f pick h

/-- Every actual C4 witness has finite word provenance and primitive evidence
accepted by the unchanged Stage38A Boolean checker. -/
theorem c4Check_complete (ds : List FieldData) (h : Valid ds .c4) :
    ∃ (ws : Fin 4 → Word (Fin ds.length)) (v : FieldData)
      (e : PlanarPrimitiveCertificate.Evidence), c4Check ds ws v e = true := by
  classical
  cases h with
  | transverseWitness V hV hn Q hQ hi =>
      obtain ⟨v, hv⟩ := FieldData.value_surjective V
      have hp : Generic.PrimitiveField v.value := by simpa only [hv] using hV
      obtain ⟨e, he⟩ := PlanarPrimitiveCertificate.check_complete v hp
      have hnonzero : ∀ j : Fin 4, Q j ≠ 0 := by
        intro j hz
        apply LinearIndependent.ne_zero j hi
        simp only [hz, Generic.polynomialDeterminant, Derivation.zero_apply,
          mul_zero, sub_zero]
      choose ws hws using fun j : Fin 4 =>
        nonzero_generated_has_word ds (Q j) (hQ j) (hnonzero j)
      have hn' : PlanarDirectionTests.candidateCheck ds v = true := by
        apply (PlanarDirectionTests.candidateCheck_eq_true_iff ds v hp).mpr
        exact ⟨PlanarPrimitiveCertificate.check_nonzero v e he, by simpa only [hv] using hn⟩
      have hi' : PlanarPolynomialCoordinates.independent
          (List.ofFn (fun j : Fin 4 => PlanarDirectionTests.determinant v (eval ds (ws j))))
          = true := by
        apply independent_four_complete
        simpa only [PlanarDirectionTests.determinant_value, hv, hws] using hi
      refine ⟨ws, v, e, ?_⟩
      simpa only [c4Check, Bool.and_eq_true] using (And.intro he (And.intro hn' hi'))

theorem valid_c4_iff_finite_check (ds : List FieldData) :
    Valid ds .c4 ↔
      ∃ (ws : Fin 4 → Word (Fin ds.length)) (v : FieldData)
        (e : PlanarPrimitiveCertificate.Evidence), c4Check ds ws v e = true := by
  constructor
  · exact c4Check_complete ds
  · rintro ⟨ws, v, e, h⟩
    exact PlanarUnifiedCertificate.c4Check_sound ds ws v e h

end
end Closure.PlanarFiniteCertificateCompleteness
