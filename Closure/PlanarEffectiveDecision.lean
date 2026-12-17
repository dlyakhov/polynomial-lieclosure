module

public import Closure.PlanarC1AlgebraicCodeSearch
public import Closure.PlanarTransversalCodeSearch
public import Closure.PlanarC1AlgebraicExistence

@[expose] public section

/-! # Effective decision for finite rational polynomial families on the plane

The final checker combines four finite certificate formats with the existing
finite-dimensional closure search. Structural completeness retains the
algebraic C1 direction and the strong C3 orbit until their finite codes have
been constructed.
-/
namespace Closure.PlanarEffectiveDecision
open Closure.Generic
open Closure.PlanarPolynomial (FieldData)
open Closure.PlanarC1 (Word eval)
open Closure.PlanarUnifiedCertificate (Kind Valid)
open Closure.PlanarC1AlgebraicExistence (AlgebraicLocalWitness)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

attribute [local instance] Closure.PlanarTangentRankCompleteness.parameterRationalAlgebra

/-- Retain the exact nonabelian branch, rather than forgetting it into an
arbitrary proof-level C1 witness before constructing a finite code. -/
theorem nonabelian_or_normalized_direction (ds : List FieldData)
    (hinf : ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds)) :
    (¬ HigherAbelian (genericAlgebra (PlanarPolynomialClosure.generated ds))) ∨
      ∃ V : PolyDer ℚ, PlanarDirectionDiscovery.ValidDirection ds V := by
  classical
  by_cases ha : HigherAbelian (genericAlgebra (PlanarPolynomialClosure.generated ds))
  · right
    by_cases hOne : PlanarRankOnePreparation.rankOneTest ds = true
    · obtain ⟨c,hc⟩ := (PlanarRankOnePreparation.prepare_exists_iff ds).mpr hOne
      exact ⟨c.direction.value,PlanarRankOnePreparation.prepare_sound ds c hc⟩
    · have hpair : ¬ (∀ d ∈ ds, ∀ e ∈ ds, polynomialDeterminant d.value e.value = 0) := by
        intro h
        exact hOne ((PlanarRankOnePreparation.rankOneTest_eq_true_iff ds).mpr h)
      push Not at hpair
      obtain ⟨d,hd,e,he,hdet⟩ := hpair
      exact Tangent.abelian_generic_normalizedBy (PlanarPolynomialClosure.generated ds) hinf
        (LieSubalgebra.subset_lieSpan (List.mem_map.mpr ⟨d,hd,rfl⟩))
        (LieSubalgebra.subset_lieSpan (List.mem_map.mpr ⟨e,he,rfl⟩)) hdet ha
  · exact Or.inl ha

/-- The algebraic local witness is bound to finite source words in the input. -/
theorem algebraic_words_of_nonabelian_generic (ds : List FieldData)
    (hinf : ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds))
    (hna : ¬ HigherAbelian (genericAlgebra (PlanarPolynomialClosure.generated ds))) :
    ∃ (u v : Word (Fin ds.length)) (p : Fin 2 → ℚ),
      AlgebraicLocalWitness p (eval ds u).value (eval ds v).value := by
  obtain ⟨p,D,E,hD,hE,hw⟩ :=
    PlanarC1AlgebraicExistence.algebraic_pair_of_nonabelian_generic ds hinf hna
  obtain ⟨u,hu⟩ := PlanarFiniteCertificateCompleteness.nonzero_generated_has_word ds D hD hw.nonzero.1
  obtain ⟨v,hv⟩ := PlanarFiniteCertificateCompleteness.nonzero_generated_has_word ds E hE hw.nonzero.2
  exact ⟨u,v,p,by simpa only [hu,hv] using hw⟩

/-- Structural finite coverage of the normalized branch. -/
theorem normalized_negative_complete (ds : List FieldData) (c1 : ℕ → Bool)
    (V : PolyDer ℚ) (hdir : PlanarDirectionDiscovery.ValidDirection ds V)
    (hinf : ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds)) :
    ∃ n, PlanarTransversalCodeSearch.allAt ds c1 n = true := by
  rcases PlanarStrongOrbitCompleteness.normalized_infinite_has_strong_alternative ds V hdir hinf with
    h2 | h3 | h4
  · obtain ⟨n,hn⟩ := PlanarFiniteCodeSearch.c2At_complete ds h2
    exact ⟨n,by simp [PlanarTransversalCodeSearch.allAt,PlanarFiniteCodeSearch.allAt,hn]⟩
  · obtain ⟨n,hn⟩ := PlanarTransversalCodeSearch.c3At_complete ds
      (PlanarTransversalCompleteness.strongOrbit_checkPolynomial_complete ds h3)
    exact ⟨n,by simp [PlanarTransversalCodeSearch.allAt,PlanarFiniteCodeSearch.allAt,hn]⟩
  · obtain ⟨n,hn⟩ := PlanarFiniteCodeSearch.c4At_complete ds h4
    exact ⟨n,by simp [PlanarTransversalCodeSearch.allAt,PlanarFiniteCodeSearch.allAt,hn]⟩

/-- Recover the exact positive closure result from any finite fair-search round. -/
theorem round_finite_closed (ds : List FieldData) (test : ℕ → Bool) (n : ℕ)
    (bs : List FieldData) (h : PlanarFairSearch.round ds test n = .finite bs) :
    PlanarPolynomialClosure.check ds n = .closed bs := by
  unfold PlanarFairSearch.round at h
  split at h
  · rename_i b he
    cases h
    exact he
  · split at h <;> contradiction

/-- The fixed four-format Boolean checker; no completeness oracle is an input. -/
def allAt (ds : List FieldData) (n : ℕ) : Bool :=
  PlanarTransversalCodeSearch.allAt ds (PlanarC1AlgebraicCodeSearch.c1At ds) n

theorem allAt_sound (ds : List FieldData) (n : ℕ) (h : allAt ds n = true) :
    ∃ kind : Kind, Valid ds kind :=
  PlanarTransversalCodeSearch.allAt_sound ds (PlanarC1AlgebraicCodeSearch.c1At ds)
    (PlanarC1AlgebraicCodeSearch.c1At_sound ds) n h

/-- Unconditional finite negative coverage for every infinite rational input. -/
theorem negative_complete (ds : List FieldData)
    (hinf : ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds)) :
    ∃ n, allAt ds n = true := by
  rcases nonabelian_or_normalized_direction ds hinf with hna | ⟨V,hdir⟩
  · obtain ⟨u,v,p,hw⟩ := algebraic_words_of_nonabelian_generic ds hinf hna
    obtain ⟨q,hq⟩ := PlanarC1AlgebraicFiniteCheck.check_complete ds u v p hw
    obtain ⟨n,hn⟩ := PlanarC1AlgebraicCodeSearch.c1At_complete ds ⟨u,v,q,hq⟩
    exact ⟨n,by simp [allAt,PlanarTransversalCodeSearch.allAt,PlanarFiniteCodeSearch.allAt,hn]⟩
  · exact normalized_negative_complete ds (PlanarC1AlgebraicCodeSearch.c1At ds) V hdir hinf

theorem infinite_iff_finite_code (ds : List FieldData) :
    (¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds)) ↔
      ∃ n, allAt ds n = true := by
  constructor
  · exact negative_complete ds
  · rintro ⟨n,hn⟩
    obtain ⟨kind,hv⟩ := allAt_sound ds n hn
    exact PlanarUnifiedCertificate.sound ds kind hv

/-- Every finite rational input reaches a decisive total round. -/
theorem eventually_decisive (ds : List FieldData) :
    ∃ n, PlanarFairSearch.decisive (PlanarFairSearch.round ds (allAt ds) n) :=
  PlanarFairSearch.eventually_decisive ds (allAt ds) (negative_complete ds)

/-- Actual unbounded search with a proved stopping condition. Its coverage
proof is erased; computation examines only rational finite coefficient data. -/
def firstBudget (ds : List FieldData) : ℕ :=
  PlanarFairSearch.firstBudget ds (allAt ds) (negative_complete ds)

def solve (ds : List FieldData) : PlanarFairSearch.Answer :=
  PlanarFairSearch.solve ds (allAt ds) (negative_complete ds)

theorem solve_decisive (ds : List FieldData) : PlanarFairSearch.decisive (solve ds) :=
  PlanarFairSearch.solve_decisive ds (allAt ds) (negative_complete ds)

theorem solve_not_pending (ds : List FieldData) : solve ds ≠ .pending := by
  intro h
  have hd := solve_decisive ds
  simp [h,PlanarFairSearch.decisive] at hd

theorem before_firstBudget (ds : List FieldData) (n : ℕ) (hn : n < firstBudget ds) :
    PlanarFairSearch.round ds (allAt ds) n = .pending :=
  PlanarFairSearch.before_firstBudget ds (allAt ds) (negative_complete ds) n hn

theorem solve_infinite_iff (ds : List FieldData) :
    solve ds = .infinite ↔ ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) :=
  PlanarFairSearch.solve_infinite_iff ds (allAt ds) (allAt_sound ds) (negative_complete ds)

theorem solve_finite_iff (ds : List FieldData) :
    (∃ bs, solve ds = .finite bs) ↔ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) :=
  PlanarFairSearch.solve_finite_iff ds (allAt ds) (allAt_sound ds) (negative_complete ds)

/-- Extract the exact accepted positive closure check behind a returned basis. -/
theorem solve_finite_closed (ds bs : List FieldData) (h : solve ds = .finite bs) :
    PlanarPolynomialClosure.check ds (firstBudget ds) = .closed bs := by
  exact round_finite_closed ds (allAt ds) (firstBudget ds) bs h

/-- The returned finite list is independent, spans the whole generated algebra,
and has length equal to its dimension. -/
theorem solve_finite_basis (ds bs : List FieldData) (h : solve ds = .finite bs) :
    LinearIndependent ℚ (GreedyBasis.family FieldData.value bs) ∧
      GreedyBasis.listSpan (k := ℚ) FieldData.value bs =
        (PlanarPolynomialClosure.generated ds).toSubmodule ∧
      FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) ∧
      Module.finrank ℚ (PlanarPolynomialClosure.generated ds) = bs.length :=
  PlanarPolynomialClosure.check_closed_sound ds (firstBudget ds) bs (solve_finite_closed ds bs h)

/-- A computable `Decidable` instance, supplied explicitly to avoid global
instance-search side effects. -/
def finiteDecision (ds : List FieldData) :
    Decidable (FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds)) :=
  match h : solve ds with
  | .pending => False.elim (solve_not_pending ds h)
  | .finite bs => isTrue (solve_finite_basis ds bs h).2.2.1
  | .infinite => isFalse ((solve_infinite_iff ds).mp h)

def isFinite (ds : List FieldData) : Bool :=
  @decide (FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds)) (finiteDecision ds)

theorem isFinite_iff (ds : List FieldData) :
    isFinite ds = true ↔ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) := by
  unfold isFinite
  simp only [decide_eq_true_eq]

/-- The same answer classifies the complex Lie algebra generated by the
coefficientwise images of this rational input. -/
theorem solve_complex_infinite_iff (ds : List FieldData) :
    solve ds = .infinite ↔
      ¬ FiniteDimensional ℂ
        (LieSubalgebra.lieSpan ℂ Plane.PlaneDerivation
          (Set.range (Plane.C1.FiniteStage.complexFamily ds))) := by
  rw [PlanarCompleteness.finite_complex_iff_finite_rational,solve_infinite_iff]

theorem solve_complex_finite_iff (ds : List FieldData) :
    (∃ bs, solve ds = .finite bs) ↔
      FiniteDimensional ℂ
        (LieSubalgebra.lieSpan ℂ Plane.PlaneDerivation
          (Set.range (Plane.C1.FiniteStage.complexFamily ds))) := by
  rw [PlanarCompleteness.finite_complex_iff_finite_rational,solve_finite_iff]

theorem solve_finite_complex_finrank (ds bs : List FieldData) (h : solve ds = .finite bs) :
    Module.finrank ℂ
      (LieSubalgebra.lieSpan ℂ Plane.PlaneDerivation
        (Set.range (Plane.C1.FiniteStage.complexFamily ds))) = bs.length := by
  obtain ⟨_hli,_hspan,hfd,hrank⟩ := solve_finite_basis ds bs h
  let := hfd
  rw [← Plane.C1.FiniteStage.baseAlgebra_generated_eq_complexLieSpan ds]
  change Module.finrank ℂ (Generic.baseSubspace (K := ℂ)
    (PlanarPolynomialClosure.generated ds).toSubmodule) = bs.length
  rw [Generic.baseSubspace_finrank]
  exact hrank

end Closure.PlanarEffectiveDecision
