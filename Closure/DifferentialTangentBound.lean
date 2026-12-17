module

public import Closure.DifferentialTaylor
public import Closure.DifferentialWronskian
public import Closure.FormalLineBound

@[expose] public section

/-!
# Constants-field rank bound for finite tangent Lie algebras

The differential Taylor map embeds a coefficient space into formal series.
Extending its image span to the coefficient field preserves finite generation
and bracket closure; the Wronskian preserves constants-field independence.
-/

namespace Closure.DifferentialTangent

noncomputable section

open PowerSeries Closure.Tangent Closure.FormalLeaf Closure.Wronskian

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

def BracketClosed (δ : Derivation k F F) (W : Submodule k F) : Prop :=
  ∀ f ∈ W, ∀ g ∈ W, f * δ g - g * δ f ∈ W

def formalSpan (δ : Derivation k F F) (W : Submodule k F) :
    Submodule F (PowerSeries F) :=
  Submodule.span F (Set.range (fun f : W => taylor δ (f : F)))

theorem taylor_mem_formalSpan (δ : Derivation k F F) (W : Submodule k F)
    {f : F} (hf : f ∈ W) : taylor δ f ∈ formalSpan δ W :=
  Submodule.subset_span ⟨⟨f,hf⟩,rfl⟩

theorem formalSpan_eq_basis_span (δ : Derivation k F F) (W : Submodule k F)
    [FiniteDimensional k W] :
    formalSpan δ W = Submodule.span F
      (Set.range (fun i => taylor δ ((Module.finBasis k W i : W) : F))) := by
  let b := Module.finBasis k W
  let G : W →ₗ[k] PowerSeries F := (taylor δ).comp W.subtype
  let U := Submodule.span F (Set.range (fun i => G (b i)))
  change Submodule.span F (Set.range G) = U
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    rw [← b.sum_repr f, map_sum]
    apply Submodule.sum_mem
    intro j hj
    rw [map_smul]
    exact (U.restrictScalars k).smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨b i,rfl⟩

theorem formalSpan_finiteDimensional (δ : Derivation k F F) (W : Submodule k F)
    [FiniteDimensional k W] : FiniteDimensional F (formalSpan δ W) := by
  rw [formalSpan_eq_basis_span δ W]
  exact FiniteDimensional.span_of_finite F (Set.finite_range _)

/-- The actual scalar extension of a coefficient space to the constants field. -/
def constantsSpan (δ : Derivation k F F) (W : Submodule k F) :
    Submodule (constantsField δ) F :=
  Submodule.span (constantsField δ) (W : Set F)

theorem constantsSpan_eq_basis_span (δ : Derivation k F F) (W : Submodule k F)
    [FiniteDimensional k W] :
    constantsSpan δ W = Submodule.span (constantsField δ)
      (Set.range (fun i => ((Module.finBasis k W i : W) : F))) := by
  let b := Module.finBasis k W
  let U := Submodule.span (constantsField δ) (Set.range (fun i => (b i : F)))
  change Submodule.span (constantsField δ) (W : Set F) = U
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro f hf
    have heq := congrArg W.subtype (b.sum_repr (⟨f,hf⟩ : W))
    rw [map_sum] at heq
    change W.subtype ⟨f,hf⟩ ∈ U
    rw [← heq]
    apply Submodule.sum_mem
    intro j hj
    rw [map_smul]
    exact (U.restrictScalars k).smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span (b i).property

theorem constantsSpan_finiteDimensional (δ : Derivation k F F) (W : Submodule k F)
    [FiniteDimensional k W] : FiniteDimensional (constantsField δ) (constantsSpan δ W) := by
  rw [constantsSpan_eq_basis_span δ W]
  exact FiniteDimensional.span_of_finite (constantsField δ) (Set.finite_range _)

private theorem formalBracket_add_left (f g h : PowerSeries F) :
    Closure.FormalLine.bracket (f+g) h =
      Closure.FormalLine.bracket f h + Closure.FormalLine.bracket g h := by
  simp only [Closure.FormalLine.bracket, map_add]
  ring

private theorem formalBracket_add_right (f g h : PowerSeries F) :
    Closure.FormalLine.bracket f (g+h) =
      Closure.FormalLine.bracket f g + Closure.FormalLine.bracket f h := by
  simp only [Closure.FormalLine.bracket, map_add]
  ring

private theorem formalBracket_smul_left (c : F) (f g : PowerSeries F) :
    Closure.FormalLine.bracket (c • f) g = c • Closure.FormalLine.bracket f g := by
  simp only [Closure.FormalLine.bracket, Derivation.map_smul,
    smul_mul_assoc, mul_smul_comm, smul_sub]

private theorem formalBracket_smul_right (c : F) (f g : PowerSeries F) :
    Closure.FormalLine.bracket f (c • g) = c • Closure.FormalLine.bracket f g := by
  simp only [Closure.FormalLine.bracket, Derivation.map_smul,
    smul_mul_assoc, mul_smul_comm, smul_sub]

variable [CharZero F]

theorem taylor_constants_smul (δ : Derivation k F F) (u : constantsField δ) (f : F) :
    taylor δ (u • f) = (u : F) • taylor δ f := by
  change taylor δ ((u : F) * f) = _
  rw [taylor_mul, taylor_constant δ (u : F) u.property, smul_eq_C_mul]

theorem taylor_mem_formalSpan_of_mem_constantsSpan
    (δ : Derivation k F F) (W : Submodule k F) {f : F}
    (hf : f ∈ constantsSpan δ W) : taylor δ f ∈ formalSpan δ W := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact taylor_mem_formalSpan δ W hf
  | zero => simpa only [map_zero] using (formalSpan δ W).zero_mem
  | add f g hf hg ihf ihg =>
      rw [map_add]
      exact Submodule.add_mem _ ihf ihg
  | smul c f hf ih =>
      rw [taylor_constants_smul]
      exact Submodule.smul_mem _ (c : F) ih

theorem formalSpan_bracketClosed (δ : Derivation k F F) (W : Submodule k F)
    (hW : BracketClosed δ W) : Closure.FormalLine.BracketClosed (formalSpan δ W) := by
  intro f hf g hg
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem f g hf hg =>
      obtain ⟨u,rfl⟩ := hf
      obtain ⟨v,rfl⟩ := hg
      change taylor δ (u : F) * derivative (taylor δ (v : F)) -
        taylor δ (v : F) * derivative (taylor δ (u : F)) ∈ _
      rw [← taylor_bracket]
      exact taylor_mem_formalSpan δ W (hW u u.property v v.property)
  | zero_left g hg => simp [Closure.FormalLine.bracket]
  | zero_right f hf => simp [Closure.FormalLine.bracket]
  | add_left f g h _ _ _ hf hg =>
      rw [formalBracket_add_left]
      exact Submodule.add_mem _ hf hg
  | add_right f g h _ _ _ hf hg =>
      rw [formalBracket_add_right]
      exact Submodule.add_mem _ hf hg
  | smul_left c f g _ _ h =>
      rw [formalBracket_smul_left]
      exact Submodule.smul_mem _ c h
  | smul_right c f g _ _ h =>
      rw [formalBracket_smul_right]
      exact Submodule.smul_mem _ c h

/-- Jets of a formal series are linear over its coefficient field. -/
def seriesJet (n : ℕ) : PowerSeries F →ₗ[F] (Fin n → F) :=
  LinearMap.pi (fun i => (coeff 0).comp (derivative.toLinearMap ^ i.val))

omit [CharZero F] in
theorem seriesJet_apply (n : ℕ) (f : PowerSeries F) (i : Fin n) :
    seriesJet n f i = constantCoeff (derivative^[i.val] f) := by
  change coeff 0 ((derivative.toLinearMap ^ i.val) f) = _
  rw [Module.End.pow_apply, coeff_zero_eq_constantCoeff]
  rfl

theorem seriesJet_taylor (δ : Derivation k F F) (n : ℕ) (f : F) (i : Fin n) :
    seriesJet n (taylor δ f) i = (δ^[i.val]) f := by
  rw [seriesJet_apply, constantCoeff_iterate_derivative_taylor]

/-- Constants-field independent coefficients give independent formal-leaf
images even after extending scalars to the whole differential field. -/
theorem taylor_family_linearIndependent (δ : Derivation k F F) {n : ℕ} (f : Fin n → F)
    (hf : LinearIndependent (constantsField δ) f) :
    LinearIndependent F (fun j => taylor δ (f j)) := by
  have hw := wronskian_ne_zero_of_linearIndependent δ f hf
  have hcols : LinearIndependent F (wronskianMatrix δ f).col :=
    Matrix.mulVec_injective_iff.mp (Matrix.mulVec_injective_of_det_ne_zero hw)
  apply LinearIndependent.of_comp (seriesJet n)
  have heq : (seriesJet n) ∘ (fun j => taylor δ (f j)) = (wronskianMatrix δ f).col := by
    funext j i
    exact seriesJet_taylor δ n (f j) i
  rw [heq]
  exact hcols

/-- A finite-dimensional tangent Lie coefficient space has constants-field
rank at most three, without choosing an analytic integral curve. -/
theorem constantsIndependent_card_le_three (δ : Derivation k F F) (W : Submodule k F)
    [FiniteDimensional k W] (hW : BracketClosed δ W)
    {n : ℕ} (f : Fin n → F) (hfW : ∀ j, f j ∈ W)
    (hlin : LinearIndependent (constantsField δ) f) : n ≤ 3 := by
  let L := formalSpan δ W
  let : FiniteDimensional F L := formalSpan_finiteDimensional δ W
  have hlinL : LinearIndependent F
      (fun j => (⟨taylor δ (f j), taylor_mem_formalSpan δ W (hfW j)⟩ : L)) := by
    apply LinearIndependent.of_comp L.subtype
    exact taylor_family_linearIndependent δ f hlin
  have hcard : n ≤ Module.finrank F L := by
    simpa using hlinL.fintype_card_le_finrank
  exact hcard.trans (Closure.FormalLine.finrank_le_three L (formalSpan_bracketClosed δ W hW))

/-- The literal constants-field dimension bound for the scalar extension of W. -/
theorem constantsSpan_finrank_le_three (δ : Derivation k F F) (W : Submodule k F)
    [FiniteDimensional k W] (hW : BracketClosed δ W) :
    Module.finrank (constantsField δ) (constantsSpan δ W) ≤ 3 := by
  let K := constantsField δ
  let J := constantsSpan δ W
  let L := formalSpan δ W
  let : FiniteDimensional K J := constantsSpan_finiteDimensional δ W
  let : FiniteDimensional F L := formalSpan_finiteDimensional δ W
  let b := Module.finBasis K J
  let f : Fin (Module.finrank K J) → F := fun j => (b j : F)
  have hlin : LinearIndependent K f :=
    b.linearIndependent.map' J.subtype (Submodule.ker_subtype _)
  have hlinL : LinearIndependent F
      (fun j => (⟨taylor δ (f j),
        taylor_mem_formalSpan_of_mem_constantsSpan δ W (b j).property⟩ : L)) := by
    apply LinearIndependent.of_comp L.subtype
    exact taylor_family_linearIndependent δ f hlin
  have hcard : Module.finrank K J ≤ Module.finrank F L := by
    simpa using hlinL.fintype_card_le_finrank
  exact hcard.trans (Closure.FormalLine.finrank_le_three L (formalSpan_bracketClosed δ W hW))

theorem wronskian_card_le_three (δ : Derivation k F F) (W : Submodule k F)
    [FiniteDimensional k W] (hW : BracketClosed δ W)
    {n : ℕ} (f : Fin n → F) (hfW : ∀ j, f j ∈ W)
    (hw : wronskian δ f ≠ 0) : n ≤ 3 :=
  constantsIndependent_card_le_three δ W hW f hfW
    ((wronskian_ne_zero_iff_linearIndependent δ f).mp hw)

theorem not_finiteDimensional_of_wronskian_four
    (δ : Derivation k F F) (W : Submodule k F) (hW : BracketClosed δ W)
    (f : Fin 4 → F) (hfW : ∀ j, f j ∈ W) (hw : wronskian δ f ≠ 0) :
    ¬ FiniteDimensional k W := by
  intro hfin
  let := hfin
  have h := wronskian_card_le_three δ W hW f hfW hw
  omega

end
end Closure.DifferentialTangent
