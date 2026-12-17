module

public import Closure.DifferentialTangentBound
public import Closure.TangentWronskian

@[expose] public section

/-!
# The actual constants-field Lie span of tangent coefficients

The coefficient space is mapped into actual derivations over the constants
field. This supplies both scalar structures needed for descent: its finite
k-dimensional image and the K-Lie algebra spanned by that image.
-/

namespace Closure.TangentSpan

noncomputable section

set_option synthInstance.maxHeartbeats 100000

open Closure.Tangent Closure.DifferentialTangent

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private theorem coefficientBracket_add_left (δ : Derivation k F F) (f g h : F) :
    (f+g)*δ h-h*δ (f+g) = (f*δ h-h*δ f)+(g*δ h-h*δ g) := by
  rw [map_add]
  ring

private theorem coefficientBracket_add_right (δ : Derivation k F F) (f g h : F) :
    f*δ (g+h)-(g+h)*δ f = (f*δ g-g*δ f)+(f*δ h-h*δ f) := by
  rw [map_add]
  ring

private theorem coefficientBracket_smul_left (δ : Derivation k F F)
    (c : constantsField δ) (f g : F) :
    (c • f)*δ g-g*δ (c • f) = c • (f*δ g-g*δ f) := by
  change ((c:F)*f)*δ g-g*δ ((c:F)*f) = (c:F)*(f*δ g-g*δ f)
  rw [Derivation.leibniz]
  have hc : δ (c:F)=0 := c.property
  simp only [hc, smul_eq_mul, mul_zero, add_zero]
  ring

private theorem coefficientBracket_smul_right (δ : Derivation k F F)
    (c : constantsField δ) (f g : F) :
    f*δ (c • g)-(c • g)*δ f = c • (f*δ g-g*δ f) := by
  change f*δ ((c:F)*g)-((c:F)*g)*δ f = (c:F)*(f*δ g-g*δ f)
  rw [Derivation.leibniz]
  have hc : δ (c:F)=0 := c.property
  simp only [hc, smul_eq_mul, mul_zero, add_zero]
  ring

theorem constantsSpan_bracketClosed (δ : Derivation k F F) (W : Submodule k F)
    (hW : BracketClosed δ W) {f g : F}
    (hf : f ∈ constantsSpan δ W) (hg : g ∈ constantsSpan δ W) :
    f*δ g-g*δ f ∈ constantsSpan δ W := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem f g hf hg => exact Submodule.subset_span (hW f hf g hg)
  | zero_left g hg => simp
  | zero_right f hf => simp
  | add_left f g h _ _ _ hf hg =>
      rw [coefficientBracket_add_left]
      exact Submodule.add_mem _ hf hg
  | add_right f g h _ _ _ hf hg =>
      rw [coefficientBracket_add_right]
      exact Submodule.add_mem _ hf hg
  | smul_left c f g _ _ h =>
      rw [coefficientBracket_smul_left]
      exact Submodule.smul_mem _ c h
  | smul_right c f g _ _ h =>
      rw [coefficientBracket_smul_right]
      exact Submodule.smul_mem _ c h

/-- Actual tangent derivations whose coefficients belong to the K-span of W. -/
def constantsLieSpan (δ : Derivation k F F) (W : Submodule k F)
    (hW : BracketClosed δ W) :
    LieSubalgebra (constantsField δ) (Derivation (constantsField δ) F F) where
  toSubmodule := (constantsSpan δ W).map (constantsTangentMultiplier δ)
  lie_mem' := by
    rintro D E ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    refine ⟨f*δ g-g*δ f, constantsSpan_bracketClosed δ W hW hf hg, ?_⟩
    exact (tangent_bracket (derivationOverConstants δ) f g).symm

/-- Coefficients and their actual tangent fields have equal K-dimension. -/
def constantsSpanEquiv {δ : Derivation k F F} (hδ : δ ≠ 0)
    (W : Submodule k F) (hW : BracketClosed δ W) :
    constantsSpan δ W ≃ₗ[constantsField δ] constantsLieSpan δ W hW :=
  Submodule.equivMapOfInjective (constantsTangentMultiplier δ)
    (constantsTangentMultiplier_injective hδ) (constantsSpan δ W)

theorem constantsLieSpan_finiteDimensional (δ : Derivation k F F)
    (W : Submodule k F) (hW : BracketClosed δ W) [FiniteDimensional k W] :
    FiniteDimensional (constantsField δ) (constantsLieSpan δ W hW) := by
  let : FiniteDimensional (constantsField δ) (constantsSpan δ W) :=
    constantsSpan_finiteDimensional δ W
  exact inferInstanceAs (FiniteDimensional (constantsField δ)
    ((constantsSpan δ W).map (constantsTangentMultiplier δ)))

theorem constantsLieSpan_finrank {δ : Derivation k F F} (hδ : δ ≠ 0)
    (W : Submodule k F) (hW : BracketClosed δ W) :
    Module.finrank (constantsField δ) (constantsLieSpan δ W hW) =
      Module.finrank (constantsField δ) (constantsSpan δ W) :=
  (constantsSpanEquiv hδ W hW).finrank_eq.symm

/-- A nonzero tangent field has a one-dimensional centralizer over the
actual constants field, in every constants-field tangent subalgebra. -/
theorem constantsLieSpan_centralizer {δ : Derivation k F F} (hδ : δ ≠ 0)
    (W : Submodule k F) (hW : BracketClosed δ W)
    (x y : constantsLieSpan δ W hW) (hx : x ≠ 0) (hxy : ⁅x,y⁆=0) :
    ∃ c : constantsField δ, y = c • x := by
  obtain ⟨f,hf,hfx⟩ := x.property
  obtain ⟨g,hg,hgy⟩ := y.property
  have hf0 : f ≠ 0 := by
    intro h
    apply hx
    apply Subtype.ext
    rw [← hfx, h]
    exact map_zero (constantsTangentMultiplier δ)
  have hbr : ⁅f • derivationOverConstants δ, g • derivationOverConstants δ⁆ = 0 := by
    have h := congrArg (fun D : constantsLieSpan δ W hW =>
      (D : Derivation (constantsField δ) F F)) hxy
    change ⁅(x : Derivation (constantsField δ) F F), (y : Derivation (constantsField δ) F F)⁆ = 0 at h
    simpa only [← hfx, ← hgy, constantsTangentMultiplier, LinearMap.coe_mk, AddHom.coe_mk] using h
  have hcoef : f*δ g-g*δ f=0 := by
    apply constantsTangentMultiplier_injective hδ
    simp only [constantsTangentMultiplier, LinearMap.coe_mk, AddHom.coe_mk]
    change (f*δ g-g*δ f) • derivationOverConstants δ = 0 • derivationOverConstants δ
    have he := tangent_bracket (derivationOverConstants δ) f g
    simp only [derivationOverConstants_apply] at he
    rw [← he, hbr, zero_smul]
  have hratio : g/f ∈ constantsField δ :=
    (tangent_commute_iff_ratio_constant hδ f g hf0).mp (by
      rw [tangent_bracket, hcoef, zero_smul])
  refine ⟨⟨g/f,hratio⟩, ?_⟩
  apply Subtype.ext
  change (y : Derivation (constantsField δ) F F) =
    (⟨g/f,hratio⟩ : constantsField δ) • (x : Derivation (constantsField δ) F F)
  rw [← hfx, ← hgy]
  apply Derivation.ext
  intro u
  change g * δ u = (g/f) * (f * δ u)
  rw [← mul_assoc, div_mul_cancel₀ _ hf0]

/-- The original coefficient space mapped into its constants-field Lie span. -/
def coefficientsIntoSpan (δ : Derivation k F F) (W : Submodule k F)
    (hW : BracketClosed δ W) : W →ₗ[k] constantsLieSpan δ W hW where
  toFun f := ⟨constantsTangentMultiplier δ (f:F),
    ⟨f, Submodule.subset_span f.property, rfl⟩⟩
  map_add' f g := by
    apply Subtype.ext
    exact map_add (constantsTangentMultiplier δ) (f:F) (g:F)
  map_smul' c f := by
    apply Subtype.ext
    exact ((constantsTangentMultiplier δ).restrictScalars k).map_smul c f

theorem coefficientsIntoSpan_injective {δ : Derivation k F F} (hδ : δ ≠ 0)
    (W : Submodule k F) (hW : BracketClosed δ W) :
    Function.Injective (coefficientsIntoSpan δ W hW) := by
  intro f g h
  apply Subtype.ext
  apply constantsTangentMultiplier_injective hδ
  exact congrArg (fun D : constantsLieSpan δ W hW =>
    (D : Derivation (constantsField δ) F F)) h

/-- The finite k-dimensional algebra of original coefficients inside its K-span. -/
def baseSubspace (δ : Derivation k F F) (W : Submodule k F)
    (hW : BracketClosed δ W) : Submodule k (constantsLieSpan δ W hW) :=
  (coefficientsIntoSpan δ W hW).range

def coefficientsEquivBase {δ : Derivation k F F} (hδ : δ ≠ 0)
    (W : Submodule k F) (hW : BracketClosed δ W) :
    W ≃ₗ[k] baseSubspace δ W hW :=
  LinearEquiv.ofInjective (coefficientsIntoSpan δ W hW)
    (coefficientsIntoSpan_injective hδ W hW)

theorem baseSubspace_finiteDimensional (δ : Derivation k F F)
    (W : Submodule k F) (hW : BracketClosed δ W) [FiniteDimensional k W] :
    FiniteDimensional k (baseSubspace δ W hW) :=
  inferInstanceAs (FiniteDimensional k (coefficientsIntoSpan δ W hW).range)

theorem baseSubspace_finrank {δ : Derivation k F F} (hδ : δ ≠ 0)
    (W : Submodule k F) (hW : BracketClosed δ W) :
    Module.finrank k (baseSubspace δ W hW) = Module.finrank k W :=
  (coefficientsEquivBase hδ W hW).finrank_eq.symm

theorem baseSubspace_bracketClosed (δ : Derivation k F F)
    (W : Submodule k F) (hW : BracketClosed δ W)
    {x y : constantsLieSpan δ W hW}
    (hx : x ∈ baseSubspace δ W hW) (hy : y ∈ baseSubspace δ W hW) :
    ⁅x,y⁆ ∈ baseSubspace δ W hW := by
  obtain ⟨f,rfl⟩ := hx
  obtain ⟨g,rfl⟩ := hy
  refine ⟨⟨(f:F)*δ (g:F)-(g:F)*δ (f:F), hW f f.property g g.property⟩, ?_⟩
  apply Subtype.ext
  exact (tangent_bracket (derivationOverConstants δ) f g).symm


/-- The original k-subspace spans the entire constants-field Lie algebra. -/
theorem baseSubspace_span_eq_top (δ : Derivation k F F)
    (W : Submodule k F) (hW : BracketClosed δ W) :
    Submodule.span (constantsField δ)
      (baseSubspace δ W hW : Set (constantsLieSpan δ W hW)) = ⊤ := by
  apply (Submodule.span_val_image_eq_iff (constantsLieSpan δ W hW).toSubmodule
    (baseSubspace δ W hW : Set (constantsLieSpan δ W hW))).mp
  have himage :
      Subtype.val '' (baseSubspace δ W hW : Set (constantsLieSpan δ W hW)) =
        (constantsTangentMultiplier δ) '' (W : Set F) := by
    ext D
    constructor
    · rintro ⟨x,⟨f,rfl⟩,rfl⟩
      exact ⟨f,f.property,rfl⟩
    · rintro ⟨f,hf,rfl⟩
      exact ⟨coefficientsIntoSpan δ W hW ⟨f,hf⟩, ⟨⟨f,hf⟩,rfl⟩,rfl⟩
  calc
    Submodule.span (constantsField δ)
        (Subtype.val '' (baseSubspace δ W hW : Set (constantsLieSpan δ W hW))) =
      Submodule.span (constantsField δ)
        ((constantsTangentMultiplier δ) '' (W : Set F)) :=
          congrArg (Submodule.span (constantsField δ)) himage
    _ = (constantsLieSpan δ W hW).toSubmodule :=
      (Submodule.map_span (constantsTangentMultiplier δ) (W : Set F)).symm

end
end Closure.TangentSpan
