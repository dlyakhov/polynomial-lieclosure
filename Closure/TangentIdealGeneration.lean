module

public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic

@[expose] public section

/-!
# Ideal generation from quotient relations

The ideal is described by actual finite iterated adjoints of input
generators applied to residual fields. Stability under the input generators
extends to their Lie algebra by Jacobi.
-/

namespace Closure.Tangent

noncomputable section

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

def GeneratorStable (S : Set L) (W : Submodule k L) : Prop :=
  ∀ x ∈ S, ∀ y ∈ W, ⁅x,y⁆ ∈ W

/-- Stability under generators extends to every element of their Lie span. -/
theorem generatorStable_lieSpan (S : Set L) (W : Submodule k L)
    (hstable : GeneratorStable S W) :
    ∀ x ∈ LieSubalgebra.lieSpan k L S, ∀ y ∈ W, ⁅x,y⁆ ∈ W := by
  intro x hx
  induction hx using LieSubalgebra.lieSpan_induction k with
  | mem x hx => exact hstable x hx
  | zero => intro y hy; simp
  | add x z hx hz ihx ihz =>
      intro y hy
      simpa only [add_lie] using W.add_mem (ihx y hy) (ihz y hy)
  | smul a x hx ihx =>
      intro y hy
      simpa only [smul_lie] using W.smul_mem a (ihx y hy)
  | lie x z hx hz ihx ihz =>
      intro y hy
      rw [lie_lie]
      exact W.sub_mem (ihx _ (ihz y hy)) (ihz _ (ihx y hy))

theorem generatorStable_all (S : Set L) (W : Submodule k L)
    (hgen : LieSubalgebra.lieSpan k L S = ⊤) (hstable : GeneratorStable S W) :
    ∀ x : L, ∀ y ∈ W, ⁅x,y⁆ ∈ W := by
  intro x
  apply generatorStable_lieSpan S W hstable x
  rw [hgen]
  trivial

/-- A generator-stable subspace is an actual Lie ideal when the generators
generate the whole ambient Lie algebra. -/
def generatorStableIdeal (S : Set L) (W : Submodule k L)
    (hgen : LieSubalgebra.lieSpan k L S = ⊤) (hstable : GeneratorStable S W) :
    LieIdeal k L :=
  { W with lie_mem := fun {x y} hy => generatorStable_all S W hgen hstable x y hy }

@[simp] theorem generatorStableIdeal_toSubmodule (S : Set L) (W : Submodule k L)
    (hgen : LieSubalgebra.lieSpan k L S = ⊤) (hstable : GeneratorStable S W) :
    (generatorStableIdeal S W hgen hstable).toSubmodule = W := rfl

/-- A finite word of adjoints; the first list element is the outermost
adjoint, and the empty word is the original residual. -/
def adWord : List L → L → L
  | [], y => y
  | x :: xs, y => ⁅x, adWord xs y⁆

def adjointWordImages (S R : Set L) : Set L :=
  {z | ∃ xs : List L, (∀ x ∈ xs, x ∈ S) ∧ ∃ r ∈ R, z = adWord xs r}

def adjointSpan (S R : Set L) : Submodule k L :=
  Submodule.span k (adjointWordImages S R)

/-- Membership is a finite sum of explicitly recorded adjoint words. -/
theorem mem_adjointSpan_iff (S R : Set L) (z : L) :
    z ∈ adjointSpan (k := k) S R ↔
      ∃ (n : ℕ) (a : Fin n → k) (xs : Fin n → List L) (r : Fin n → L),
        (∀ i, ∀ x ∈ xs i, x ∈ S) ∧ (∀ i, r i ∈ R) ∧
          ∑ i, a i • adWord (xs i) (r i) = z := by
  change z ∈ Submodule.span k (adjointWordImages S R) ↔ _
  rw [Submodule.mem_span_set']
  constructor
  · rintro ⟨n, a, g, hg⟩
    choose xs hxs r hr heq using (fun i => (g i).property)
    refine ⟨n, a, xs, r, hxs, hr, ?_⟩
    simpa only [heq] using hg
  · rintro ⟨n, a, xs, r, hxs, hr, hz⟩
    refine ⟨n, a, fun i => ⟨adWord (xs i) (r i), xs i, hxs i, r i, hr i, rfl⟩, hz⟩

theorem residual_mem_adjointSpan (S R : Set L) {r : L} (hr : r ∈ R) :
    r ∈ adjointSpan (k := k) S R := by
  exact Submodule.subset_span ⟨[], by simp, r, hr, rfl⟩

theorem adjointSpan_generatorStable (S R : Set L) :
    GeneratorStable S (adjointSpan (k := k) S R) := by
  intro x hx y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨xs, hxs, r, hr, rfl⟩ := hy
      apply Submodule.subset_span
      refine ⟨x :: xs, ?_, r, hr, rfl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hx
      · exact hxs z hz
  | zero => simp
  | add y z hy hz ihy ihz =>
      simpa only [lie_add] using (adjointSpan (k := k) S R).add_mem ihy ihz
  | smul a y hy ihy =>
      simpa only [lie_smul] using (adjointSpan (k := k) S R).smul_mem a ihy

/-- The adjoint-word span is the smallest generator-stable subspace
containing all residuals. -/
theorem adjointSpan_le_of_stable (S R : Set L) (W : Submodule k L)
    (hR : R ⊆ W) (hstable : GeneratorStable S W) : adjointSpan S R ≤ W := by
  apply Submodule.span_le.mpr
  rintro z ⟨xs, hxs, r, hr, rfl⟩
  induction xs with
  | nil => exact hR hr
  | cons x xs ih =>
      exact hstable x (hxs x (by simp)) _ (ih (fun z hz => hxs z (by simp [hz])))

theorem adjointSpan_le_ideal (S R : Set L) (I : LieIdeal k L) (hR : R ⊆ I) :
    adjointSpan S R ≤ I.toSubmodule :=
  adjointSpan_le_of_stable S R I.toSubmodule hR (fun _ _ _ hy => I.lie_mem hy)

/-- The explicit finite-word formula equals mathlib's generated Lie ideal. -/
theorem adjointSpan_eq_idealSpan (S R : Set L)
    (hgen : LieSubalgebra.lieSpan k L S = ⊤) :
    adjointSpan (k := k) S R = (LieSubmodule.lieSpan k L R).toSubmodule := by
  apply le_antisymm
  · exact adjointSpan_le_ideal S R _ LieSubmodule.subset_lieSpan
  · let J := generatorStableIdeal S (adjointSpan (k := k) S R) hgen
      (adjointSpan_generatorStable S R)
    have hJ : LieSubmodule.lieSpan k L R ≤ J :=
      LieSubmodule.lieSpan_le.mpr (fun _ hr => residual_mem_adjointSpan S R hr)
    exact hJ

/-- Bilinearity extends a bracket condition on a family to its linear span. -/
theorem lie_span_mem_of_pairwise (Q : Set L) (P : Submodule k L)
    (hQQ : ∀ q ∈ Q, ∀ r ∈ Q, ⁅q,r⁆ ∈ P) :
    ∀ x ∈ Submodule.span k Q, ∀ y ∈ Submodule.span k Q, ⁅x,y⁆ ∈ P := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact hQQ x hx y hy
      | zero => simp
      | add y z hy hz ihy ihz => simpa only [lie_add] using P.add_mem ihy ihz
      | smul a y hy ihy => simpa only [lie_smul] using P.smul_mem a ihy
  | zero => intro y hy; simp
  | add x z hx hz ihx ihz =>
      intro y hy
      simpa only [add_lie] using P.add_mem (ihx y hy) (ihz y hy)
  | smul a x hx ihx =>
      intro y hy
      simpa only [smul_lie] using P.smul_mem a (ihx y hy)

/-- Quotient bracket relations make the sum of the lift span and an ideal
a genuine Lie subalgebra. -/
def spanSupIdealSubalgebra (Q : Set L) (J : LieIdeal k L)
    (hQQ : ∀ q ∈ Q, ∀ r ∈ Q,
      ⁅q,r⁆ ∈ Submodule.span k Q ⊔ J.toSubmodule) : LieSubalgebra k L where
  toSubmodule := Submodule.span k Q ⊔ J.toSubmodule
  lie_mem' := by
    intro x y hx hy
    obtain ⟨q, hq, j, hj, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨r, hr, l, hl, rfl⟩ := Submodule.mem_sup.mp hy
    rw [add_lie, lie_add, lie_add]
    apply Submodule.add_mem
    · apply Submodule.add_mem
      · exact lie_span_mem_of_pairwise Q _ hQQ q hq r hr
      · exact Submodule.mem_sup_right (J.lie_mem hl)
    · apply Submodule.add_mem
      · exact Submodule.mem_sup_right (lie_mem_left k L J j r hj)
      · exact Submodule.mem_sup_right (J.lie_mem hl)

theorem span_sup_ideal_eq_top_of_relations (S Q : Set L) (J : LieIdeal k L)
    (hgen : LieSubalgebra.lieSpan k L S = ⊤)
    (hS : S ⊆ (Submodule.span k Q ⊔ J.toSubmodule : Submodule k L))
    (hQQ : ∀ q ∈ Q, ∀ r ∈ Q,
      ⁅q,r⁆ ∈ Submodule.span k Q ⊔ J.toSubmodule) :
    Submodule.span k Q ⊔ J.toSubmodule = ⊤ := by
  let P := spanSupIdealSubalgebra Q J hQQ
  have hle : LieSubalgebra.lieSpan k L S ≤ P := LieSubalgebra.lieSpan_le.mpr hS
  rw [hgen] at hle
  have hP : P = ⊤ := top_le_iff.mp hle
  exact congrArg LieSubalgebra.toSubmodule hP

/-- Residual fields generate the entire ideal. The hypotheses are the finite
quotient relations and linear independence of the lifts modulo the ideal. -/
theorem residual_ideal_generation (S Q R : Set L) (I : LieIdeal k L)
    (hgen : LieSubalgebra.lieSpan k L S = ⊤)
    (hR : R ⊆ I)
    (hS : S ⊆ (Submodule.span k Q ⊔ Submodule.span k R : Submodule k L))
    (hQQ : ∀ q ∈ Q, ∀ r ∈ Q,
      ⁅q,r⁆ ∈ Submodule.span k Q ⊔ Submodule.span k R)
    (hdisjoint : Disjoint (Submodule.span k Q) I.toSubmodule) :
    adjointSpan (k := k) S R = I.toSubmodule ∧
      IsCompl (Submodule.span k Q) I.toSubmodule := by
  let J := generatorStableIdeal S (adjointSpan (k := k) S R) hgen
    (adjointSpan_generatorStable S R)
  have hRJ : Submodule.span k R ≤ J.toSubmodule :=
    Submodule.span_le.mpr (fun _ hr => residual_mem_adjointSpan S R hr)
  have hJI : J.toSubmodule ≤ I.toSubmodule := adjointSpan_le_ideal S R I hR
  have hPtop : Submodule.span k Q ⊔ J.toSubmodule = ⊤ :=
    span_sup_ideal_eq_top_of_relations S Q J hgen
      (fun x hx => (sup_le_sup_left hRJ _) (hS hx))
      (fun q hq r hr => (sup_le_sup_left hRJ _) (hQQ q hq r hr))
  have hIJ : I.toSubmodule ≤ J.toSubmodule := by
    intro x hx
    have hxp : x ∈ Submodule.span k Q ⊔ J.toSubmodule := by rw [hPtop]; trivial
    obtain ⟨q, hq, j, hj, heq⟩ := Submodule.mem_sup.mp hxp
    have hqI : q ∈ I.toSubmodule := by
      have hsum : q+j ∈ I.toSubmodule := heq.symm ▸ hx
      simpa using I.sub_mem hsum (hJI hj)
    have hq0 : q = 0 := Submodule.disjoint_def.mp hdisjoint q hq hqI
    have hjx : j = x := by simpa [hq0] using heq
    exact hjx ▸ hj
  have hJIeq : J.toSubmodule = I.toSubmodule := le_antisymm hJI hIJ
  refine ⟨hJIeq, hdisjoint, ?_⟩
  rw [codisjoint_iff, ← hJIeq]
  exact hPtop

variable {ι κ : Type*} [Fintype κ]

def generatorResidual (X : ι → L) (Q : κ → L) (c : ι → κ → k) (i : ι) : L :=
  X i - ∑ j, c i j • Q j

def bracketResidual (Q : κ → L) (b : κ → κ → κ → k) (i j : κ) : L :=
  ⁅Q i,Q j⁆ - ∑ a, b i j a • Q a

/-- The actual residual set from input and quotient bracket relations. -/
def quotientResiduals (X : ι → L) (Q : κ → L)
    (c : ι → κ → k) (b : κ → κ → κ → k) : Set L :=
  Set.range (generatorResidual X Q c) ∪
    Set.range (fun ij : κ × κ => bracketResidual Q b ij.1 ij.2)

theorem quotientResiduals_finite [Finite ι] (X : ι → L) (Q : κ → L)
    (c : ι → κ → k) (b : κ → κ → κ → k) :
    (quotientResiduals X Q c b).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

theorem generator_mem_span_sup_residuals (X : ι → L) (Q : κ → L)
    (c : ι → κ → k) (b : κ → κ → κ → k) (i : ι) :
    X i ∈ Submodule.span k (Set.range Q) ⊔ Submodule.span k (quotientResiduals X Q c b) := by
  have hsum : (∑ j, c i j • Q j) ∈ Submodule.span k (Set.range Q) := by
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  have hr : generatorResidual X Q c i ∈ Submodule.span k (quotientResiduals X Q c b) :=
    Submodule.subset_span (Or.inl ⟨i,rfl⟩)
  simpa [generatorResidual, add_sub_cancel_left] using Submodule.add_mem_sup hsum hr

theorem bracket_mem_span_sup_residuals (X : ι → L) (Q : κ → L)
    (c : ι → κ → k) (b : κ → κ → κ → k) (i j : κ) :
    ⁅Q i,Q j⁆ ∈ Submodule.span k (Set.range Q) ⊔
      Submodule.span k (quotientResiduals X Q c b) := by
  have hsum : (∑ a, b i j a • Q a) ∈ Submodule.span k (Set.range Q) := by
    apply Submodule.sum_mem
    intro a ha
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)
  have hr : bracketResidual Q b i j ∈ Submodule.span k (quotientResiduals X Q c b) :=
    Submodule.subset_span (Or.inr ⟨(i,j),rfl⟩)
  simpa [bracketResidual, add_sub_cancel_left] using Submodule.add_mem_sup hsum hr

/-- The ideal-generation formula of the article for actual recorded
coefficient relations. All iterates use only the original generators. -/
theorem finite_residual_ideal_generation (X : ι → L) (Q : κ → L)
    (c : ι → κ → k) (b : κ → κ → κ → k) (I : LieIdeal k L)
    (hgen : LieSubalgebra.lieSpan k L (Set.range X) = ⊤)
    (hinput : ∀ i, generatorResidual X Q c i ∈ I)
    (hbracket : ∀ i j, bracketResidual Q b i j ∈ I)
    (hdisjoint : Disjoint (Submodule.span k (Set.range Q)) I.toSubmodule) :
    adjointSpan (k := k) (Set.range X) (quotientResiduals X Q c b) = I.toSubmodule ∧
      IsCompl (Submodule.span k (Set.range Q)) I.toSubmodule := by
  apply residual_ideal_generation (Set.range X) (Set.range Q)
    (quotientResiduals X Q c b) I hgen
  · rintro z (⟨i,rfl⟩ | ⟨⟨i,j⟩,rfl⟩)
    · exact hinput i
    · exact hbracket i j
  · rintro z ⟨i,rfl⟩
    exact generator_mem_span_sup_residuals X Q c b i
  · rintro q ⟨i,rfl⟩ r ⟨j,rfl⟩
    exact bracket_mem_span_sup_residuals X Q c b i j
  · exact hdisjoint

/-- For finitely many input generators, the residual seed set is genuinely
finite and generates the ideal by the explicit finite-word formula. -/
theorem finite_residual_set_generates_ideal [Finite ι]
    (X : ι → L) (Q : κ → L) (c : ι → κ → k) (b : κ → κ → κ → k)
    (I : LieIdeal k L) (hgen : LieSubalgebra.lieSpan k L (Set.range X) = ⊤)
    (hinput : ∀ i, generatorResidual X Q c i ∈ I)
    (hbracket : ∀ i j, bracketResidual Q b i j ∈ I)
    (hdisjoint : Disjoint (Submodule.span k (Set.range Q)) I.toSubmodule) :
    (quotientResiduals X Q c b).Finite ∧
      adjointSpan (k := k) (Set.range X) (quotientResiduals X Q c b) = I.toSubmodule ∧
      IsCompl (Submodule.span k (Set.range Q)) I.toSubmodule := by
  exact ⟨quotientResiduals_finite X Q c b,
    finite_residual_ideal_generation X Q c b I hgen hinput hbracket hdisjoint⟩

end
end Closure.Tangent
