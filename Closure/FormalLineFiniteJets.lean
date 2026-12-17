module

public import Closure.FormalLineOrder
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-!
# Finite jets separate a finite-dimensional space of formal series

The descending kernels of the finite coefficient maps stabilize. Since all
coefficients together separate formal series, the stabilized kernel is zero.
-/

namespace Closure.FormalLine

noncomputable section

open PowerSeries

variable {F : Type*} [Field F]

def jetKernel (W : Submodule F (PowerSeries F)) (n : ℕ) : Submodule F W where
  carrier := {f | VanishesBelow (f : PowerSeries F) n}
  zero_mem' := by intro i hi; simp
  add_mem' := by
    intro f g hf hg i hi
    change coeff i ((f : PowerSeries F)+(g : PowerSeries F))=0
    rw [map_add, hf i hi, hg i hi, add_zero]
  smul_mem' := by
    intro c f hf i hi
    change coeff i (c • (f : PowerSeries F))=0
    rw [map_smul, hf i hi, smul_zero]

theorem jetKernel_antitone (W : Submodule F (PowerSeries F)) : Antitone (jetKernel W) := by
  intro m n hmn f hf i hi
  exact hf i (lt_of_lt_of_le hi hmn)

theorem finite_jet_separates (W : Submodule F (PowerSeries F)) [FiniteDimensional F W] :
    ∃ n, ∀ f : W, VanishesBelow (f : PowerSeries F) n → f=0 := by
  let chain : ℕ →o (Submodule F W)ᵒᵈ :=
    ⟨jetKernel W, jetKernel_antitone W⟩
  obtain ⟨n,hn⟩ := IsArtinian.monotone_stabilizes chain
  refine ⟨n, ?_⟩
  intro f hf
  apply Subtype.ext
  apply PowerSeries.ext
  intro i
  have hfi : f ∈ jetKernel W (n+i+1) := by
    change f ∈ OrderDual.ofDual (chain (n+i+1))
    rw [← hn (n+i+1) (by omega)]
    exact hf
  simpa using hfi i (by omega)

theorem finite_order_bound (W : Submodule F (PowerSeries F)) [FiniteDimensional F W] :
    ∃ n, ∀ f ∈ W, ∀ m, HasOrder f m → m<n := by
  obtain ⟨n,hn⟩ := finite_jet_separates W
  refine ⟨n, ?_⟩
  intro f hf m hm
  by_contra hmn
  have hzero : (⟨f,hf⟩ : W)=0 := hn ⟨f,hf⟩
    (fun i hi => hm.2 i (lt_of_lt_of_le hi (Nat.not_lt.mp hmn)))
  exact hm.ne_zero (congrArg (fun f : W => (f : PowerSeries F)) hzero)

/-- A nonzero finite-dimensional space has an element of maximum finite order. -/
theorem exists_maximal_order (W : Submodule F (PowerSeries F)) [FiniteDimensional F W]
    (hW : ∃ f ∈ W, f ≠ 0) :
    ∃ n, ∃ f ∈ W, HasOrder f n ∧ ∀ g ∈ W, ∀ m, HasOrder g m → m≤n := by
  classical
  obtain ⟨bound,hbound⟩ := finite_order_bound W
  obtain ⟨f,hf,hf0⟩ := hW
  obtain ⟨p,hp⟩ := exists_hasOrder hf0
  let P : ℕ → Prop := fun n => ∃ f ∈ W, HasOrder f n
  have hpP : P p := ⟨f,hf,hp⟩
  have hmaxP : P (Nat.findGreatest P bound) :=
    Nat.findGreatest_spec (Nat.le_of_lt (hbound f hf p hp)) hpP
  obtain ⟨g,hg,hgmax⟩ := hmaxP
  refine ⟨Nat.findGreatest P bound,g,hg,hgmax,?_⟩
  intro h hh m hm
  exact Nat.le_findGreatest (Nat.le_of_lt (hbound h hh m hm)) ⟨h,hh,hm⟩

end
end Closure.FormalLine
