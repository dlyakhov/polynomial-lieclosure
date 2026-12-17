module

public import Closure.RationalAnnihilatorPrefix
public import Closure.RationalKernelMinimal
public import Closure.CyclicMinimalPolynomial

@[expose] public section

/-!
# The first relation on an actual rational orbit is minimal

The matrix used by the executable kernel search clears all denominators at
once. Restricting its columns must therefore retain that same common
denominator. The first lemma proves the required semantic equivalence for
any selected family of columns, without constructing a different matrix.
-/

namespace Closure.RationalMinimal

open Polynomial
open Closure.RationalInfinityInput (FractionData polynomialOfList)
open Closure.ExecutableOrbitPolynomial
open Closure.RationalPrefixMatrix

noncomputable section

local instance minimalPrefixRatFuncAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

/-- Every selected column family represents exactly the selected rational
values, even when the matrix was formed using a longer denominator product. -/
theorem selectedColumns_linearIndependent_iff {n : ℕ} {ι : Type*}
    (f : Fin n → FractionData) (hf : ∀ i, (f i).Valid) (e : ι → Fin n) :
    LinearIndependent ℚ (fun i => fun j => coefficientMatrix f j (e i)) ↔
      LinearIndependent ℚ (fun i => (f (e i)).value) := by
  have hcoeff := coefficientFamily_linearIndependent_iff
    (fun i => clearedNumerator f (e i)) (rowCount f)
    (fun i => clearedNumerator_natDegree_lt f (e i))
  have hquot := (RationalWindows.quotientLinearMap (commonDenominator f)).linearIndependent_iff
    (v := fun i => clearedNumerator f (e i))
    (LinearMap.ker_eq_bot.mpr (RationalWindows.quotientLinearMap_injective _
      (commonDenominator_ne_zero f hf)))
  simp only [Function.comp_def, quotient_clearedNumerator f hf] at hquot
  simpa only [coefficientMatrix_apply] using hcoeff.trans hquot.symm

/-- The stored matrix version of the selected-column equivalence. -/
theorem initialColumns_linearIndependent_iff {n d : ℕ}
    (f : Fin n → FractionData) (hf : ∀ i, (f i).Valid) (hd : d ≤ n) :
    LinearIndependent ℚ
      (RationalKernelMinimal.initialColumns (coefficientMatrixData f) d hd) ↔
      LinearIndependent ℚ (fun i : Fin d => (f (Fin.castLE hd i)).value) := by
  unfold RationalKernelMinimal.initialColumns
  rw [RationalKernelTransport.dataMatrix_coefficientMatrixData]
  exact selectedColumns_linearIndependent_iff f hf (Fin.castLE hd)

/-- Every returned prefix relation is normalized to be monic. -/
theorem prefixKernel_some_monic (lam a f : FractionData) (count : ℕ)
    (c : Vector ℚ count) (h : RationalAnnihilator.prefixKernel lam a f count = some c) :
    (polynomialFromCoefficients c).Monic :=
  RationalKernelMinimal.kernel_eq_some_monic _ c h

/-- Its degree is the first index where the actual orbit becomes dependent. -/
theorem prefixKernel_some_prefix_independent (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) (count : ℕ)
    (c : Vector ℚ count) (h : RationalAnnihilator.prefixKernel lam a f count = some c) :
    LinearIndependent ℚ (fun i : Fin (polynomialFromCoefficients c).natDegree =>
      (RationalDifferential.differentialOperator ℚ lam.value a.value ^ i.val) f.value) := by
  obtain ⟨hd, hind⟩ := RationalKernelMinimal.kernel_eq_some_prefix_independent _ c h
  have hv := (initialColumns_linearIndependent_iff
    (RationalExecutable.orbitPrefix lam a f count)
    (RationalExecutable.prefix_valid lam a f hl ha hf count) hd).mp hind
  simpa only [RationalExecutable.prefix_value lam a f hl ha hf count,
    Fin.val_castLE] using hv

/-- Monicity and initial independence for the exact exported coefficient list. -/
theorem prefixCoefficients_some_monic_independent (lam a f : FractionData)
    (hl : lam.Valid) (ha : a.Valid) (hf : f.Valid) (count : ℕ)
    (cs : List ℚ) (h : RationalAnnihilator.prefixCoefficients lam a f count = some cs) :
    (polynomialOfList cs).Monic ∧
      LinearIndependent ℚ (fun i : Fin (polynomialOfList cs).natDegree =>
        (RationalDifferential.differentialOperator ℚ lam.value a.value ^ i.val) f.value) := by
  obtain ⟨c, hc, hcs⟩ := Option.map_eq_some_iff.mp h
  subst cs
  exact ⟨prefixKernel_some_monic lam a f count c hc,
    prefixKernel_some_prefix_independent lam a f hl ha hf count c hc⟩

end
end Closure.RationalMinimal
