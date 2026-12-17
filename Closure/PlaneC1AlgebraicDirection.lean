module

public import Closure.PlanarC1ConcreteProof
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-! Stage37B: complex coefficient checks with rational Taylor heads.
The search uses Q[t]/(f). The kernel does not trust a factorization or an
irreducibility assertion: root existence, coefficient identities and
nonresonance are proved separately in the generated file. -/
namespace Closure.PlanarC1.AlgebraicDirection
open Closure.Plane Closure.Plane.C1
noncomputable section

structure ComplexCoefficientCheck (F : HomogeneousField) (line : Option ℂ)
    (s : Symbol) where
  index : ℕ
  mu_eq : (HomogeneousField.chartAt F line).mu = s.mu
  weight_eq : (index : ℤ) - 1 = s.w
  below : ∀ j : ℕ, j < index →
    (HomogeneousField.chartAt F line).p.coeff j = 0 ∧ (HomogeneousField.chartAt F line).second.coeff j = 0
  uy_eq : (HomogeneousField.chartAt F line).p.coeff index = s.uy
  uz_eq : (HomogeneousField.chartAt F line).second.coeff index = s.uz

theorem ComplexCoefficientCheck.lowestIndex_eq {F : HomogeneousField}
    {line : Option ℂ} {s : Symbol} (h : ComplexCoefficientCheck F line s) :
    (HomogeneousField.chartAt F line).lowestIndex = h.index := by
  let C := HomogeneousField.chartAt F line
  have hnon : C.p.coeff h.index ≠ 0 ∨ C.second.coeff h.index ≠ 0 := by
    rw [show C.p.coeff h.index = s.uy from h.uy_eq,
        show C.second.coeff h.index = s.uz from h.uz_eq]
    exact s.direction_ne_zero
  apply le_antisymm
  · exact Nat.find_min' C.exists_coefficient hnon
  · by_contra hn
    have hlt : C.lowestIndex < h.index := Nat.lt_of_not_ge hn
    have hz := h.below C.lowestIndex hlt
    rcases C.lowest_nonzero with hy | hz'
    · exact hy hz.1
    · exact hz' hz.2

private theorem symbol_eq_coords (A B : Symbol) (hm : A.mu = B.mu)
    (hw : A.w = B.w) (hy : A.uy = B.uy) (hz : A.uz = B.uz) : A = B := by
  cases A
  cases B
  cases hm
  cases hw
  cases hy
  cases hz
  rfl

theorem ComplexCoefficientCheck.symbol_eq {F : HomogeneousField}
    {line : Option ℂ} {s : Symbol} (h : ComplexCoefficientCheck F line s) :
    (HomogeneousField.chartAt F line).symbol = s := by
  let C := HomogeneousField.chartAt F line
  have hidx : C.lowestIndex = h.index := h.lowestIndex_eq
  change C.symbol = s
  apply symbol_eq_coords
  · exact h.mu_eq
  · change (C.lowestIndex : ℤ) - 1 = s.w
    simpa only [hidx] using h.weight_eq
  · change C.p.coeff C.lowestIndex = s.uy
    simpa only [hidx] using h.uy_eq
  · change C.second.coeff C.lowestIndex = s.uz
    simpa only [hidx] using h.uz_eq

/-- No arithmetic assumptions about the root or its field of definition. -/
theorem words_infinite_of_localWitness
    (ds : List Closure.PlanarPolynomial.FieldData)
    (point : Fin 2 → ℚ) (u v : Word (Fin ds.length))
    (h : LocalWitness (complexPoint point)
      (complexField (eval ds u).value) (complexField (eval ds v).value)) :
    ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) := by
  let A := PlanarPolynomialClosure.generated ds
  let AC := Closure.Generic.baseAlgebra (K := ℂ) A
  have hD : complexField (eval ds u).value ∈ AC := by
    rw [complexField_eq_changeCoefficients]
    exact Closure.Generic.changeCoefficients_mem_baseAlgebra (K := ℂ) A
      (eval_mem_generated ds u)
  have hE : complexField (eval ds v).value ∈ AC := by
    rw [complexField_eq_changeCoefficients]
    exact Closure.Generic.changeCoefficients_mem_baseAlgebra (K := ℂ) A
      (eval_mem_generated ds v)
  have hinf := localWitness_not_finiteDimensional (complexPoint point) AC hD hE h
  intro hfinite
  letI : FiniteDimensional ℚ A := hfinite
  have hb : FiniteDimensional ℂ AC := by
    change FiniteDimensional ℂ (Closure.Generic.baseSubspace (K := ℂ) A.toSubmodule)
    exact Closure.Generic.baseSubspace_finiteDimensional (K := ℂ) A.toSubmodule
  exact hinf hb

/-- The generic certificate explicitly separates geometric and arithmetic facts. -/
theorem chart_words_infinite
    (ds : List Closure.PlanarPolynomial.FieldData) (point : Fin 2 → ℚ)
    (u v : Word (Fin ds.length)) (H J : Closure.PlanarPolynomial.FieldData)
    (d e : ℕ) (rH : CoordinateHead point (eval ds u).value H.value d)
    (rJ : CoordinateHead point (eval ds v).value J.value e)
    (F G : HomogeneousField) (hd : F.val.mu + 1 = d) (he : G.val.mu + 1 = e)
    (hF : F.val.toDerivation = complexField H.value)
    (hG : G.val.toDerivation = complexField J.value)
    (line : Option ℂ) (s t : Symbol)
    (cF : ComplexCoefficientCheck F line s) (cG : ComplexCoefficientCheck G line t)
    (hw : Symbol.Witness s t) :
    ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) := by
  apply words_infinite_of_localWitness ds point u v
  refine ⟨F, G, line, ?_, ?_, ?_⟩
  · rw [hd, hF]
    exact rH.toComplex
  · rw [he, hG]
    exact rJ.toComplex
  · change Symbol.Witness (HomogeneousField.chartAt F line).symbol (HomogeneousField.chartAt G line).symbol
    rw [cF.symbol_eq, cG.symbol_eq]
    exact hw

end
end Closure.PlanarC1.AlgebraicDirection
