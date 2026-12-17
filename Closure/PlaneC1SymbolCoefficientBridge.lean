module

public import Closure.PlaneC1RationalTaylorBridge

@[expose] public section

/-!
# Stage 35 — exact finite coefficient test for a projective C1 symbol

To avoid accepting an unchecked JSON object, the candidate must specify
one natural index `index`, prove that earlier polynomial coefficients vanish,
and identify the two coefficients at that index with rational numbers.
These are *finite polynomial comparisons*, not an assertion that two
abstract `Symbol` records happen to be equal.
-/

namespace Closure.Plane.C1

noncomputable section

/-- The chart is already derived from the actual homogeneous Taylor head.
The finite verification fields are the promised arithmetic interface.
The direction of the projective line can be any complex value; at the
current executable stage the producer supplies rational slopes only. -/
structure SymbolCoefficientCheck (F : Closure.Plane.HomogeneousField)
    (line : Option ℂ) (r : RationalData) where
  index : ℕ
  mu_eq : (Closure.Plane.HomogeneousField.chartAt F line).mu = r.mu
  weight_eq : (index : ℤ) - 1 = r.w
  below : ∀ j : ℕ, j < index →
    (Closure.Plane.HomogeneousField.chartAt F line).p.coeff j = 0 ∧
    (Closure.Plane.HomogeneousField.chartAt F line).second.coeff j = 0
  uy_eq : (Closure.Plane.HomogeneousField.chartAt F line).p.coeff index = (r.uy : ℂ)
  uz_eq : (Closure.Plane.HomogeneousField.chartAt F line).second.coeff index = (r.uz : ℂ)

/-- Every finite coefficient check identifies the *actual* lowest index.
No hint about the lowest nonzero coefficient is taken on trust. -/
theorem SymbolCoefficientCheck.lowestIndex_eq
    {F : Closure.Plane.HomogeneousField} {line : Option ℂ}
    {r : RationalData} (h : SymbolCoefficientCheck F line r) :
    (Closure.Plane.HomogeneousField.chartAt F line).lowestIndex = h.index := by
  let C := Closure.Plane.HomogeneousField.chartAt F line
  have hnon : C.p.coeff h.index ≠ 0 ∨ C.second.coeff h.index ≠ 0 := by
    rcases r.nonzero with hy | hz
    · left
      rw [show C.p.coeff h.index = (r.uy : ℂ) from h.uy_eq]
      exact_mod_cast hy
    · right
      rw [show C.second.coeff h.index = (r.uz : ℂ) from h.uz_eq]
      exact_mod_cast hz
  apply le_antisymm
  · exact Nat.find_min' C.exists_coefficient hnon
  · by_contra hn
    have hlt : C.lowestIndex < h.index := Nat.lt_of_not_ge hn
    have hz := h.below C.lowestIndex hlt
    rcases C.lowest_nonzero with hy | hy
    · exact hy hz.1
    · exact hy hz.2

/-- Compare the four data fields, keeping dependent proof fields out of
rewriting motives. The remaining proof fields agree by proof irrelevance. -/
private theorem symbol_eq_of_coordinates (A B : Closure.Plane.Symbol)
    (hm : A.mu = B.mu) (hw : A.w = B.w)
    (hy : A.uy = B.uy) (hz : A.uz = B.uz) : A = B := by
  cases A
  cases B
  cases hm
  cases hw
  cases hy
  cases hz
  rfl

/-- The theorem required by the old Stage-34 certificate is now a consequence
of finitely many *polynomial coefficient equations*. -/
theorem SymbolCoefficientCheck.symbol_eq
    {F : Closure.Plane.HomogeneousField} {line : Option ℂ}
    {r : RationalData} (h : SymbolCoefficientCheck F line r) :
    (Closure.Plane.HomogeneousField.chartAt F line).symbol = r.toSymbol := by
  let C := Closure.Plane.HomogeneousField.chartAt F line
  have hidx : C.lowestIndex = h.index := h.lowestIndex_eq
  change C.symbol = r.toSymbol
  apply symbol_eq_of_coordinates
  · exact h.mu_eq
  · change (C.lowestIndex : ℤ) - 1 = r.w
    simpa only [hidx] using h.weight_eq
  · change C.p.coeff C.lowestIndex = (r.uy : ℂ)
    simpa only [hidx] using h.uy_eq
  · change C.second.coeff C.lowestIndex = (r.uz : ℂ)
    simpa only [hidx] using h.uz_eq

end
end Closure.Plane.C1
