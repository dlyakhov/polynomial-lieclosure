module

public import Closure.PlaneC1NegativeCover
public import Closure.PlaneC1AlgebraicDirection

@[expose] public section

/-! # Finite lowest coefficients determine the actual symbol witness

This is the reverse direction of the existing `rawGood_of_symbolWitness`
arithmetic bridge. Nonvanishing of the raw bracket proves that both chosen
coefficient pairs are nonzero, so the finite lower-coefficient checks identify
the actual lowest symbol index.
-/
namespace Closure.PlanarC1FiniteSymbolBridge
open Closure.Plane
open Closure.Plane.HomogeneousField
open Closure.Plane.C1.NegativeCover (RawGood rawKappa rawBracket rawKappa_eq)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option Elab.async false

theorem symbolWitness_of_rawGood (A B : Symbol) (d k e l : ℕ)
    (hd : A.mu+1=d) (hk : A.w=(k:ℤ)-1)
    (he : B.mu+1=e) (hl : B.w=(l:ℤ)-1)
    (h : RawGood (A.uy,A.uz) (B.uy,B.uz) d k e l) : Symbol.Witness A B := by
  unfold RawGood rawBracket at h
  rw [rawKappa_eq A B e l he hl, rawKappa_eq B A d k hd hk,
    rawKappa_eq A A d k hd hk] at h
  constructor
  · intro hz
    rcases h.1 with hy | hz'
    · exact hy (sub_eq_zero.mpr hz.1)
    · exact hz' (sub_eq_zero.mpr hz.2)
  · exact h.2

theorem lowestIndex_of_coefficients (F : HomogeneousField) (line : Option ℂ)
    (k : ℕ) (A : ℂ × ℂ)
    (hbelow : ∀ j, j<k → (chartAt F line).p.coeff j=0 ∧
      (chartAt F line).second.coeff j=0)
    (hA : ((chartAt F line).p.coeff k,(chartAt F line).second.coeff k)=A)
    (hn : A≠(0,0)) : (chartAt F line).lowestIndex=k := by
  let C := chartAt F line
  have hcoeff : C.p.coeff k≠0 ∨ C.second.coeff k≠0 := by
    by_contra h
    push Not at h
    exact hn (hA.symm.trans (Prod.ext h.1 h.2))
  apply le_antisymm
  · exact Nat.find_min' C.exists_coefficient hcoeff
  · by_contra h
    have hl : C.lowestIndex<k := Nat.lt_of_not_ge h
    have hz := hbelow C.lowestIndex hl
    exact C.lowest_nonzero.elim (fun h => h hz.1) (fun h => h hz.2)

/-- All hypotheses are finite coefficient identities except `RawGood`,
which is supplied by the separate finite algebraic nonresonance verifier. -/
theorem witnessAt_of_coefficients (F G : HomogeneousField) (line : Option ℂ)
    (d k e l : ℕ) (hd : F.val.mu+1=d) (he : G.val.mu+1=e)
    (A B : ℂ × ℂ)
    (hbelowF : ∀ j, j<k → (chartAt F line).p.coeff j=0 ∧
      (chartAt F line).second.coeff j=0)
    (hbelowG : ∀ j, j<l → (chartAt G line).p.coeff j=0 ∧
      (chartAt G line).second.coeff j=0)
    (hA : ((chartAt F line).p.coeff k,(chartAt F line).second.coeff k)=A)
    (hB : ((chartAt G line).p.coeff l,(chartAt G line).second.coeff l)=B)
    (hgood : RawGood A B d k e l) : WitnessAt F G line := by
  have hk := lowestIndex_of_coefficients F line k A hbelowF hA
    (Closure.Plane.C1.NegativeCover.rawGood_left_ne_zero A B d k e l hgood)
  have hl := lowestIndex_of_coefficients G line l B hbelowG hB
    (Closure.Plane.C1.NegativeCover.rawGood_right_ne_zero A B d k e l hgood)
  have ha : ((chartAt F line).symbol.uy,(chartAt F line).symbol.uz)=A := by
    change ((chartAt F line).p.coeff _,(chartAt F line).second.coeff _)=A
    rw [hk]
    exact hA
  have hb : ((chartAt G line).symbol.uy,(chartAt G line).symbol.uz)=B := by
    change ((chartAt G line).p.coeff _,(chartAt G line).second.coeff _)=B
    rw [hl]
    exact hB
  apply symbolWitness_of_rawGood (chartAt F line).symbol (chartAt G line).symbol d k e l
  · simpa only [chartAt_symbol_mu] using hd
  · change ((chartAt F line).lowestIndex:ℤ)-1=(k:ℤ)-1
    rw [hk]
  · simpa only [chartAt_symbol_mu] using he
  · change ((chartAt G line).lowestIndex:ℤ)-1=(l:ℤ)-1
    rw [hl]
  · simpa only [ha,hb] using hgood

end
end Closure.PlanarC1FiniteSymbolBridge
