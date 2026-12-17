module

public import Closure.FormalLineFiniteJets
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# The dimension bound for finite-dimensional formal line Lie algebras

For an element f of maximal order N, the coefficients in degrees 0, 1, N
separate the entire bracket-closed space: any nonzero element in their common
kernel would have order 2 <= p < N, so its bracket with f has order p+N-1>N.
-/

namespace Closure.FormalLine

noncomputable section

open PowerSeries

variable {F : Type*} [Field F] [CharZero F]

def threeCoefficientMap (W : Submodule F (PowerSeries F)) (n : ℕ) :
    W →ₗ[F] (Fin 3 → F) :=
  LinearMap.pi (fun i => (coeff (![0,1,n] i)).comp W.subtype)

theorem threeCoefficientMap_injective_of_maximal_order
    (W : Submodule F (PowerSeries F)) (hW : BracketClosed W)
    (n : ℕ) (f : PowerSeries F) (hfW : f ∈ W) (hf : HasOrder f n)
    (hmax : ∀ g ∈ W, ∀ m, HasOrder g m → m≤n) :
    Function.Injective (threeCoefficientMap W n) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro g hg
  change g=0
  have hz : threeCoefficientMap W n g=0 := hg
  have hzero : coeff 0 (g : PowerSeries F)=0 := congrFun hz 0
  have hone : coeff 1 (g : PowerSeries F)=0 := congrFun hz 1
  have hn : coeff n (g : PowerSeries F)=0 := congrFun hz 2
  apply Subtype.ext
  change (g : PowerSeries F)=0
  by_contra hg0
  obtain ⟨p,hp⟩ := exists_hasOrder hg0
  have hp2 : 2≤p := by
    by_contra h
    have hp01 : p=0 ∨ p=1 := by omega
    rcases hp01 with rfl | rfl
    · exact hp.1 hzero
    · exact hp.1 hone
  have hpn : p≤n := hmax g g.property p hp
  have hpne : p≠n := by
    intro heq
    subst p
    exact hp.1 hn
  have hplt : p<n := lt_of_le_of_ne hpn hpne
  have hbr := bracket_hasOrder (by omega : 1≤p) hplt hp hf
  have hcontr := hmax (bracket g f) (hW g g.property f hfW) (p+n-1) hbr
  omega

/-- Any finite-dimensional Lie algebra of formal vector fields on a line
has dimension at most three. The bracket is the actual derivative bracket. -/
theorem finrank_le_three (W : Submodule F (PowerSeries F)) [FiniteDimensional F W]
    (hW : BracketClosed W) : Module.finrank F W ≤ 3 := by
  by_cases hnz : ∃ f ∈ W, f ≠ 0
  · obtain ⟨n,f,hfW,hf,hmax⟩ := exists_maximal_order W hnz
    have hinj := threeCoefficientMap_injective_of_maximal_order W hW n f hfW hf hmax
    have hd := LinearMap.finrank_le_finrank_of_injective hinj
    simpa using hd
  · have hbot : W=⊥ := by
      apply le_antisymm ?_ bot_le
      intro f hf
      change f=0
      by_contra h
      exact hnz ⟨f,hf,h⟩
    subst W
    simp

end
end Closure.FormalLine
