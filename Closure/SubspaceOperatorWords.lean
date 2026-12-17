module

public import Closure.CharacterStableGeneration

@[expose] public section

/-!
# Operator words in an invariant subspace

Finite seed generation in the ambient space transfers to the intrinsic
subspace without changing the generators or assuming finite dimension.
-/

namespace Closure.SubspaceWords

noncomputable section

open Closure.CharacterGeneration

variable {k M ι : Type*} [Field k] [AddCommGroup M] [Module k M]

def liftSeeds (W : Submodule k M) (R : Set M) : Set W :=
  (fun w : W => (w : M)) ⁻¹' R

theorem liftSeeds_finite (W : Submodule k M) (R : Set M) (hR : R.Finite) :
    (liftSeeds W R).Finite := hR.preimage Subtype.val_injective.injOn

theorem image_liftSeeds (W : Submodule k M) (R : Set M) (hR : R ⊆ W) :
    (fun w : W => (w : M)) '' liftSeeds W R = R := by
  apply Set.Subset.antisymm
  · rintro w ⟨z,hz,rfl⟩
    exact hz
  · intro w hw
    exact ⟨⟨w,hR hw⟩,hw,rfl⟩

theorem operatorWord_coe (W : Submodule k M)
    (T : ι → Module.End k M) (U : ι → Module.End k W)
    (hU : ∀ i w, (U i w : M) = T i (w : M)) (is : List ι) (w : W) :
    ((operatorWord U is w : W) : M) = operatorWord T is (w : M) :=
  operatorWord_intertwines W.subtype U T hU is w

theorem operatorSpan_map_subtype (W : Submodule k M)
    (T : ι → Module.End k M) (U : ι → Module.End k W)
    (hU : ∀ i w, (U i w : M) = T i (w : M)) (R : Set W) :
    (operatorSpan U R).map W.subtype =
      operatorSpan T ((fun w : W => (w : M)) '' R) :=
  operatorSpan_map W.subtype U T hU R

/-- Ambient generation of W is equivalent to intrinsic generation of
the whole type W. The map is the actual subtype inclusion. -/
theorem operatorSpan_liftSeeds_eq_top_iff (W : Submodule k M)
    (T : ι → Module.End k M) (U : ι → Module.End k W)
    (hU : ∀ i w, (U i w : M) = T i (w : M))
    (R : Set M) (hR : R ⊆ W) :
    operatorSpan U (liftSeeds W R) = ⊤ ↔ operatorSpan T R = W := by
  have hmap : (operatorSpan U (liftSeeds W R)).map W.subtype = operatorSpan T R := by
    rw [operatorSpan_map_subtype W T U hU, image_liftSeeds W R hR]
  constructor
  · intro htop
    rw [← hmap,htop,Submodule.map_top,Submodule.range_subtype]
  · intro hgen
    apply top_le_iff.mp
    intro w hw
    have hwm : (w : M) ∈ (operatorSpan U (liftSeeds W R)).map W.subtype := by
      rw [hmap,hgen]
      exact w.property
    obtain ⟨v,hv,hvw⟩ := Submodule.mem_map.mp hwm
    exact (Subtype.ext hvw : v = w) ▸ hv

theorem finite_restricted_generators (W : Submodule k M)
    (T : ι → Module.End k M) (U : ι → Module.End k W)
    (hU : ∀ i w, (U i w : M) = T i (w : M))
    (R : Set M) (hRfin : R.Finite) (hR : R ⊆ W)
    (hgen : operatorSpan T R = W) :
    ∃ S : Set W, S.Finite ∧ operatorSpan U S = ⊤ :=
  ⟨liftSeeds W R,liftSeeds_finite W R hRfin,
    (operatorSpan_liftSeeds_eq_top_iff W T U hU R hR).mpr hgen⟩

end
end Closure.SubspaceWords
