module

public import Closure.RationalLaurentExpansion
public import Closure.LaurentFiniteOrbitBound
public import Closure.CyclicOrbitTransport

@[expose] public section

/-!
# A local indicial bound for genuine rational-function orbits

The canonical expansion at zero is injective and intertwines the actual
rational differential operator with its Laurent-series version. Consequently
the Laurent indicial obstruction and pole bound apply to `RatFunc k` itself.
No formal expansion or principal-term property is assumed in these theorems.
-/

namespace Closure.RationalLocalOrbit

noncomputable section

open Closure.CyclicOperators Closure.RationalLaurent

variable {k : Type*} [Field k]

/-- Order of the actual rational expansion at zero. Used only for nonzero inputs. -/
def orderAtZero (f : RatFunc k) : ℤ := (expansion k f).order

/-- The local singularity depth is determined by the actual coefficients. -/
def depthAtZero (lambda a : RatFunc k) : ℤ :=
  LaurentIndicial.singularityDepth (expansion k lambda) (expansion k a)

def indicialAtZero (lambda a : RatFunc k) (s : ℤ) : k :=
  LaurentIndicial.indicial (expansion k lambda) (expansion k a) (depthAtZero lambda a) s

theorem expansion_ne_zero (f : RatFunc k) (hf : f ≠ 0) : expansion k f ≠ 0 := by
  intro hz
  apply hf
  apply expansion_injective k
  simpa using hz

theorem map_cyclicSpan (lambda a f : RatFunc k) :
    (cyclicSpan (RationalDifferential.differentialOperator k lambda a) f).map
        (expansionLinear k) =
      cyclicSpan (LaurentIndicial.differentialOperator (expansion k lambda) (expansion k a))
        (expansion k f) :=
  CyclicTransport.map_cyclicSpan (expansionLinear k) _ _
    (expansion_differentialOperator k lambda a) f

theorem finiteDimensional_iff_expansion (lambda a f : RatFunc k) :
    FiniteDimensional k (cyclicSpan (RationalDifferential.differentialOperator k lambda a) f) ↔
      FiniteDimensional k
        (cyclicSpan (LaurentIndicial.differentialOperator (expansion k lambda) (expansion k a))
          (expansion k f)) :=
  CyclicTransport.cyclicSpan_finiteDimensional_iff (expansionLinear k)
    (expansion_injective k) _ _ (expansion_differentialOperator k lambda a) f

/-- Any finite nonzero rational orbit forces a local integer indicial root. -/
theorem finite_orbit_has_integer_root (lambda a f : RatFunc k)
    (hr : 0 < depthAtZero lambda a) (hf : f ≠ 0)
    [FiniteDimensional k (cyclicSpan (RationalDifferential.differentialOperator k lambda a) f)] :
    ∃ s : ℤ, indicialAtZero lambda a s = 0 ∧
      ∀ g ∈ cyclicSpan (RationalDifferential.differentialOperator k lambda a) f,
        LaurentIndicial.SupportedFrom (expansion k g) s := by
  let _ : FiniteDimensional k
      (cyclicSpan (LaurentIndicial.differentialOperator (expansion k lambda) (expansion k a))
        (expansion k f)) := (finiteDimensional_iff_expansion lambda a f).mp inferInstance
  have hW : cyclicSpan
      (LaurentIndicial.differentialOperator (expansion k lambda) (expansion k a))
      (expansion k f) ≠ ⊥ := by
    intro heq
    have hmem := mem_cyclicSpan
      (LaurentIndicial.differentialOperator (expansion k lambda) (expansion k a))
      (expansion k f)
    rw [heq] at hmem
    exact expansion_ne_zero f hf hmem
  obtain ⟨s,hs,hbound⟩ := LaurentIndicial.finite_invariant_has_indicial_root
    (expansion k lambda) (expansion k a) hr _ hW (cyclicSpan_stable _ _)
  refine ⟨s,hs,?_⟩
  intro g hg
  apply hbound
  rw [← map_cyclicSpan lambda a f]
  exact Submodule.mem_map_of_mem hg

/-- Failure of the integer-root condition is a negative certificate for the
entire rational orbit, with no iteration limit or finiteness assumption. -/
theorem infinite_of_no_integer_root (lambda a f : RatFunc k)
    (hr : 0 < depthAtZero lambda a) (hf : f ≠ 0)
    (hroot : ∀ s : ℤ, indicialAtZero lambda a s ≠ 0) :
    ¬ FiniteDimensional k (cyclicSpan (RationalDifferential.differentialOperator k lambda a) f) := by
  intro hfin
  let _ := hfin
  obtain ⟨s,hs,_⟩ := finite_orbit_has_integer_root lambda a f hr hf
  exact hroot s hs

theorem powers_linearIndependent_of_no_integer_root (lambda a f : RatFunc k)
    (hr : 0 < depthAtZero lambda a) (hf : f ≠ 0)
    (hroot : ∀ s : ℤ, indicialAtZero lambda a s ≠ 0) :
    LinearIndependent k (fun n : ℕ => (RationalDifferential.differentialOperator k lambda a ^ n) f) :=
  (cyclicSpan_not_finiteDimensional_iff_linearIndependent _ _).mp
    (infinite_of_no_integer_root lambda a f hr hf hroot)

theorem orbit_order_bound_of_depth_zero (lambda a f g : RatFunc k)
    (hr : depthAtZero lambda a = 0)
    (hg : g ∈ cyclicSpan (RationalDifferential.differentialOperator k lambda a) f) :
    LaurentIndicial.SupportedFrom (expansion k g) (orderAtZero f) := by
  apply LaurentIndicial.cyclicSpan_supportedFrom_of_depth_zero
    (expansion k lambda) (expansion k a) (expansion k f) hr
  rw [← map_cyclicSpan lambda a f]
  exact Submodule.mem_map_of_mem hg

section CharZero

variable [CharZero k]

theorem finite_orbit_order_bound_of_integer_root (lambda a f g : RatFunc k)
    (hr : 0 < depthAtZero lambda a)
    (hlambda : (expansion k lambda).coeff (1-depthAtZero lambda a) ≠ 0) (s₀ : ℤ)
    (hroot : indicialAtZero lambda a s₀ = 0)
    [FiniteDimensional k (cyclicSpan (RationalDifferential.differentialOperator k lambda a) f)]
    (hg : g ∈ cyclicSpan (RationalDifferential.differentialOperator k lambda a) f) :
    LaurentIndicial.SupportedFrom (expansion k g) s₀ := by
  let _ : FiniteDimensional k
      (cyclicSpan (LaurentIndicial.differentialOperator (expansion k lambda) (expansion k a))
        (expansion k f)) := (finiteDimensional_iff_expansion lambda a f).mp inferInstance
  apply LaurentIndicial.cyclicSpan_supportedFrom_of_integer_root
    (expansion k lambda) (expansion k a) (expansion k f) hr hlambda s₀ hroot
  rw [← map_cyclicSpan lambda a f]
  exact Submodule.mem_map_of_mem hg

theorem infinite_of_seed_order_lt_root (lambda a f : RatFunc k)
    (hr : 0 < depthAtZero lambda a)
    (hlambda : (expansion k lambda).coeff (1-depthAtZero lambda a) ≠ 0) (s₀ : ℤ)
    (hroot : indicialAtZero lambda a s₀ = 0) (hf : f ≠ 0)
    (hlt : orderAtZero f < s₀) :
    ¬ FiniteDimensional k (cyclicSpan (RationalDifferential.differentialOperator k lambda a) f) := by
  intro hfin
  let _ := hfin
  have hbound := finite_orbit_order_bound_of_integer_root lambda a f f hr hlambda s₀ hroot
    (mem_cyclicSpan _ _)
  have hle := (LaurentIndicial.supportedFrom_iff_le_order (expansion k f)
    (expansion_ne_zero f hf) s₀).mp hbound
  exact (not_le_of_gt hlt) hle

end CharZero
end
end Closure.RationalLocalOrbit
