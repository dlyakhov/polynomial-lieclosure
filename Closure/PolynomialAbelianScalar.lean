module

public import Closure.PolynomialTangentLine
public import Closure.AbelianScalarWords

@[expose] public section

/-!
# Scalar models of actual polynomial abelian tangent ideals

The coefficient space is the faithful image of the original ideal. Its
elements are rational first integrals of the original normalized direction.
A base can be chosen from the original finite residual set, and a single
nonzero polynomial component computes all scalar coordinates by division.
-/

namespace Closure.PolynomialScalar

noncomputable section

open Closure.Generic Closure.Tangent Closure.IdealWords Closure.CharacterGeneration
open Closure.AbelianScalar

variable {k : Type*} [Field k]

/-- Coordinates are constructed from the actual polynomial tangent relation. -/
def coordinatesOfTangent (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (J : LieIdeal k A)
    (hJI : J ≤ tangentIdeal A V hnorm)
    (Z₀ : J) (hZ₀ : ((Z₀ : A) : PolyDer k) ≠ 0) :
    Coordinates (ambientHom A) J :=
  Coordinates.ofCollinear (ambientHom A) J Z₀ (rationalExtension_ne_zero hZ₀)
    (rational_collinear_of_tangent A V hnorm J hJI Z₀ hZ₀)

@[simp] theorem coordinatesOfTangent_base
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (J : LieIdeal k A)
    (hJI : J ≤ tangentIdeal A V hnorm)
    (Z₀ : J) (hZ₀ : ((Z₀ : A) : PolyDer k) ≠ 0) :
    (coordinatesOfTangent A V hnorm J hJI Z₀ hZ₀).base = Z₀ := rfl

variable {A : LieSubalgebra k (PolyDer k)} {J : LieIdeal k A}

theorem coordinates_base_nonzero (C : Coordinates (ambientHom A) J) :
    ((C.base : A) : PolyDer k) ≠ 0 := by
  intro hz
  apply C.base_nonzero
  change rationalExtension ((C.base : A) : PolyDer k) = 0
  rw [hz, rationalExtension_zero]

/-- The constants field of the chosen base is exactly the first-integral
field of the original direction, not a larger auxiliary field. -/
theorem coordinates_constants_eq (C : Coordinates (ambientHom A) J)
    (V : PolyDer k) (hnorm : NormalizedBy A V)
    (hJI : J ≤ tangentIdeal A V hnorm) :
    constantsField C.direction = firstIntegrals V :=
  constants_eq_of_nonzero_tangent V ((C.base : A) : PolyDer k)
    (coordinates_base_nonzero C) (hJI C.base.property)

theorem coordinates_space_subset_firstIntegrals
    (C : Coordinates (ambientHom A) J) (habel : IsLieAbelian J)
    (V : PolyDer k) (hnorm : NormalizedBy A V)
    (hJI : J ≤ tangentIdeal A V hnorm) :
    (C.space : Set (ParamField k)) ⊆ firstIntegrals V := by
  rw [← coordinates_constants_eq C V hnorm hJI]
  exact C.space_subset_constants habel

/-- Membership in the scalar space means that the multiple is an actual
polynomial element of the original ideal. -/
theorem coordinates_mem_space_iff (C : Coordinates (ambientHom A) J)
    (g : ParamField k) :
    g ∈ C.space ↔ ∃ Z : J, ambientHom A (Z : A) = g • C.direction := by
  rw [C.mem_space_iff]
  exact exists_congr (fun Z => C.coefficient_eq_iff Z g)

/-- Rational extension is faithful, so no information about dimension is
lost in passing from the polynomial ideal to its scalar image. -/
def coordinatesLinearEquiv (C : Coordinates (ambientHom A) J) :
    J ≃ₗ[k] C.space := C.coefficientEquiv (ambientHom_injective A)

theorem coordinates_finiteDimensional_iff (C : Coordinates (ambientHom A) J) :
    FiniteDimensional k J ↔ FiniteDimensional k C.space :=
  C.finiteDimensional_iff (ambientHom_injective A)

theorem coordinates_finrank_eq (C : Coordinates (ambientHom A) J) :
    Module.finrank k J = Module.finrank k C.space :=
  C.finrank_eq (ambientHom_injective A)

/-- One of the two polynomial components is nonzero and gives all
coordinates by an explicit quotient of polynomial components. -/
theorem coordinates_component_formula (C : Coordinates (ambientHom A) J) :
    ∃ j : Fin 2, rationalCoefficients ((C.base : A) : PolyDer k) j ≠ 0 ∧
      ∀ Z : J, C.coefficient Z =
        rationalCoefficients ((Z : A) : PolyDer k) j /
          rationalCoefficients ((C.base : A) : PolyDer k) j := by
  obtain ⟨j,hj⟩ := exists_nonzero_generic_component
    ((C.base : A) : PolyDer k) (coordinates_base_nonzero C)
  refine ⟨j,?_,?_⟩
  · simpa only [rationalExtension_genericPoint] using hj
  · intro Z
    have h := C.coefficient_eq_div Z (genericPoint k j) hj
    simpa only [Coordinates.direction,ambientHom_apply,rationalExtension_genericPoint]
      using h

theorem coordinates_normalizingCoefficient_mem_firstIntegrals
    (C : Coordinates (ambientHom A) J) (habel : IsLieAbelian J)
    (V : PolyDer k) (hnorm : NormalizedBy A V)
    (hJI : J ≤ tangentIdeal A V hnorm) (X : A) :
    C.normalizingCoefficient X ∈ firstIntegrals V :=
  coordinates_space_subset_firstIntegrals C habel V hnorm hJI
    (C.normalizingCoefficient_mem_space X)

theorem coordinates_scalarAction_mem_firstIntegrals
    (C : Coordinates (ambientHom A) J) (habel : IsLieAbelian J)
    (V : PolyDer k) (hnorm : NormalizedBy A V)
    (hJI : J ≤ tangentIdeal A V hnorm) (X : A) {g : ParamField k}
    (hg : g ∈ firstIntegrals V) :
    C.scalarAction X g ∈ firstIntegrals V := by
  rw [← coordinates_constants_eq C V hnorm hJI] at hg ⊢
  exact C.scalarAction_mem_constants habel X hg

/-- The complete scalar model supplied by the original finite ideal
generators. No finite-dimensionality of the ideal is assumed here. -/
theorem scalar_model_of_finite_adjoint_generators {ι : Type*}
    (A : LieSubalgebra k (PolyDer k)) (V : PolyDer k)
    (hnorm : NormalizedBy A V) (J : LieIdeal k A)
    (hJ : J ≠ ⊥) (habel : IsLieAbelian J)
    (hJI : J ≤ tangentIdeal A V hnorm)
    (X : ι → A) (Γ : Set A) (hΓfin : Γ.Finite) (hΓJ : Γ ⊆ J)
    (hgen : adjointSpan (Set.range X) Γ = J.toSubmodule) :
    ∃ C : Coordinates (ambientHom A) J,
      (C.base : A) ∈ Γ ∧
      (C.space : Set (ParamField k)) ⊆ firstIntegrals V ∧
      (FiniteDimensional k J ↔ FiniteDimensional k C.space) ∧
      ∃ G₀ : Set (ParamField k), G₀.Finite ∧ G₀ ⊆ C.space ∧
        G₀ ⊆ firstIntegrals V ∧
        operatorSpan (fun i => C.scalarAction (X i)) G₀ = C.space := by
  obtain ⟨Z₀,hZΓ,hZ₀⟩ := exists_nonzero_ideal_generator A J hJ X Γ hΓJ hgen
  let C := coordinatesOfTangent A V hnorm J hJI Z₀ hZ₀
  have hconstants := coordinates_space_subset_firstIntegrals C habel V hnorm hJI
  refine ⟨C,hZΓ,hconstants,coordinates_finiteDimensional_iff C,?_⟩
  obtain ⟨G₀,hfin,hsub,hspan⟩ :=
    C.finite_scalar_generators_of_adjointSpan X Γ hΓfin hΓJ hgen
  exact ⟨G₀,hfin,hsub,fun _ hg => hconstants (hsub hg),hspan⟩

end
end Closure.PolynomialScalar
