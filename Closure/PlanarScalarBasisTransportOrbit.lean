module

public import Closure.PlanarScalarBasisTransport

@[expose] public section

/-!
# Exact transport of scalar infinite orbits to the original polynomial fields

The multiplier map intertwines every scalar iterate with the corresponding
adjoint iterate. A linearly independent scalar orbit based at an actual
tangent coefficient therefore gives the full original-algebra certificate.
-/

namespace Closure.PlanarScalarBasisTransport

open Closure.PlanarPolynomial (FieldData BivariateData polynomialValue)
open Closure.PlanarTangentModel (Model)
open Closure.PlanarTangentResidual (scalarOperator)

noncomputable section

/-- Every checked scalar iterate is the coefficient of the actual adjoint iterate. -/
theorem scalar_iterate_intertwines (d v : FieldData) (a : BivariateData)
    (ha : PlanarMultiplierCertificates.normalizerCoefficientTest d v a = true)
    (f : Generic.Poly ℚ) (n : ℕ) :
    Tangent.polynomialMultiplier v.value ((scalarOperator d a)^[n] f) =
      (fun D : Generic.PolyDer ℚ => ⁅d.value, D⁆)^[n]
        (Tangent.polynomialMultiplier v.value f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        PlanarTangentResidual.scalarOperator_intertwines d v a ha, ih]
      rfl

/-- Polynomial multiplication by a nonzero direction preserves the infinite orbit independence. -/
theorem scalar_orbit_linearIndependent (d v : FieldData) (a : BivariateData)
    (hv : v.value ≠ 0)
    (ha : PlanarMultiplierCertificates.normalizerCoefficientTest d v a = true)
    (f : BivariateData)
    (hli : LinearIndependent ℚ
      (fun n : ℕ => (scalarOperator d a)^[n] (polynomialValue f))) :
    LinearIndependent ℚ
      (fun n : ℕ => (fun D : Generic.PolyDer ℚ => ⁅d.value, D⁆)^[n]
        (PlanarPrimitiveFactor.multiply f v).value) := by
  have hmap := hli.map' (Tangent.polynomialMultiplier v.value)
    (LinearMap.ker_eq_bot.mpr (Tangent.polynomial_smul_injective hv))
  simpa only [Function.comp_def, scalar_iterate_intertwines d v a ha,
    Tangent.polynomialMultiplier_apply, PlanarPrimitiveFactor.multiply_value] using hmap

/-- Every iterated adjoint stays in the actual Lie algebra once its two starting fields do. -/
theorem adjoint_iterate_mem (ds : List FieldData) (x z : FieldData)
    (hx : x.value ∈ PlanarPolynomialClosure.generated ds)
    (hz : z.value ∈ PlanarPolynomialClosure.generated ds) (n : ℕ) :
    (fun D : Generic.PolyDer ℚ => ⁅x.value, D⁆)^[n] z.value ∈
      PlanarPolynomialClosure.generated ds := by
  induction n with
  | zero => exact hz
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (PlanarPolynomialClosure.generated ds).lie_mem hx ih

/-- An infinite independent adjoint orbit in the algebra precludes finite dimensionality. -/
theorem adjoint_orbit_not_finite (ds : List FieldData) (x z : FieldData)
    (hx : x.value ∈ PlanarPolynomialClosure.generated ds)
    (hz : z.value ∈ PlanarPolynomialClosure.generated ds)
    (hli : LinearIndependent ℚ
      (fun n : ℕ => (fun D : Generic.PolyDer ℚ => ⁅x.value, D⁆)^[n] z.value)) :
    ¬ FiniteDimensional ℚ (PlanarPolynomialClosure.generated ds) := by
  intro hfin
  let := hfin
  have hsub : LinearIndependent ℚ
      (fun n : ℕ => (⟨(fun D : Generic.PolyDer ℚ => ⁅x.value, D⁆)^[n] z.value,
        adjoint_iterate_mem ds x z hx hz n⟩ : PlanarPolynomialClosure.generated ds)) := by
    apply LinearIndependent.of_comp (PlanarPolynomialClosure.generated ds).toSubmodule.subtype
    exact hli
  exact Module.Finite.not_linearIndependent_of_infinite _ hsub

/-- The sound model supplies a complete original-coordinate infinite-orbit certificate. -/
theorem infiniteOrbit_sound (ds : List FieldData) (m : Model ds) (hm : m.Sound ds)
    (i : Fin ds.length) (f : BivariateData)
    (hmem : polynomialValue f ∈ PlanarDirectionTests.coefficientSpace ds m.candidate.direction)
    (hli : LinearIndependent ℚ
      (fun n : ℕ => (scalarOperator (ds.get i) m.normalizers[i.val])^[n]
        (polynomialValue f))) :
    PlanarAutomaticSolver.InfiniteOrbit ds (ds.get i)
      (PlanarPrimitiveFactor.multiply f m.candidate.direction) := by
  have hx := PlanarTangentResidual.input_mem_generated ds i
  have hz : (PlanarPrimitiveFactor.multiply f m.candidate.direction).value ∈
      PlanarPolynomialClosure.generated ds := by
    rw [PlanarPrimitiveFactor.multiply_value]
    exact hmem
  have horbit := scalar_orbit_linearIndependent (ds.get i) m.candidate.direction
    m.normalizers[i.val] (m.direction_valid ds hm).1 (hm.2.2.2.2 i) f hli
  refine ⟨adjoint_orbit_not_finite ds _ _ hx hz horbit, hx, hz, ?_, horbit⟩
  simpa only [Function.iterate_zero_apply] using horbit.ne_zero 0

/-- Membership in the computed complete scalar-word space suffices for orbit transport. -/
theorem infiniteOrbit_sound_of_scalarSpan (ds : List FieldData) (m : Model ds) (hm : m.Sound ds)
    (i : Fin ds.length) (f : BivariateData)
    (hmem : polynomialValue f ∈ PlanarTangentResidual.scalarSpan ds m.residuals
      (fun j => m.normalizers[j.val]) (fun j => m.seeds[j.val]))
    (hli : LinearIndependent ℚ
      (fun n : ℕ => (scalarOperator (ds.get i) m.normalizers[i.val])^[n]
        (polynomialValue f))) :
    PlanarAutomaticSolver.InfiniteOrbit ds (ds.get i)
      (PlanarPrimitiveFactor.multiply f m.candidate.direction) :=
  infiniteOrbit_sound ds m hm i f ((m.scalar_generation ds hm) ▸ hmem) hli

/-- Each stored scalar residual coefficient belongs to the complete tangent coefficient space. -/
theorem seed_mem_coefficientSpace (ds : List FieldData) (m : Model ds) (hm : m.Sound ds)
    (j : Fin m.residuals.length) :
    polynomialValue m.seeds[j.val] ∈
      PlanarDirectionTests.coefficientSpace ds m.candidate.direction := by
  rw [← m.scalar_generation ds hm]
  exact CharacterGeneration.residual_mem_operatorSpan _ _ (Set.mem_range_self j)

/-- The executable seed-list interface preserves the actual coefficient-space membership. -/
theorem seed_list_mem_coefficientSpace (ds : List FieldData) (m : Model ds) (hm : m.Sound ds)
    (f : BivariateData) (hf : f ∈ m.seeds.toList) :
    polynomialValue f ∈ PlanarDirectionTests.coefficientSpace ds m.candidate.direction := by
  obtain ⟨j, hj, rfl⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp hf)
  exact seed_mem_coefficientSpace ds m hm ⟨j, hj⟩

end
end Closure.PlanarScalarBasisTransport
