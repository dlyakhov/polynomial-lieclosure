module

public import Closure.PlanarTangentResidualScalar
public import Closure.PlanarCoordinateSwap
public import Closure.PolynomialOrbitSolver

@[expose] public section

/-!
# Executable infinite scalar orbits inside planar polynomial actions

For `L(f) = D(f) + a f`, the first-coordinate polynomial subring is stable
whenever the first component of `D` and `a` depend only on that coordinate.
The other component of `D` is unrestricted.  The existing total polynomial
orbit solver then certifies independent powers of a supplied scalar seed.
Coordinate exchange supplies the analogous second-coordinate branch.

The final search inspects every input operator and every supplied scalar
seed.  A successful result is an original operator index and original raw
seed, with a proof of independence in the full bivariate polynomial space.
A failed search makes no finite-dimensionality claim.
-/

namespace Closure.PlanarScalarInfinity

open Polynomial
open Closure.PlanarPolynomial
open Closure.PlanarTangentResidual

/-- Recognize and solve an orbit confined to the first coordinate subring. -/
def xOrbitTest (d : FieldData) (a f : BivariateData) : Bool :=
  if zeroAbove 1 d.p && zeroAbove 1 a && zeroAbove 1 f then
    match PolynomialOrbitSolver.check (coeff d.p 0)
        (PolynomialOrbitSolver.negativeCoefficient (coeff a 0)) [coeff f 0] with
    | .finiteSpan _ => false
    | .infiniteOrbit _ => true
  else false

/-- Try both coordinate subrings without constraining the unused field component. -/
def orbitTest (d : FieldData) (a f : BivariateData) : Bool :=
  xOrbitTest d a f || xOrbitTest (swapField d) (swapPolynomial a) (swapPolynomial f)

/-- All original operator/seed pairs, in deterministic input order. -/
def candidates (ds : List FieldData) (fs : List BivariateData) :
    List (Fin ds.length × BivariateData) :=
  (List.finRange ds.length).flatMap (fun i => fs.map (fun f => (i,f)))

/-- Search a finite scalar generating or intermediate list for an independent orbit. -/
def check (ds : List FieldData) (alphas : Fin ds.length → BivariateData)
    (fs : List BivariateData) : Option (Fin ds.length × BivariateData) :=
  (candidates ds fs).find? (fun w => orbitTest (ds.get w.1) (alphas w.1) w.2)

noncomputable section

/-- Exact axis recognition identifies the full semantic polynomial. -/
theorem polynomialValue_eq_embedX (f : BivariateData) (hf : zeroAbove 1 f = true) :
    polynomialValue f = TriangularPolynomial.embedX (coeff f 0) := by
  simp [polynomialValue, decode_eq_constant f hf]

/-- The irrelevant second component disappears on the first-coordinate subring. -/
theorem derivation_embedX (d : FieldData) (hd : zeroAbove 1 d.p = true) (f : ℚ[X]) :
    d.value (TriangularPolynomial.embedX f) =
      TriangularPolynomial.embedX (coeff d.p 0 * f.derivative) := by
  simp only [TriangularPolynomial.embedX, Derivation.map_aeval, smul_eq_mul]
  rw [FieldData.value_x, polynomialValue_eq_embedX d.p hd]
  simp only [TriangularPolynomial.embedX, map_mul]
  ring

/-- The executable sign conversion matches `D + a` with the old `p∂ - b` solver. -/
theorem embedX_action (d : FieldData) (a : BivariateData)
    (hd : zeroAbove 1 d.p = true) (ha : zeroAbove 1 a = true) (f : ℚ[X]) :
    TriangularPolynomial.embedX
        (PolynomialOrbitSolver.action (coeff d.p 0)
          (PolynomialOrbitSolver.negativeCoefficient (coeff a 0)) f) =
      scalarOperator d a (TriangularPolynomial.embedX f) := by
  rw [scalarOperator_apply, derivation_embedX d hd,
    polynomialValue_eq_embedX a ha]
  simp [PolynomialOrbitSolver.action_apply]

/-- An accepted first-axis branch proves independence in the whole polynomial ring. -/
theorem xOrbitTest_sound (d : FieldData) (a f : BivariateData)
    (h : xOrbitTest d a f = true) :
    LinearIndependent ℚ (fun n : ℕ => (scalarOperator d a ^ n) (polynomialValue f)) := by
  unfold xOrbitTest at h
  split at h
  next hs =>
    have hs' : (zeroAbove 1 d.p = true ∧ zeroAbove 1 a = true) ∧
        zeroAbove 1 f = true := by simpa only [Bool.and_eq_true] using hs
    obtain ⟨⟨hd,ha⟩,hf⟩ := hs'
    cases hc : PolynomialOrbitSolver.check (coeff d.p 0)
        (PolynomialOrbitSolver.negativeCoefficient (coeff a 0)) [coeff f 0] with
    | finiteSpan gs => simp only [hc, Bool.false_eq_true] at h
    | infiniteOrbit g =>
        obtain ⟨hg,hi⟩ := PolynomialOrbitSolver.check_infinite_powers
          (coeff d.p 0) (PolynomialOrbitSolver.negativeCoefficient (coeff a 0))
          [coeff f 0] g hc
        have hg' : g = coeff f 0 := by simpa using hg
        subst g
        rw [polynomialValue_eq_embedX f hf]
        exact (SequentialTransport.powers_linearIndependent_iff
          TriangularPolynomial.embedX.toLinearMap TriangularPolynomial.embedX_injective
          (PolynomialOrbitSolver.action (coeff d.p 0)
            (PolynomialOrbitSolver.negativeCoefficient (coeff a 0)))
          (scalarOperator d a) (embedX_action d a hd ha) (coeff f 0)).mp hi
  next hs => simp at h

/-- A one-variable negative result is accepted after exact axis recognition. -/
theorem xOrbitTest_of_polynomialCheck (d : FieldData) (a f : BivariateData)
    (hd : zeroAbove 1 d.p = true) (ha : zeroAbove 1 a = true)
    (hf : zeroAbove 1 f = true) (g : ℚ[X])
    (h : PolynomialOrbitSolver.check (coeff d.p 0)
      (PolynomialOrbitSolver.negativeCoefficient (coeff a 0)) [coeff f 0] =
        .infiniteOrbit g) : xOrbitTest d a f = true := by
  simp only [xOrbitTest, hd, ha, hf, Bool.true_and, ite_true, h]

/-- Within a recognized coordinate subring, every independent orbit is detected. -/
theorem xOrbitTest_complete (d : FieldData) (a f : BivariateData)
    (hd : zeroAbove 1 d.p = true) (ha : zeroAbove 1 a = true)
    (hf : zeroAbove 1 f = true)
    (hi : LinearIndependent ℚ (fun n : ℕ =>
      (scalarOperator d a ^ n) (polynomialValue f))) : xOrbitTest d a f = true := by
  have hi' : LinearIndependent ℚ (fun n : ℕ =>
      (PolynomialOrbitSolver.action (coeff d.p 0)
        (PolynomialOrbitSolver.negativeCoefficient (coeff a 0)) ^ n) (coeff f 0)) := by
    rw [polynomialValue_eq_embedX f hf] at hi
    exact (SequentialTransport.powers_linearIndependent_iff
      TriangularPolynomial.embedX.toLinearMap TriangularPolynomial.embedX_injective
      (PolynomialOrbitSolver.action (coeff d.p 0)
        (PolynomialOrbitSolver.negativeCoefficient (coeff a 0)))
      (scalarOperator d a) (embedX_action d a hd ha) (coeff f 0)).mpr hi
  cases hc : PolynomialOrbitSolver.check (coeff d.p 0)
      (PolynomialOrbitSolver.negativeCoefficient (coeff a 0)) [coeff f 0] with
  | infiniteOrbit g => exact xOrbitTest_of_polynomialCheck d a f hd ha hf g hc
  | finiteSpan gs =>
      have hfin := PolynomialOrbitSolver.check_finite_finiteDimensional _ _ _ _ hc
      let _ : FiniteDimensional ℚ (SingleOperator.orbitClosure
        (PolynomialOrbitSolver.action (coeff d.p 0)
          (PolynomialOrbitSolver.negativeCoefficient (coeff a 0)))
        (PolynomialOrbitSolver.listSpan [coeff f 0])) := hfin
      apply False.elim
      apply (CyclicOperators.cyclicSpan_not_finiteDimensional_iff_linearIndependent
        _ _).mpr hi'
      exact Submodule.finiteDimensional_of_le
        (CyclicOperators.cyclicSpan_le_orbitClosure _
          (PolynomialOrbitSolver.listSpan [coeff f 0])
          (Submodule.subset_span (show coeff f 0 ∈ [coeff f 0] by simp)))

/-- The recognized first-coordinate branch exactly decides orbit independence. -/
theorem xOrbitTest_eq_true_iff (d : FieldData) (a f : BivariateData)
    (hd : zeroAbove 1 d.p = true) (ha : zeroAbove 1 a = true)
    (hf : zeroAbove 1 f = true) :
    xOrbitTest d a f = true ↔ LinearIndependent ℚ (fun n : ℕ =>
      (scalarOperator d a ^ n) (polynomialValue f)) :=
  ⟨xOrbitTest_sound d a f, xOrbitTest_complete d a f hd ha hf⟩

/-- Coordinate exchange intertwines the complete scalar actions. -/
theorem swapHom_scalarOperator (d : FieldData) (a : BivariateData)
    (f : Generic.Poly ℚ) :
    swapHom (scalarOperator d a f) =
      scalarOperator (swapField d) (swapPolynomial a) (swapHom f) := by
  simp

/-- Scalar orbit independence is preserved and reflected under coordinate exchange. -/
theorem swap_orbit_linearIndependent_iff (d : FieldData) (a f : BivariateData) :
    LinearIndependent ℚ (fun n : ℕ => (scalarOperator d a ^ n) (polynomialValue f)) ↔
      LinearIndependent ℚ (fun n : ℕ =>
        (scalarOperator (swapField d) (swapPolynomial a) ^ n)
          (polynomialValue (swapPolynomial f))) := by
  rw [polynomialValue_swapPolynomial]
  exact SequentialTransport.powers_linearIndependent_iff swapHom.toLinearMap
    (Function.LeftInverse.injective swapHom_apply_apply) _ _
    (swapHom_scalarOperator d a) _

/-- Every accepted orientation proves an actual independent bivariate scalar orbit. -/
theorem orbitTest_sound (d : FieldData) (a f : BivariateData)
    (h : orbitTest d a f = true) :
    LinearIndependent ℚ (fun n : ℕ => (scalarOperator d a ^ n) (polynomialValue f)) := by
  have hh : xOrbitTest d a f = true ∨
      xOrbitTest (swapField d) (swapPolynomial a) (swapPolynomial f) = true := by
    simpa only [orbitTest, Bool.or_eq_true] using h
  rcases hh with hx | hy
  · exact xOrbitTest_sound d a f hx
  · exact (swap_orbit_linearIndependent_iff d a f).mpr
      (xOrbitTest_sound _ _ _ hy)

/-- Search candidates retain exactly the supplied scalar seed membership. -/
theorem mem_candidates_iff (ds : List FieldData) (fs : List BivariateData)
    (w : Fin ds.length × BivariateData) : w ∈ candidates ds fs ↔ w.2 ∈ fs := by
  rcases w with ⟨i,f⟩
  simp [candidates, List.mem_flatMap, List.mem_map]

/-- Failure means that every supplied operator/seed pair failed both axis tests. -/
theorem check_eq_none_iff (ds : List FieldData)
    (alphas : Fin ds.length → BivariateData) (fs : List BivariateData) :
    check ds alphas fs = none ↔ ∀ i f, f ∈ fs →
      orbitTest (ds.get i) (alphas i) f = false := by
  simp only [check, List.find?_eq_none, mem_candidates_iff, Bool.not_eq_true]
  constructor
  · intro h i f hf
    exact h (i,f) hf
  · intro h w hw
    exact h w.1 w.2 hw

/-- Any detected seed is found somewhere in the exhaustive finite search. -/
theorem check_isSome_of_orbitTest (ds : List FieldData)
    (alphas : Fin ds.length → BivariateData) (fs : List BivariateData)
    (i : Fin ds.length) (f : BivariateData) (hf : f ∈ fs)
    (h : orbitTest (ds.get i) (alphas i) f = true) :
    (check ds alphas fs).isSome = true := by
  cases hc : check ds alphas fs with
  | some w => rfl
  | none =>
      have hn := (check_eq_none_iff ds alphas fs).mp hc i f hf
      rw [h] at hn
      contradiction

/-- A successful search returns an original seed with a certified infinite orbit. -/
theorem check_sound (ds : List FieldData) (alphas : Fin ds.length → BivariateData)
    (fs : List BivariateData) (w : Fin ds.length × BivariateData)
    (h : check ds alphas fs = some w) :
    w.2 ∈ fs ∧ LinearIndependent ℚ (fun n : ℕ =>
      (scalarOperator (ds.get w.1) (alphas w.1) ^ n) (polynomialValue w.2)) := by
  refine ⟨(mem_candidates_iff ds fs w).mp (List.mem_of_find?_eq_some h), ?_⟩
  have ht : orbitTest (ds.get w.1) (alphas w.1) w.2 = true :=
    List.find?_some (p := fun v : Fin ds.length × BivariateData =>
      orbitTest (ds.get v.1) (alphas v.1) v.2) h
  exact orbitTest_sound _ _ _ ht

/-- Powers of a scalar endomorphism equal its function iterates. -/
theorem scalarOperator_pow_apply (d : FieldData) (a : BivariateData)
    (f : Generic.Poly ℚ) (n : ℕ) :
    (scalarOperator d a ^ n) f = (scalarOperator d a)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply']

/-- The same certificate in the function-iterate form used by Lie orbit transport. -/
theorem check_iterate_sound (ds : List FieldData)
    (alphas : Fin ds.length → BivariateData) (fs : List BivariateData)
    (w : Fin ds.length × BivariateData) (h : check ds alphas fs = some w) :
    w.2 ∈ fs ∧ LinearIndependent ℚ (fun n : ℕ =>
      (scalarOperator (ds.get w.1) (alphas w.1))^[n] (polynomialValue w.2)) := by
  obtain ⟨hm,hi⟩ := check_sound ds alphas fs w h
  exact ⟨hm, by simpa only [scalarOperator_pow_apply] using hi⟩

end
end Closure.PlanarScalarInfinity
