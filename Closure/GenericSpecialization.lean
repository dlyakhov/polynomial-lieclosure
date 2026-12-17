module

public import Closure.GenericParameters
public import Closure.GenericBaseChange
public import Closure.GenericTranslation
public import Closure.GenericPoint
public import Closure.GenericAbelian
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

/-!
# Polynomial families and specialization at ordinary points

Evaluation is performed only after denominators have been cleared.  No
evaluation homomorphism on the entire rational parameter field is assumed.
-/

namespace Closure.Generic

noncomputable section

open MvPolynomial

section RingMap
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

def coefficientMap (f : R →+* S) (D : PolyDer R) : PolyDer S :=
  MvPolynomial.mkDerivation S (fun i => MvPolynomial.map f (D (X i)))

@[simp] theorem coefficientMap_X (f : R →+* S) (D : PolyDer R) (i : Fin 2) :
    coefficientMap f D (X i) = MvPolynomial.map f (D (X i)) := by simp [coefficientMap]

@[simp] theorem coefficientMap_zero (f : R →+* S) : coefficientMap f (0 : PolyDer R) = 0 := by
  apply MvPolynomial.derivation_ext
  intro i
  simp

theorem coefficientMap_add (f : R →+* S) (D E : PolyDer R) :
    coefficientMap f (D+E) = coefficientMap f D + coefficientMap f E := by
  apply MvPolynomial.derivation_ext
  intro i
  simp

theorem coefficientMap_smul (f : R →+* S) (a : R) (D : PolyDer R) :
    coefficientMap f (a • D) = f a • coefficientMap f D := by
  apply MvPolynomial.derivation_ext
  intro i
  simp [Derivation.smul_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq]

theorem coefficientMap_comp (f : R →+* S) (g : S →+* T) (D : PolyDer R) :
    coefficientMap g (coefficientMap f D) = coefficientMap (g.comp f) D := by
  apply MvPolynomial.derivation_ext
  intro i
  simp only [coefficientMap_X, MvPolynomial.map_map]

theorem coefficientMap_id (D : PolyDer R) : coefficientMap (RingHom.id R) D = D := by
  apply MvPolynomial.derivation_ext
  intro i
  simp only [coefficientMap_X, MvPolynomial.map_id]

theorem coefficientMap_apply_map (f : R →+* S) (D : PolyDer R) (p : Poly R) :
    coefficientMap f D (MvPolynomial.map f p) = MvPolynomial.map f (D p) := by
  rw [derivation_apply_two, derivation_apply_two D p]
  simp only [coefficientMap_X, MvPolynomial.pderiv_map, map_add, map_mul]

theorem coefficientMap_lie (f : R →+* S) (D E : PolyDer R) :
    coefficientMap f ⁅D,E⁆ = ⁅coefficientMap f D,coefficientMap f E⁆ := by
  apply MvPolynomial.derivation_ext
  intro i
  rw [coefficientMap_X, Derivation.commutator_apply, map_sub,
    Derivation.commutator_apply, coefficientMap_X, coefficientMap_X,
    coefficientMap_apply_map, coefficientMap_apply_map]

theorem coefficientMap_component (f : R →+* S) (D : PolyDer R) (n : ℕ) :
    coefficientMap f (component n D) = component n (coefficientMap f D) := by
  apply MvPolynomial.derivation_ext
  intro i
  rw [coefficientMap_X, component_X, component_X, coefficientMap_X]
  apply MvPolynomial.ext
  intro m
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_homogeneousComponent]
  split_ifs <;> simp

theorem coefficientMap_injective (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (coefficientMap f) := by
  intro D E h
  apply MvPolynomial.derivation_ext
  intro i
  have hi := congrArg (fun H : PolyDer S => H (X i)) h
  simp only [coefficientMap_X] at hi
  exact MvPolynomial.map_injective f hf hi

def coefficientTranslate (p : Fin 2 → R) (D : PolyDer R) : PolyDer R :=
  MvPolynomial.mkDerivation R
    (fun i => MvPolynomial.aeval (fun j => X j + C (p j)) (D (X i)))

@[simp] theorem coefficientTranslate_X (p : Fin 2 → R) (D : PolyDer R) (i : Fin 2) :
    coefficientTranslate p D (X i) =
      MvPolynomial.aeval (fun j => X j + C (p j)) (D (X i)) := by
  simp [coefficientTranslate]

theorem map_translate_polynomial (f : R →+* S) (p : Fin 2 → R) (u : Poly R) :
    MvPolynomial.map f (MvPolynomial.aeval (fun j => X j + C (p j)) u) =
      MvPolynomial.aeval (fun j => X j + C (f (p j))) (MvPolynomial.map f u) := by
  induction u using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
  | add u v hu hv => simp only [map_add, hu, hv]
  | mul_X u i hu =>
      simp only [map_mul, hu, MvPolynomial.aeval_X, map_add,
        MvPolynomial.map_X, MvPolynomial.map_C]

theorem coefficientMap_translate (f : R →+* S) (p : Fin 2 → R) (D : PolyDer R) :
    coefficientMap f (coefficientTranslate p D) =
      coefficientTranslate (fun i => f (p i)) (coefficientMap f D) := by
  apply MvPolynomial.derivation_ext
  intro i
  simp only [coefficientMap_X, coefficientTranslate_X, map_translate_polynomial]

end RingMap

variable {k : Type*} [Field k]

theorem coefficientTranslate_eq_pointTranslate (p : Fin 2 → k) (D : PolyDer k) :
    coefficientTranslate p D = pointTranslate p D := by
  apply MvPolynomial.derivation_ext
  intro i
  rw [coefficientTranslate_X, pointTranslate_X]
  rfl

def evalFamily (p : Fin 2 → k) (D : PolyDer (ParamRing k)) : PolyDer k :=
  coefficientMap (MvPolynomial.eval p) D

def embedFamily (D : PolyDer (ParamRing k)) : PolyDer (ParamField k) :=
  coefficientMap (parameterEmbedding k).toRingHom D

def translateFamily (D : PolyDer (ParamRing k)) : PolyDer (ParamRing k) :=
  coefficientTranslate (fun i => (X i : ParamRing k)) D

theorem embed_translateFamily (D : PolyDer (ParamRing k)) :
    embedFamily (translateFamily D) =
      pointTranslate (genericPoint k) (embedFamily D) := by
  unfold embedFamily translateFamily
  rw [coefficientMap_translate, coefficientTranslate_eq_pointTranslate]
  rfl

theorem eval_translateFamily (D : PolyDer (ParamRing k)) (p : Fin 2 → k) :
    evalFamily p (translateFamily D) = pointTranslate p (evalFamily p D) := by
  unfold evalFamily translateFamily
  rw [coefficientMap_translate, coefficientTranslate_eq_pointTranslate]
  simp only [MvPolynomial.eval_X]

/-- A polynomial parameter family lies in `A` at every ordinary point. -/
def FamilyIn (A : LieSubalgebra k (PolyDer k)) (D : PolyDer (ParamRing k)) : Prop :=
  ∀ p : Fin 2 → k, evalFamily p D ∈ A

theorem FamilyIn.add {A : LieSubalgebra k (PolyDer k)}
    {D E : PolyDer (ParamRing k)} (hD : FamilyIn A D) (hE : FamilyIn A E) :
    FamilyIn A (D+E) := by
  intro p
  unfold evalFamily
  rw [coefficientMap_add]
  exact A.add_mem (hD p) (hE p)

theorem FamilyIn.smul {A : LieSubalgebra k (PolyDer k)}
    {D : PolyDer (ParamRing k)} (hD : FamilyIn A D) (a : ParamRing k) :
    FamilyIn A (a • D) := by
  intro p
  unfold evalFamily
  rw [coefficientMap_smul]
  exact A.smul_mem _ (hD p)

theorem embed_constantFamily (D : PolyDer k) :
    embedFamily (coefficientMap (C : k →+* ParamRing k) D) =
      changeCoefficients (K := ParamField k) D := by
  unfold embedFamily
  rw [coefficientMap_comp]
  have he : (parameterEmbedding k).toRingHom.comp (C : k →+* ParamRing k) =
      algebraMap k (ParamField k) := by
    ext a
    change algebraMap (ParamRing k) (ParamField k) (algebraMap k (ParamRing k) a) =
      algebraMap k (ParamField k) a
    exact (IsScalarTower.algebraMap_apply k (ParamRing k) (ParamField k) a).symm
  rw [he]
  rfl

theorem eval_constantFamily (D : PolyDer k) (p : Fin 2 → k) :
    evalFamily p (coefficientMap (C : k →+* ParamRing k) D) = D := by
  unfold evalFamily
  rw [coefficientMap_comp]
  have he : (MvPolynomial.eval p).comp (C : k →+* ParamRing k) = RingHom.id k := by
    ext a
    simp
  rw [he, coefficientMap_id]

/-- A single common denominator gives a polynomial family taking its values
in the original algebra at every ordinary point. -/
theorem baseAlgebra_has_polynomial_family (A : LieSubalgebra k (PolyDer k))
    {D : PolyDer (ParamField k)} (hD : D ∈ baseAlgebra (K := ParamField k) A) :
    ∃ b : ParamRing k, b ≠ 0 ∧ ∃ F : PolyDer (ParamRing k),
      embedFamily F = parameterEmbedding k b • D ∧ FamilyIn A F := by
  change D ∈ Submodule.span (ParamField k)
    (changeCoefficients (K := ParamField k) '' (A : Set (PolyDer k))) at hD
  apply Submodule.span_induction
    (p := fun D _ => ∃ b : ParamRing k, b ≠ 0 ∧ ∃ F : PolyDer (ParamRing k),
      embedFamily F = parameterEmbedding k b • D ∧ FamilyIn A F) ?_ ?_ ?_ ?_ hD
  · rintro D ⟨E, hE, rfl⟩
    refine ⟨1, one_ne_zero, coefficientMap C E, ?_, ?_⟩
    · rw [map_one, one_smul, embed_constantFamily]
    · intro p
      rw [eval_constantFamily]
      exact hE
  · refine ⟨1, one_ne_zero, 0, ?_, ?_⟩
    · simp [embedFamily]
    · intro p
      simp [evalFamily]
  · rintro D E hD hE ⟨b, hb, F, hF, hFA⟩ ⟨c, hc, G, hG, hGA⟩
    refine ⟨b*c, mul_ne_zero hb hc, c • F + b • G, ?_, (hFA.smul c).add (hGA.smul b)⟩
    change coefficientMap (parameterEmbedding k).toRingHom (c • F + b • G) = _
    rw [coefficientMap_add, coefficientMap_smul, coefficientMap_smul]
    change parameterEmbedding k c • embedFamily F + parameterEmbedding k b • embedFamily G = _
    rw [hF, hG, smul_smul, smul_smul, map_mul, smul_add,
      mul_comm (parameterEmbedding k c) (parameterEmbedding k b)]
  · rintro a D hD ⟨b, hb, F, hF, hFA⟩
    obtain ⟨c, u, hu⟩ := IsLocalization.exists_integer_multiple
      (M := nonZeroDivisors (ParamRing k)) a
    have hc : (c : ParamRing k) ≠ 0 := nonZeroDivisors.ne_zero c.property
    have he : parameterEmbedding k u = parameterEmbedding k (c : ParamRing k) * a := by
      change algebraMap (ParamRing k) (ParamField k) u =
        algebraMap (ParamRing k) (ParamField k) (c : ParamRing k) * a
      simpa only [Algebra.smul_def] using hu
    refine ⟨(c : ParamRing k)*b, mul_ne_zero hc hb, u • F, ?_, hFA.smul u⟩
    change coefficientMap (parameterEmbedding k).toRingHom (u • F) = _
    rw [coefficientMap_smul]
    change parameterEmbedding k u • embedFamily F = _
    rw [hF, smul_smul, map_mul, smul_smul, he]
    congr 1
    ring

theorem bracket_scalar_fields (a b : k) (D E : PolyDer k) :
    ⁅a • D, b • E⁆ = (a*b) • ⁅D,E⁆ := by
  apply Derivation.ext
  intro f
  simp only [Derivation.commutator_apply, Derivation.smul_apply,
    Derivation.map_smul, smul_sub, smul_smul]
  rw [mul_comm b a]

theorem embedFamily_injective : Function.Injective (embedFamily (k := k)) :=
  coefficientMap_injective (parameterEmbedding k).toRingHom (parameterEmbedding_injective k)

theorem generic_jet_lift_family (A : LieSubalgebra k (PolyDer k))
    {d : ℕ} {U : PolyDer (ParamField k)} (hU : U ∈ jetPiece (genericAlgebra A) d) :
    ∃ b : ParamRing k, b ≠ 0 ∧ ∃ F : PolyDer (ParamRing k),
      FamilyIn A F ∧ VanishesBelow (translateFamily F) d ∧
      embedFamily (component d (translateFamily F)) = parameterEmbedding k b • U := by
  obtain ⟨D, hDA, hDlow, hDhead⟩ := (mem_jetPiece (genericAlgebra A) d U).mp hU
  obtain ⟨E, hEA, hED⟩ := hDA
  change pointTranslate (genericPoint k) E = D at hED
  obtain ⟨b, hb, F, hF, hFA⟩ := baseAlgebra_has_polynomial_family A hEA
  have hFt : embedFamily (translateFamily F) = parameterEmbedding k b • D := by
    rw [embed_translateFamily, hF]
    change pointTranslate (genericPoint k) (parameterEmbedding k b • E) = _
    rw [map_smul]
    exact congrArg (fun V => parameterEmbedding k b • V) hED
  refine ⟨b, hb, F, hFA, ?_, ?_⟩
  · intro n hn
    apply embedFamily_injective
    change coefficientMap (parameterEmbedding k).toRingHom (component n (translateFamily F)) =
      coefficientMap (parameterEmbedding k).toRingHom 0
    rw [coefficientMap_component, coefficientMap_zero]
    change component n (embedFamily (translateFamily F)) = 0
    rw [hFt, map_smul, hDlow n hn, smul_zero]
  · change coefficientMap (parameterEmbedding k).toRingHom (component d (translateFamily F)) = _
    rw [coefficientMap_component]
    change component d (embedFamily (translateFamily F)) = _
    rw [hFt, map_smul, hDhead]

def NoncommutingHighJetsAt (A : LieSubalgebra k (PolyDer k)) (p : Fin 2 → k) : Prop :=
  ∃ D ∈ A, ∃ E ∈ A, ∃ d e : ℕ,
    2 ≤ d ∧ 2 ≤ e ∧ VanishesBelow (pointTranslate p D) d ∧
    VanishesBelow (pointTranslate p E) e ∧
    ⁅component d (pointTranslate p D), component e (pointTranslate p E)⁆ ≠ 0

/-- Noncommuting generic high jets survive at every point in a nonempty
principal open subset. The fields at each such point lie in the original
algebra and are obtained from actual polynomial parameter families. -/
theorem nonabelian_generic_specializes (A : LieSubalgebra k (PolyDer k))
    (hna : ¬ HigherAbelian (genericAlgebra A)) :
    ∃ f : ParamRing k, f ≠ 0 ∧ ∀ p : Fin 2 → k,
      MvPolynomial.eval p f ≠ 0 → NoncommutingHighJetsAt A p := by
  classical
  unfold HigherAbelian at hna
  push Not at hna
  obtain ⟨d, hd, e, he, U, hU, V, hV, hbr⟩ := hna
  obtain ⟨b, hb, F, hFA, hFlow, hFhead⟩ := generic_jet_lift_family A hU
  obtain ⟨c, hc, G, hGA, hGlow, hGhead⟩ := generic_jet_lift_family A hV
  let Z : PolyDer (ParamRing k) :=
    ⁅component d (translateFamily F), component e (translateFamily G)⁆
  have hZ : Z ≠ 0 := by
    intro hz
    have hmap := congrArg (embedFamily (k := k)) hz
    change coefficientMap (parameterEmbedding k).toRingHom
        ⁅component d (translateFamily F), component e (translateFamily G)⁆ =
      coefficientMap (parameterEmbedding k).toRingHom 0 at hmap
    rw [coefficientMap_lie, coefficientMap_zero] at hmap
    change ⁅embedFamily (component d (translateFamily F)),
      embedFamily (component e (translateFamily G))⁆ = 0 at hmap
    rw [hFhead, hGhead, bracket_scalar_fields] at hmap
    have hbn : parameterEmbedding k b ≠ 0 := by
      intro h
      exact hb ((parameterEmbedding_injective k) (by simpa using h))
    have hcn : parameterEmbedding k c ≠ 0 := by
      intro h
      exact hc ((parameterEmbedding_injective k) (by simpa using h))
    exact hbr ((smul_eq_zero.mp hmap).resolve_left (mul_ne_zero hbn hcn))
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, Z (X i) ≠ 0 := by
    by_contra hh
    push Not at hh
    apply hZ
    apply MvPolynomial.derivation_ext
    intro i
    exact hh i
  obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hi
  refine ⟨(Z (X i)).coeff m, hm, ?_⟩
  intro p hp
  have hspec : evalFamily p Z ≠ 0 := by
    intro hz
    have hh := congrArg (fun D : PolyDer k => (D (X i)).coeff m) hz
    change (coefficientMap (MvPolynomial.eval p) Z (X i)).coeff m = 0 at hh
    rw [coefficientMap_X, MvPolynomial.coeff_map] at hh
    exact hp hh
  have hlow (F' : PolyDer (ParamRing k)) (a : ℕ)
      (hl : VanishesBelow (translateFamily F') a) :
      VanishesBelow (pointTranslate p (evalFamily p F')) a := by
    intro n hn
    rw [← eval_translateFamily]
    change component n (coefficientMap (MvPolynomial.eval p) (translateFamily F')) = 0
    rw [← coefficientMap_component, hl n hn, coefficientMap_zero]
  refine ⟨evalFamily p F, hFA p, evalFamily p G, hGA p, d, e,
    hd, he, hlow F d hFlow, hlow G e hGlow, ?_⟩
  have hh : evalFamily p Z =
      ⁅component d (pointTranslate p (evalFamily p F)),
        component e (pointTranslate p (evalFamily p G))⁆ := by
    change coefficientMap (MvPolynomial.eval p)
      ⁅component d (translateFamily F),component e (translateFamily G)⁆ = _
    rw [coefficientMap_lie, coefficientMap_component, coefficientMap_component]
    change ⁅component d (evalFamily p (translateFamily F)),
      component e (evalFamily p (translateFamily G))⁆ = _
    rw [eval_translateFamily, eval_translateFamily]
  rwa [← hh]

theorem nonzero_polynomial_has_point [Infinite k] {f : ParamRing k} (hf : f ≠ 0) :
    ∃ p : Fin 2 → k, MvPolynomial.eval p f ≠ 0 := by
  by_contra h
  push Not at h
  apply hf
  apply MvPolynomial.funext
  intro p
  simpa using h p

end
end Closure.Generic
