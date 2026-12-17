module

public import Closure.PlanarPolynomialCoordinates
public import Closure.PlanarPolynomialGrid
public import Closure.PlanarMultiplierCertificates
public import Mathlib.Data.Nat.Find

@[expose] public section

/-!
# Effective polynomial multipliers by increasing finite degree bounds

A nonzero coordinate component of the direction reduces scalar extraction
to exact polynomial coordinates in the products of a monomial square with
that component. The complete field identity is checked afterwards. Increasing
degree bounds cover every polynomial multiplier; proved tangency therefore
justifies a terminating executable `Nat.find` over degree bounds.

This is not an unbounded search through encoded certificate data. Its finite
linear algebra still uses reference Cramer determinants, without a polynomial
runtime claim. A failed finite degree bound is not a global negative answer.
-/

namespace Closure.PlanarPolynomialMultiplier

open Closure.PlanarPolynomial (BivariateData FieldData polynomialValue)
open Closure.PlanarPolynomialCoordinates (linearCombination coefficients)
open Closure.PlanarMultiplierCertificates
open scoped BigOperators

/-- Use the horizontal component unless it vanishes identically. -/
def component (v d : FieldData) : BivariateData :=
  if PlanarDirectionTests.polynomialZero v.p then d.q else d.p

abbrev products (bs : List BivariateData) (q : BivariateData) : List BivariateData :=
  bs.map (fun b => PlanarPolynomial.mul b q)

@[simp] theorem products_length (bs : List BivariateData) (q : BivariateData) :
    (products bs q).length = bs.length := by simp [products]

/-- Solve the component equation in the `(n+1)` by `(n+1)` monomial square. -/
def guess (v d : FieldData) (n : ℕ) : BivariateData :=
  let bs := PlanarPolynomialGrid.monomials (n+1)
  linearCombination bs
    (Vector.cast (products_length bs (component v v))
      (coefficients (products bs (component v v)) (component v d)))

/-- Verify both components of the proposed scalar identity. -/
def checked (v d : FieldData) (n : ℕ) : Bool :=
  tangentCoefficientTest v d (guess v d n)

/-- A finite degree attempt is usable even without any tangency premise. -/
def tryMultiplier (v d : FieldData) (n : ℕ) : Option BivariateData :=
  if checked v d n then some (guess v d n) else none

theorem component_nonzero (v : FieldData) (hv : v.value ≠ 0) :
    polynomialValue (component v v) ≠ 0 := by
  cases hp : PlanarDirectionTests.polynomialZero v.p with
  | false =>
      simp only [component,hp,Bool.false_eq_true,ite_false]
      intro hz
      have hh := (PlanarDirectionTests.polynomialZero_eq_true_iff v.p).mpr hz
      rw [hp] at hh
      cases hh
  | true =>
      simp only [component,hp,ite_true]
      intro hz
      apply hv
      have hpx := (PlanarDirectionTests.polynomialZero_eq_true_iff v.p).mp hp
      apply MvPolynomial.derivation_ext
      intro i
      fin_cases i <;> simp [hpx,hz]

theorem component_eq_of_multiple (v d : FieldData) (f : Generic.Poly ℚ)
    (h : d.value = f • v.value) :
    polynomialValue (component v d) = f * polynomialValue (component v v) := by
  cases hp : PlanarDirectionTests.polynomialZero v.p with
  | false =>
      have hh := congrArg (fun D : Generic.PolyDer ℚ => D (MvPolynomial.X 0)) h
      simpa [component,hp,Derivation.smul_apply,smul_eq_mul] using hh
  | true =>
      have hh := congrArg (fun D : Generic.PolyDer ℚ => D (MvPolynomial.X 1)) h
      simpa [component,hp,Derivation.smul_apply,smul_eq_mul] using hh

/-- Multiplication by a nonzero polynomial preserves rational independence. -/
theorem products_independent (bs : List BivariateData) (q : BivariateData)
    (hq : polynomialValue q ≠ 0)
    (hbs : LinearIndependent ℚ (GreedyBasis.family polynomialValue bs)) :
    LinearIndependent ℚ (GreedyBasis.family polynomialValue (products bs q)) := by
  have hi : LinearIndependent ℚ
      (fun i : Fin bs.length => polynomialValue (bs.get i) * polynomialValue q) := by
    simpa only [Function.comp_def,GreedyBasis.family,LinearMap.mulRight_apply] using
      hbs.map' (LinearMap.mulRight ℚ (polynomialValue q))
      (LinearMap.ker_eq_bot.mpr (mul_left_injective₀ hq))
  let e : Fin (products bs q).length ≃ Fin bs.length := finCongr (products_length bs q)
  have he : (fun i : Fin bs.length => polynomialValue (bs.get i) * polynomialValue q) ∘ e =
      GreedyBasis.family polynomialValue (products bs q) := by
    funext i
    simp [products,e,GreedyBasis.family,List.get_eq_getElem]
  exact (linearIndependent_equiv' e he).mpr hi

/-- Multiplying an element of the monomial span gives an element of the product span. -/
theorem mul_mem_products_span (bs : List BivariateData) (q : BivariateData)
    (f : Generic.Poly ℚ) (hf : f ∈ GreedyBasis.listSpan (k := ℚ) polynomialValue bs) :
    f * polynomialValue q ∈ GreedyBasis.listSpan (k := ℚ) polynomialValue (products bs q) := by
  have hm : GreedyBasis.listSpan (k := ℚ) polynomialValue bs ≤
      (GreedyBasis.listSpan (k := ℚ) polynomialValue (products bs q)).comap
        (LinearMap.mulRight ℚ (polynomialValue q)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change polynomialValue (bs.get i) * polynomialValue q ∈
      GreedyBasis.listSpan (k := ℚ) polynomialValue (products bs q)
    rw [← PlanarPolynomial.polynomialValue_mul]
    apply Submodule.subset_span
    rw [GreedyBasis.range_family]
    exact List.mem_map.mpr ⟨PlanarPolynomial.mul (bs.get i) q,
      List.mem_map.mpr ⟨bs.get i,List.get_mem bs i,rfl⟩,rfl⟩
  exact hm hf

/-- The same coefficient row factors out the common polynomial multiplier. -/
theorem linearCombination_products (bs : List BivariateData) (q : BivariateData)
    (c : Vector ℚ (products bs q).length) :
    polynomialValue (linearCombination (products bs q) c) =
      polynomialValue (linearCombination bs (Vector.cast (products_length bs q) c)) *
        polynomialValue q := by
  rw [PlanarPolynomialCoordinates.linearCombination_value,
    PlanarPolynomialCoordinates.linearCombination_value,Finset.sum_mul]
  apply Fintype.sum_equiv (finCongr (products_length bs q))
  intro i
  simp [products,List.get_eq_getElem]

/-- Once the true scalar lies in the degree square, the computed scalar is exact. -/
theorem guess_eq_multiplier (v d : FieldData) (f : BivariateData) (n : ℕ)
    (hv : v.value ≠ 0) (hd : d.value = polynomialValue f • v.value)
    (hf : polynomialValue f ∈ GreedyBasis.listSpan (k := ℚ) polynomialValue
      (PlanarPolynomialGrid.monomials (n+1))) :
    polynomialValue (guess v d n) = polynomialValue f := by
  let bs := PlanarPolynomialGrid.monomials (n+1)
  have hq := component_nonzero v hv
  have hi := products_independent bs (component v v) hq
    (PlanarPolynomialGrid.monomials_linearIndependent _ (Nat.succ_pos n))
  have he := component_eq_of_multiple v d (polynomialValue f) hd
  have hm : polynomialValue (component v d) ∈
      GreedyBasis.listSpan (k := ℚ) polynomialValue (products bs (component v v)) := by
    rw [he]
    exact mul_mem_products_span bs (component v v) (polynomialValue f) hf
  have hc := PlanarPolynomialCoordinates.coefficients_reconstruct
    (products bs (component v v)) (component v d) hi hm
  rw [linearCombination_products] at hc
  change polynomialValue (guess v d n) * polynomialValue (component v v) =
    polynomialValue (component v d) at hc
  exact mul_left_injective₀ hq (hc.trans he)

theorem tryMultiplier_sound (v d : FieldData) (n : ℕ) (f : BivariateData)
    (h : tryMultiplier v d n = some f) :
    d.value = polynomialValue f • v.value := by
  unfold tryMultiplier at h
  split_ifs at h with hc
  · cases h
    exact (tangentCoefficientTest_eq_true_iff _ _ _).mp hc

/-- Every actual polynomial tangency succeeds at some finite degree bound. -/
theorem exists_checked (v d : FieldData) (hv : v.value ≠ 0)
    (ht : Tangent.IsTangent v.value d.value) : ∃ n, checked v d n = true := by
  obtain ⟨f,hf⟩ := (tangentCoefficientTest_exists_iff v d).mpr ht
  have hd := (tangentCoefficientTest_eq_true_iff v d f).mp hf
  obtain ⟨n,hn⟩ := PlanarPolynomialGrid.exists_monomial_span f
  refine ⟨n,(tangentCoefficientTest_eq_true_iff v d (guess v d n)).mpr ?_⟩
  rw [guess_eq_multiplier v d f n hv hd hn]
  exact hd

theorem exists_tryMultiplier_iff (v d : FieldData) (hv : v.value ≠ 0) :
    (∃ n f, tryMultiplier v d n = some f) ↔ Tangent.IsTangent v.value d.value := by
  constructor
  · rintro ⟨n,f,hf⟩
    exact ⟨polynomialValue f,tryMultiplier_sound v d n f hf⟩
  · intro ht
    obtain ⟨n,hn⟩ := exists_checked v d hv ht
    exact ⟨n,guess v d n,by simp [tryMultiplier,hn]⟩

/-- The first successful degree bound; the tangency proof establishes termination. -/
def extractDegree (v d : FieldData) (hv : v.value ≠ 0)
    (ht : Tangent.IsTangent v.value d.value) : ℕ := Nat.find (exists_checked v d hv ht)

/-- Total executable scalar extraction on a nonzero direction and a tangent field. -/
def extract (v d : FieldData) (hv : v.value ≠ 0)
    (ht : Tangent.IsTangent v.value d.value) : BivariateData :=
  guess v d (extractDegree v d hv ht)

theorem extract_checked (v d : FieldData) (hv : v.value ≠ 0)
    (ht : Tangent.IsTangent v.value d.value) :
    tangentCoefficientTest v d (extract v d hv ht) = true :=
  Nat.find_spec (exists_checked v d hv ht)

theorem extract_sound (v d : FieldData) (hv : v.value ≠ 0)
    (ht : Tangent.IsTangent v.value d.value) :
    d.value = polynomialValue (extract v d hv ht) • v.value :=
  (tangentCoefficientTest_eq_true_iff _ _ _).mp (extract_checked v d hv ht)

/-- Materialize a normalizer coefficient by extracting the tangent bracket multiplier. -/
def extractNormalizer (d v : FieldData) (hv : v.value ≠ 0)
    (hn : Tangent.Normalizes d.value v.value) : BivariateData :=
  extract v (d.bracket v) hv (by simpa only [FieldData.bracket_value,Tangent.Normalizes] using hn)

theorem extractNormalizer_checked (d v : FieldData) (hv : v.value ≠ 0)
    (hn : Tangent.Normalizes d.value v.value) :
    normalizerCoefficientTest d v (extractNormalizer d v hv hn) = true :=
  extract_checked v (d.bracket v) hv
    (by simpa only [FieldData.bracket_value,Tangent.Normalizes] using hn)

theorem extractNormalizer_sound (d v : FieldData) (hv : v.value ≠ 0)
    (hn : Tangent.Normalizes d.value v.value) :
    ⁅d.value,v.value⁆ = polynomialValue (extractNormalizer d v hv hn) • v.value :=
  (normalizerCoefficientTest_eq_true_iff _ _ _).mp (extractNormalizer_checked d v hv hn)

/-- Materialize all tangent multipliers once, in exactly the original list order. -/
def extractTangents (ds : List FieldData) (v : FieldData) (hv : v.value ≠ 0)
    (ht : ∀ i : Fin ds.length, Tangent.IsTangent v.value (ds.get i).value) :
    Vector BivariateData ds.length :=
  Vector.ofFn (fun i => extract v (ds.get i) hv (ht i))

theorem extractTangents_sound (ds : List FieldData) (v : FieldData) (hv : v.value ≠ 0)
    (ht : ∀ i : Fin ds.length, Tangent.IsTangent v.value (ds.get i).value) (i : Fin ds.length) :
    (ds.get i).value = polynomialValue ((extractTangents ds v hv ht)[i.val]) • v.value := by
  simp only [extractTangents,Vector.getElem_ofFn]
  exact extract_sound v (ds.get i) hv (ht i)

/-- Materialize all scalar normalizer operators once, in input order. -/
def extractNormalizers (ds : List FieldData) (v : FieldData) (hv : v.value ≠ 0)
    (hn : ∀ i : Fin ds.length, Tangent.Normalizes (ds.get i).value v.value) :
    Vector BivariateData ds.length :=
  Vector.ofFn (fun i => extractNormalizer (ds.get i) v hv (hn i))

theorem extractNormalizers_sound (ds : List FieldData) (v : FieldData) (hv : v.value ≠ 0)
    (hn : ∀ i : Fin ds.length, Tangent.Normalizes (ds.get i).value v.value) (i : Fin ds.length) :
    ⁅(ds.get i).value,v.value⁆ = polynomialValue ((extractNormalizers ds v hv hn)[i.val]) • v.value := by
  simp only [extractNormalizers,Vector.getElem_ofFn]
  exact extractNormalizer_sound (ds.get i) v hv (hn i)

end Closure.PlanarPolynomialMultiplier
