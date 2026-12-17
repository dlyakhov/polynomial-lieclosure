module

public import Closure.RationalResidueRootTest
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section

/-!
# Deciding an integer root in a polynomial residue field

For a root of an irreducible rational polynomial `q`, evaluation is injective
on polynomials of degree less than `q.degree`. Consequently the executable
rational coefficient test decides the affine indicial equation in the
residue field. Remainders modulo a monic `q` give canonical representatives.
-/

namespace Closure.RationalResiduePencil

open Polynomial

section General
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A reduced polynomial cannot vanish at a root of `q` unless it is zero. -/
theorem aeval_eq_zero_iff_of_degree_lt (q : k[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (p : k[X]) (hp : p.degree < q.degree) :
    Polynomial.aeval c p = 0 ↔ p = 0 := by
  constructor
  · intro h
    exact Polynomial.eq_zero_of_dvd_of_degree_lt ((hq.dvd_iff_aeval_eq_zero hc).mp h) hp
  · rintro rfl
    exact map_zero _

end General

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The affine pencil evaluated at the algebraic root. -/
def ResidueRoot (c : K) (A B : ℚ[X]) (s : ℤ) : Prop :=
  Polynomial.aeval c A * (s : K) + Polynomial.aeval c B = 0

theorem aeval_pencil (c : K) (A B : ℚ[X]) (s : ℤ) :
    Polynomial.aeval c ((s : ℚ) • A + B) =
      Polynomial.aeval c A * (s : K) + Polynomial.aeval c B := by
  simp [Algebra.smul_def, mul_comm]

/-- Equality in the residue field is exactly a finite coefficient equality
when both representatives have degree less than the defining polynomial. -/
theorem residueRoot_iff_integerRoot (q : ℚ[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (A B : ℚ[X])
    (hA : A.degree < q.degree) (hB : B.degree < q.degree) (s : ℤ) :
    ResidueRoot c A B s ↔ RationalResidueRoot.IntegerRoot A B s := by
  have hp : ((s : ℚ) • A + B).degree < q.degree :=
    (Polynomial.degree_add_le _ _).trans_lt
      (max_lt ((Polynomial.degree_smul_le _ _).trans_lt hA) hB)
  unfold ResidueRoot RationalResidueRoot.IntegerRoot
  rw [← aeval_pencil]
  exact aeval_eq_zero_iff_of_degree_lt q hq c hc _ hp

/-- Every integer returned by the executable coefficient test satisfies the
actual equation at the algebraic root. -/
theorem findIntegerRoot_eq_some_sound (q : ℚ[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (A B : ℚ[X])
    (hA : A.degree < q.degree) (hB : B.degree < q.degree) (s : ℤ)
    (hs : RationalResidueRoot.findIntegerRoot A B = some s) :
    ResidueRoot c A B s :=
  (residueRoot_iff_integerRoot q hq c hc A B hA hB s).mpr
    (RationalResidueRoot.findIntegerRoot_eq_some_sound A B s hs)

/-- Completeness of the total coefficient test for the residue-field pencil. -/
theorem findIntegerRoot_isSome_iff (q : ℚ[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (A B : ℚ[X])
    (hA : A.degree < q.degree) (hB : B.degree < q.degree) :
    (RationalResidueRoot.findIntegerRoot A B).isSome = true ↔
      ∃ s : ℤ, ResidueRoot c A B s := by
  rw [RationalResidueRoot.findIntegerRoot_isSome_iff]
  exact exists_congr fun s => (residueRoot_iff_integerRoot q hq c hc A B hA hB s).symm

/-- The `none` result is a proof that no integer solves the residue equation. -/
theorem findIntegerRoot_eq_none_iff (q : ℚ[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (A B : ℚ[X])
    (hA : A.degree < q.degree) (hB : B.degree < q.degree) :
    RationalResidueRoot.findIntegerRoot A B = none ↔
      ¬ ∃ s : ℤ, ResidueRoot c A B s := by
  rw [RationalResidueRoot.findIntegerRoot_eq_none_iff]
  exact not_congr (exists_congr fun s =>
    (residueRoot_iff_integerRoot q hq c hc A B hA hB s).symm)

/-- Reduction modulo `q` does not change the affine pencil at a root of `q`. -/
theorem residueRoot_modByMonic_iff (q : ℚ[X]) (c : K)
    (hc : Polynomial.aeval c q = 0) (P Q : ℚ[X]) (s : ℤ) :
    ResidueRoot c (P %ₘ q) (Q %ₘ q) s ↔ ResidueRoot c P Q s := by
  unfold ResidueRoot
  rw [Polynomial.aeval_modByMonic_eq_self_of_root hc,
    Polynomial.aeval_modByMonic_eq_self_of_root hc]

/-- Canonical remainders automatically satisfy the degree hypotheses. -/
theorem findIntegerRoot_modByMonic_isSome_iff (q : ℚ[X])
    (hq : Irreducible q) (hm : q.Monic) (c : K) (hc : Polynomial.aeval c q = 0)
    (P Q : ℚ[X]) :
    (RationalResidueRoot.findIntegerRoot (P %ₘ q) (Q %ₘ q)).isSome = true ↔
      ∃ s : ℤ, ResidueRoot c P Q s := by
  rw [findIntegerRoot_isSome_iff q hq c hc _ _
    (Polynomial.degree_modByMonic_lt P hm) (Polynomial.degree_modByMonic_lt Q hm)]
  exact exists_congr fun s => residueRoot_modByMonic_iff q c hc P Q s

theorem findIntegerRoot_modByMonic_eq_none_iff (q : ℚ[X])
    (hq : Irreducible q) (hm : q.Monic) (c : K) (hc : Polynomial.aeval c q = 0)
    (P Q : ℚ[X]) :
    RationalResidueRoot.findIntegerRoot (P %ₘ q) (Q %ₘ q) = none ↔
      ¬ ∃ s : ℤ, ResidueRoot c P Q s := by
  rw [findIntegerRoot_eq_none_iff q hq c hc _ _
    (Polynomial.degree_modByMonic_lt P hm) (Polynomial.degree_modByMonic_lt Q hm)]
  exact not_congr (exists_congr fun s => residueRoot_modByMonic_iff q c hc P Q s)

theorem findIntegerRoot_modByMonic_eq_some_sound (q : ℚ[X])
    (hq : Irreducible q) (hm : q.Monic) (c : K) (hc : Polynomial.aeval c q = 0)
    (P Q : ℚ[X]) (s : ℤ)
    (hs : RationalResidueRoot.findIntegerRoot (P %ₘ q) (Q %ₘ q) = some s) :
    ResidueRoot c P Q s := by
  apply (residueRoot_modByMonic_iff q c hc P Q s).mp
  exact findIntegerRoot_eq_some_sound q hq c hc _ _
    (Polynomial.degree_modByMonic_lt P hm) (Polynomial.degree_modByMonic_lt Q hm) s hs

/-- Clearing two nonvanishing residue denominators gives a polynomial pencil.
The common denominator does not change which integers are roots. -/
theorem fraction_residueRoot_iff (c : K) (NA DA NB DB : ℚ[X])
    (hDA : Polynomial.aeval c DA ≠ 0) (hDB : Polynomial.aeval c DB ≠ 0) (s : ℤ) :
    Polynomial.aeval c NA / Polynomial.aeval c DA * (s : K) +
        Polynomial.aeval c NB / Polynomial.aeval c DB = 0 ↔
      ResidueRoot c (NA * DB) (NB * DA) s := by
  unfold ResidueRoot
  simp only [map_mul]
  have heq : Polynomial.aeval c NA / Polynomial.aeval c DA * (s : K) +
      Polynomial.aeval c NB / Polynomial.aeval c DB =
      (Polynomial.aeval c NA * Polynomial.aeval c DB * (s : K) +
        Polynomial.aeval c NB * Polynomial.aeval c DA) /
        (Polynomial.aeval c DA * Polynomial.aeval c DB) := by
    field_simp
  rw [heq]
  exact div_eq_zero_iff.trans (or_iff_left (mul_ne_zero hDA hDB))

/-- A denominator relatively prime to the irreducible does not vanish at
any root of that irreducible. -/
theorem aeval_ne_zero_of_not_dvd (q : ℚ[X]) (hq : Irreducible q)
    (c : K) (hc : Polynomial.aeval c q = 0) (D : ℚ[X]) (hD : ¬ q ∣ D) :
    Polynomial.aeval c D ≠ 0 :=
  fun h => hD ((hq.dvd_iff_aeval_eq_zero hc).mp h)

/-- The executable test also decides a rational residue pencil, after
clearing its nonzero denominators and reducing modulo the monic irreducible. -/
theorem findIntegerRoot_fractions_isSome_iff (q : ℚ[X])
    (hq : Irreducible q) (hm : q.Monic) (c : K) (hc : Polynomial.aeval c q = 0)
    (NA DA NB DB : ℚ[X]) (hDA : ¬ q ∣ DA) (hDB : ¬ q ∣ DB) :
    (RationalResidueRoot.findIntegerRoot ((NA * DB) %ₘ q) ((NB * DA) %ₘ q)).isSome = true ↔
      ∃ s : ℤ, Polynomial.aeval c NA / Polynomial.aeval c DA * (s : K) +
        Polynomial.aeval c NB / Polynomial.aeval c DB = 0 := by
  rw [findIntegerRoot_modByMonic_isSome_iff q hq hm c hc]
  exact exists_congr fun s => (fraction_residueRoot_iff c NA DA NB DB
    (aeval_ne_zero_of_not_dvd q hq c hc DA hDA)
    (aeval_ne_zero_of_not_dvd q hq c hc DB hDB) s).symm

theorem findIntegerRoot_fractions_eq_none_iff (q : ℚ[X])
    (hq : Irreducible q) (hm : q.Monic) (c : K) (hc : Polynomial.aeval c q = 0)
    (NA DA NB DB : ℚ[X]) (hDA : ¬ q ∣ DA) (hDB : ¬ q ∣ DB) :
    RationalResidueRoot.findIntegerRoot ((NA * DB) %ₘ q) ((NB * DA) %ₘ q) = none ↔
      ¬ ∃ s : ℤ, Polynomial.aeval c NA / Polynomial.aeval c DA * (s : K) +
        Polynomial.aeval c NB / Polynomial.aeval c DB = 0 := by
  rw [findIntegerRoot_modByMonic_eq_none_iff q hq hm c hc]
  exact not_congr (exists_congr fun s =>
    (fraction_residueRoot_iff c NA DA NB DB
      (aeval_ne_zero_of_not_dvd q hq c hc DA hDA)
      (aeval_ne_zero_of_not_dvd q hq c hc DB hDB) s).symm)

theorem findIntegerRoot_fractions_eq_some_sound (q : ℚ[X])
    (hq : Irreducible q) (hm : q.Monic) (c : K) (hc : Polynomial.aeval c q = 0)
    (NA DA NB DB : ℚ[X]) (hDA : ¬ q ∣ DA) (hDB : ¬ q ∣ DB) (s : ℤ)
    (hs : RationalResidueRoot.findIntegerRoot ((NA * DB) %ₘ q) ((NB * DA) %ₘ q) = some s) :
    Polynomial.aeval c NA / Polynomial.aeval c DA * (s : K) +
        Polynomial.aeval c NB / Polynomial.aeval c DB = 0 := by
  apply (fraction_residueRoot_iff c NA DA NB DB
    (aeval_ne_zero_of_not_dvd q hq c hc DA hDA)
    (aeval_ne_zero_of_not_dvd q hq c hc DB hDB) s).mpr
  exact findIntegerRoot_modByMonic_eq_some_sound q hq hm c hc _ _ s hs

end Closure.RationalResiduePencil
