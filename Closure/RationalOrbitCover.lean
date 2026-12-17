module

public import Closure.RationalOrbitBasis
public import Closure.RationalInputCover

@[expose] public section

/-!
# Preservation of certified raw denominator support

A fixed list of certified places can be reused through successive scalar
orbit computations. The proof follows the actual stored denominators:
`iterateFixed` uses a power of the input denominator product, except that
zero numerators are stored with denominator one. No cancellation, discovery
of new factors, or finite-orbit hypothesis is used in this support argument.
-/

namespace Closure.RationalInputCover

open Polynomial
open Closure.RationalFiniteInput (Place)

/-- Every list covers the unit polynomial, including the empty list. -/
theorem Covered.one (qs : List Place) : Covered qs (1 : ℚ[X]) := by
  intro r hr hdiv
  exact False.elim (hr.not_dvd_one hdiv)

/-- Taking a power introduces no new irreducible factors. -/
theorem Covered.pow {qs : List Place} {p : ℚ[X]}
    (hp : Covered qs p) (n : ℕ) : Covered qs (p ^ n) := by
  intro r hr hdiv
  exact hp r hr (hr.prime.dvd_of_dvd_pow hdiv)

@[simp] theorem covers_one (qs : List Place) : covers qs (1 : ℚ[X]) = true :=
  covers_of_covered qs 1 one_ne_zero (Covered.one qs)

/-- Executable coverage is preserved by products of accepted nonzero inputs. -/
theorem covers_mul (qs : List Place) (p q : ℚ[X])
    (hp : covers qs p = true) (hq : covers qs q = true) :
    covers qs (p * q) = true :=
  covers_of_covered qs (p * q)
    (mul_ne_zero (ne_zero_of_covers qs p hp) (ne_zero_of_covers qs q hq))
    ((covered_of_covers qs p hp).mul (covered_of_covers qs q hq))

/-- Executable coverage is preserved by any nonnegative power. -/
theorem covers_pow (qs : List Place) (p : ℚ[X])
    (hp : covers qs p = true) (n : ℕ) : covers qs (p ^ n) = true :=
  covers_of_covered qs (p ^ n) (pow_ne_zero n (ne_zero_of_covers qs p hp))
    ((covered_of_covers qs p hp).pow n)

end Closure.RationalInputCover

namespace Closure.ExecutableRational

open Polynomial
open Closure.RationalInfinityInput (FractionData)

/-- Zero normalization either leaves the denominator alone or replaces it by one. -/
theorem ofPolynomials_denominator_dvd (P D : ℚ[X]) :
    (ofPolynomials P D).denominator ∣ D := by
  unfold ofPolynomials
  split_ifs
  · simpa only [zero, ExecutablePolynomial.one_eq] using (one_dvd D)
  · exact dvd_rfl

/-- The actual stored denominator divides the prescribed fixed-base power. -/
theorem iterateFixed_denominator_dvd (lam a f : FractionData) (n : ℕ) :
    (iterateFixed lam a f n).denominator ∣ (fixedBase lam a f) ^ (2 * n + 1) := by
  simpa only [iterateFixed, ExecutablePolynomial.pow_eq] using
    ofPolynomials_denominator_dvd (fixedNumerator lam a f n)
      (ExecutablePolynomial.pow (fixedBase lam a f) (2 * n + 1))

end Closure.ExecutableRational

namespace Closure.RationalOrbitCover

open Polynomial
open Closure.RationalInfinityInput (FractionData)
open Closure.RationalFiniteInput (Place)
open Closure.RationalInputCover

/-- A valid fraction whose raw denominator is covered by the fixed place list. -/
def Ready (qs : List Place) (f : FractionData) : Prop :=
  f.Valid ∧ Covered qs f.denominator

/-- A finite list of fractions sharing the same certified denominator support. -/
def ReadyList (qs : List Place) (fs : List FractionData) : Prop :=
  ∀ f ∈ fs, Ready qs f

/-- Readiness is precisely the executable acceptance of the raw denominator. -/
theorem ready_iff_covers (qs : List Place) (f : FractionData) :
    Ready qs f ↔ covers qs f.denominator = true :=
  (covers_eq_true_iff qs f.denominator).symm

theorem Ready.covers {qs : List Place} {f : FractionData}
    (hf : Ready qs f) : covers qs f.denominator = true :=
  (ready_iff_covers qs f).mp hf

/-- Enlarging the place list preserves readiness of a stored fraction. -/
theorem Ready.mono {qs rs : List Place} {f : FractionData}
    (hf : Ready qs f) (hsub : ∀ q ∈ qs, q ∈ rs) : Ready rs f :=
  ⟨hf.1, hf.2.mono hsub⟩

/-- Separate input readiness supplies the exact cover required by the scalar solver. -/
theorem ready_input_covers (qs : List Place) (lam a f : FractionData)
    (hl : Ready qs lam) (ha : Ready qs a) (hf : Ready qs f) :
    covers qs (RationalInputSupport.denominator lam a f) = true := by
  apply covers_of_covered
  · exact RationalInputSupport.denominator_ne_zero lam a f hl.1 ha.1 hf.1
  · rw [RationalInputSupport.denominator_eq]
    exact (hl.2.mul ha.2).mul hf.2

/-- Every fixed-base iterate retains the same raw denominator support.
This statement does not assume validity or a finite-dimensional orbit. -/
theorem iterateFixed_denominator_covered (qs : List Place) (lam a f : FractionData)
    (hl : Covered qs lam.denominator) (ha : Covered qs a.denominator)
    (hf : Covered qs f.denominator) (n : ℕ) :
    Covered qs (ExecutableRational.iterateFixed lam a f n).denominator := by
  have hbase : Covered qs (ExecutableRational.fixedBase lam a f) := by
    rw [ExecutableRational.fixedBase_eq]
    exact (hl.mul ha).mul hf
  exact (hbase.pow (2 * n + 1)).of_dvd
    (ExecutableRational.iterateFixed_denominator_dvd lam a f n)

/-- Validity and the fixed certified support are preserved by every iterate. -/
theorem Ready.iterateFixed {qs : List Place} {lam a f : FractionData}
    (hl : Ready qs lam) (ha : Ready qs a) (hf : Ready qs f) (n : ℕ) :
    Ready qs (ExecutableRational.iterateFixed lam a f n) :=
  ⟨ExecutableRational.iterateFixed_valid lam a f hl.1 ha.1 hf.1 n,
    iterateFixed_denominator_covered qs lam a f hl.2 ha.2 hf.2 n⟩

/-- The same support is preserved in any requested stored prefix.
No positive solver answer is needed for this arithmetic property. -/
theorem Ready.basisData {qs : List Place} {lam a f : FractionData}
    (hl : Ready qs lam) (ha : Ready qs a) (hf : Ready qs f)
    (d : ℕ) (i : Fin d) :
    Ready qs ((RationalMinimal.basisData lam a f d)[i.val]) := by
  change Ready qs (RationalExecutable.orbitPrefix lam a f d i)
  rw [RationalExecutable.prefix_apply]
  exact hl.iterateFixed ha hf i.val

theorem ReadyList.nil (qs : List Place) : ReadyList qs [] := by
  intro f hf
  cases hf

theorem ReadyList.cons {qs : List Place} {f : FractionData} {fs : List FractionData}
    (hf : Ready qs f) (hfs : ReadyList qs fs) : ReadyList qs (f :: fs) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact hf
  · exact hfs g hg

theorem ReadyList.append {qs : List Place} {fs gs : List FractionData}
    (hfs : ReadyList qs fs) (hgs : ReadyList qs gs) : ReadyList qs (fs ++ gs) := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact hfs f hf
  · exact hgs f hf

/-- The executable list representation of the whole prefix is ready for reuse. -/
theorem Ready.basisData_list {qs : List Place} {lam a f : FractionData}
    (hl : Ready qs lam) (ha : Ready qs a) (hf : Ready qs f) (d : ℕ) :
    ReadyList qs (RationalMinimal.basisData lam a f d).toList := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp hg)
  exact hl.basisData ha hf d ⟨i, hi⟩

/-- A common finite support certificate exists for every finite list of valid
fractions. This is mathematical existence, not executable factor discovery. -/
theorem exists_readyList (fs : List FractionData)
    (hvalid : ∀ f ∈ fs, f.Valid) : ∃ qs : List Place, ReadyList qs fs := by
  revert hvalid
  induction fs with
  | nil =>
      intro _
      exact ⟨[], ReadyList.nil []⟩
  | cons f fs ih =>
      intro hvalid
      have hf : f.Valid := hvalid f List.mem_cons_self
      obtain ⟨qs, hqs⟩ := exists_cover f.denominator hf
      obtain ⟨rs, hrs⟩ := ih (fun g hg => hvalid g (List.mem_cons_of_mem f hg))
      refine ⟨qs ++ rs, ReadyList.cons ?_ ?_⟩
      · have hready : Ready qs f := ⟨hf, covered_of_covers qs f.denominator hqs⟩
        exact hready.mono (fun q hq => List.mem_append.mpr (Or.inl hq))
      · intro g hg
        exact (hrs g hg).mono (fun q hq => List.mem_append.mpr (Or.inr hq))

end Closure.RationalOrbitCover
