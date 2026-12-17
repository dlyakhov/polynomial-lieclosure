# Deciding finite-dimensionality of Lie algebras of planar polynomial vector fields in Lean

**Dmitry Lyakhov** · Lean 4.35.0 · Mathlib 4.35.0 · [Apache-2.0](LICENSE)

Companion to [An algorithmic criterion for finite-dimensionality of Lie algebras of planar polynomial vector fields](https://arxiv.org/abs/2612.26469v1), arXiv:2612.26469v1.

Given finitely many polynomial vector fields on the plane with rational coefficients,
can we decide whether their Lie brackets span a finite-dimensional vector space?
Repeatedly adjoining new brackets suffices when the span stabilizes. If it keeps
growing, any finite number of iterations can leave the question open.

The Lean solver interleaves the search for a basis with a search for a certificate
of infinite dimension. For every input it returns either a rational basis, whose
length is the dimension, or a certificate that can be checked independently of
the search. The implementation uses exact arithmetic. Its proof of termination
gives no practical bound on the running time of exhaustive search.

[Mathematical statement](Challenge.lean) · [Proof interface](Solution.lean) ·
[Solver](Closure/PlanarCertifiedDecision.lean) · [Regression tests](Tests/Regression.lean)

## Two examples

For the fields ∂/∂x and x² ∂/∂x the first bracket gives 2x ∂/∂x. Bracketing
these three fields produces no new direction over ℚ. The solver returns a
basis of length three.

Now take X = xy ∂/∂x + ∂/∂y and Z = ∂/∂x. If the nth iterated bracket of
X with Z is pₙ(y) ∂/∂x, then p₀ = 1 and pₙ₊₁ = pₙ′ − y pₙ. The degree
increases at every step, so these fields are linearly independent. The
following code checks a C3 witness for this input. Its value is `true`.

```lean
module

import Closure.PlanarCertifiedDecision
meta import Closure.PlanarCertifiedDecision

open Closure.PlanarPolynomial (FieldData)
open Closure.PlanarCertifiedDecision (replay)

def hermite : List FieldData :=
  [FieldData.ofCoefficients [[], [0, 1]] [[1]],
   FieldData.ofCoefficients [[1]] []]

#eval replay hermite ⟨.c3, 3250⟩
```

Rows encode ascending powers of y, and each row contains coefficients in
ascending powers of x. Code 3250 is meaningful with its tag, ordered input
and this version of the checker. The tests also check that replacing this
input by the finite example causes replay to fail. A rejected witness alone
does not establish finite-dimensionality.

## What the comparison establishes

The reference is the planar part of [Theorem 1, p. 4](https://arxiv.org/pdf/2612.26469v1#page=4).
The statement uses derivations of the two-variable polynomial ring and
Mathlib's Lie span. Scalars in this span are constants. Empty lists, repeated
generators and zero fields are allowed. There is no imposed bound on the
number of generators or their degrees.

Each row names a theorem in the namespace `PlanarLie` in both entry points.

| Theorem | Claim |
| --- | --- |
| `input_covers_plane` | Every rational polynomial derivation on the plane can be represented by the input format. |
| `solve_total` | The result of the total solver is never the intermediate answer `pending`. |
| `finite_iff` | The solver returns a basis exactly when the rational Lie span is finite-dimensional. |
| `finite_basis` | The returned list is independent, spans the whole Lie algebra over ℚ and has length equal to its dimension. |
| `infinite_iff` | The solver returns a certificate exactly when the rational Lie span is infinite-dimensional. |
| `returned_certificate_checks` | Every returned certificate passes replay on its original input. |
| `replay_sound` | Every certificate that passes replay proves infinite dimension, whoever supplied it. |
| `complex_finite_iff` | The same finite verdict characterizes finite-dimensionality of the complex Lie span of the coefficient images. |

[Comparator](comparator.json) also checks the two definitions supplied for
`Closure.PlanarCertifiedDecision.solveWithCertificate` and `replay`. The first
must provide the answers described in the table. The second must accept every
certificate returned by the first and can never accept a certificate for a
finite-dimensional input. These conditions jointly ensure that every
infinite-dimensional input has an accepted finite witness.

The ten deliberate holes in `Challenge.lean` specify these eight theorems and
two definitions. Its only direct imports are from Mathlib. The proofs and
implementation in `Solution.lean` and `Closure/` contain no proof holes.
The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

### Relation to the paper

[Theorem 5](https://arxiv.org/pdf/2612.26469v1#page=6) motivates the four
witness formats. C1 uses local leading terms, C2 a Wronskian for polynomial
multiples of a field, C3 an independent iterated adjoint orbit, and C4
independent transverse determinants. Their mathematical realizations appear in
[`Valid`](Closure/PlanarUnifiedCertificate.lean). The proof of
[`negative_complete`](Closure/PlanarEffectiveDecision.lean) supplies a
finite code for every infinite-dimensional input. It suffices to find
one encodable witness on each such input.

In [Algorithm 1](https://arxiv.org/pdf/2612.26469v1#page=25), closure steps
alternate with verification of enumerated candidates. Here round n checks a
bounded closure computation and, if necessary, tries the four tags at code n.
The theorem `eventually_decisive` proves that some round succeeds. The solver
uses `Nat.find` to select the first such round. The intermediate constructors
and the exact scheduling are implementation choices.

The complex theorem concerns the verdict for a rational input after
extension of scalars. The compared basis statement is over ℚ. Preservation
of the actual basis over ℂ, arbitrary complex inputs, the one-variable
algorithm, the separate homogeneous algorithm and the applications are
outside the compared claims.

## Reproduce the checks

On Linux with Git, Bash, Python 3, elan and bubblewrap with working user
namespaces, run the following from the repository root.

```bash
python3 scripts/check-port.py
bash scripts/verify.sh
```

The first command checks the 288-module import closure and the hashes of the
solver, entry points and build configuration. The second retrieves the
Mathlib cache, builds the entry points, runs the regression tests and invokes
Lake Comparator with independent kernels. The first build requires network
access for dependencies. The source is pinned by [lean-toolchain](lean-toolchain)
and [lake-manifest.json](lake-manifest.json).

To rerun only the examples and axiom audits after the build, use
`python3 scripts/test.py`. See [verification](verification/README.md) for
the local test record and its scope. A public repository can run the
manual [Palomar mechanical preflight](.github/workflows/palomar-preflight.yml)
on a selected commit. The workflow does not submit the project to the registry.

## Authorship and citation

Dmitry Lyakhov is the author and responsible maintainer. AI assistants contributed
to the mathematics, Lean proofs, debugging, module port and verification under
his direction. [formalization.yaml](formalization.yaml) records the scope,
automation and review history. [CITATION.cff](CITATION.cff) identifies the
software and the companion preprint. The repository license applies to this
source distribution. The paper and dependencies retain their own terms.
