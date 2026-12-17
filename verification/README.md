# Local verification record · 17 December 2026

This record covers the source distribution of version 0.1.0. The project has
no public commit associated with this run. The Palomar service did not run
the comparison. No remote preflight, rendering or editorial review is claimed.

## Evidence

| Check | How to inspect the result |
| --- | --- |
| Source integrity | [Port manifest](port-manifest.json) and [additional changes](port-adjustments.patch) |
| Lean build | [Build log](build.log) from the first project module through the final Lake summary |
| Lake Comparator | [Comparator log](comparator.log) with the verdict of each kernel |
| Examples and axioms | [Lean output](regression.log), [test summary](tests.log), [expected axiom sets](axiom-audits.json) |
| Infinite example | [Hermite input and certificate](hermite-certificate.json) |
| Release checks | [Metadata and source checks](metadata.log) and [machine-readable summary](RESULT.json) |

The original Stage38D archive is identified by SHA-256 in the manifest.
Starting from `Closure.PlanarCertifiedDecision`, the import graph contains 288
project modules. For 280 of them only the module header, import visibility and
section annotations changed. In eight modules the port also adjusted visibility,
an import or proof steps. The patch records the full differences after applying
the uniform header conversion. The two Comparator files are separate from
this graph. The regression module imports the solution and is never imported
by it. All 291 Lean sources begin with `module`.

From the repository root, `python3 scripts/check-port.py` checks the ported
sources and build inputs. Supplying the original unified Stage38D ZIP as its
sole argument additionally checks the original 288 hashes and reconstructs
the patch. The original ZIP is unnecessary for the build or proof check.
The root `SHA256SUMS` covers every distributed file other than itself.

## Build and comparison

The nine dependency checkouts were matched to [lake-manifest.json](../lake-manifest.json).
The Mathlib cache supplied imported dependencies. Lake built all 288 local
solver modules and both entry points from source. The 80 warnings in the
solver concern lint and deprecated names. Ten placeholder warnings come
from the independent statement in [Challenge.lean](../Challenge.lean).
Only the statement contains proof holes.

The comparison used Lean 4.35.0 on x86-64 Linux. Lake built and exported
both sides during the run. It read the eight theorem names, two definition
names and three permitted axioms from [comparator.json](../comparator.json).
A temporary copy also specified external kernels. The solution was checked
by con-ron in verified mode, NanoDa, and the Lean kernel. The declaration
count reported by con-ron includes transitive dependencies.

The standard [verification script](../scripts/verify.sh) uses the con-ron and
NanoDa binaries bundled with Lean. The recorded run used bundled NanoDa and
the con-ron binary selected for Lean 4.35.0 in the
[Palomar checker manifest](https://github.com/PalomarRegistry/PalomarSubmission/blob/371b10270cd842146ac1d535cfa756092da526ff/checker-revisions.json).
To reproduce that selection, set `PALOMAR_CON_RON` to the absolute path of
the Linux con-ron binary from Lean v4.37.0-rc2. The script checks its SHA-256
and invokes it with `--jobs=2 --verified`. This does not change the Lean
toolchain used for the project.

The first stock sandbox launch stopped before dependency resolution completed
because bubblewrap could not create a missing mount point on this host.
For the recorded run, an outer read-only filesystem provided the standard
mount points and a writable Lake build directory. This host also restricts
network setup. A launcher selected via `COMPARATOR_BWRAP` created a fresh
offline network namespace with Linux `unshare` for each bubblewrap invocation.
Bubblewrap kept that isolated namespace without configuring loopback and
applied Lake's filesystem restrictions. No proof checker, source file or
exporter was patched. The repository does not set this host-specific override.

## Tests and limits

[Regression.lean](../Tests/Regression.lean) tests the actual solver on the
empty list and on the quadratic example. It proves four successful replays
and five rejections using kernel reduction. The Hermite run supplies the
C3 witness with code 3250 to `solveWithHint` and checks its decoding. This
example does not benchmark exhaustive search. When the same hint is supplied
for the quadratic example the solver recovers the finite result.

The [test script](../scripts/test.py) checks 65 axiom reports against the
permitted set, compares the printed certificate with the stored data and
executes the README example. The exported comparison concerns precisely
the declarations named in the configuration. The mathematical scope is
described in the [project README](../README.md).

The local metadata checks used the v0.4 formalization schema, the CFF 1.2.0
schema and selected checks from the pinned PalomarSubmission revision.
The license text matches the pinned Mathlib license byte for byte. The
workflow input templates were parsed with synthetic repository identifiers.
The registry's own canonical dependency build, license recognition and
end-to-end workflow remain separate checks.
