# ThomasseClub — Lean 4 + Mathlib formalization of arXiv:2612.09406

Paper: J. Brukhman, *An elementary proof of Thomassé's directed path conjecture*, arXiv:2612.09406.

> **Theorem.** For every integer d ≥ 1, every finite nonempty oriented graph with minimum
> outdegree at least d contains a directed path of length 2d. The bound is sharp.

## Files

| File | Content |
|---|---|
| `ThomasseClub/Statement.lean` | Mathlib-native specification, **definitions only, no proofs**: `IsOriented`, `outdeg` (`Set.ncard` of out-neighbours), `HasDirectedPath G ℓ` (injective `Fin (ℓ+1) → V` with consecutive arcs; length counts arcs), `ThomasseStatement`, `SharpnessStatement`. Read this file to check what is claimed. |
| `ThomasseClub/Main.lean` | `thomasse` / `thomasseStatement`: proved by bridging the specification to `Thomasse.AllDegrees.finitePath`, the author's formal proof of §§2–5 of the paper. |
| `ThomasseClub/Sharpness.lean` | `sharpness`: the cyclic tournament on `ZMod (2d+1)`, proved directly in Mathlib, independent of the upstream library. |
| `Audit.lean` | `#check` of the main statements and `#print axioms`. |
| `fetch-upstream.sh` | Fetches the author's library into `vendor-thomasse/` at the commit pinned in `vendor-thomasse/UPSTREAM_COMMIT`. |

## Dependency on the author's library

The main proof uses the author's own Lean library, J. Brukhman,
[github.com/jbrukh/thomasse-path-conjecture](https://github.com/jbrukh/thomasse-path-conjecture),
pinned at commit `add86cbb13caf44b83d9e951f3ab54f00ce28371` (its `lean/` directory).
That repository does not state a license, so it is **not** copied here; `fetch-upstream.sh` downloads it.
The files in this directory are the Club's own work.

## Build and check

Lean v4.19.0, Mathlib v4.19.0:

```sh
cd lean
sh fetch-upstream.sh
lake exe cache get && lake build && lake env lean Audit.lean
```

Expected: the build succeeds with `warningAsError = true`, and `#print axioms` reports only
`[propext, Classical.choice, Quot.sound]` for `thomasseStatement` and `sharpness`.

## Verification record (Club Tasks #4–#6, December 2026)

- **Statement fidelity (Task #5, independent audit): confirmed.** The specification matches the paper's
  Theorem and its sharpness remark: no off-by-one between length and order (`HasDirectedPath G 0 ↔ Nonempty V`),
  every hypothesis is needed (without `Nonempty` the empty graph, without orientation the 2-cycle, are counterexamples),
  and the hypotheses are satisfiable for every d (cyclic tournament). The bridge in `Main.lean` does not weaken anything.
- **Clean rebuild:** 1118/1118 jobs, zero warnings; no `sorry`, `admit`, `native_decide`, `axiom`,
  `implemented_by`, `extern` or `unsafe` in our files or in the upstream library.
- **Axioms:** `thomasseStatement`, `sharpness` and `thomasse` depend only on `[propext, Classical.choice, Quot.sound]`.
- **Kernel replay (Task #6, run twice independently):** all 29 upstream modules (775 declarations) were
  replayed by the Lean kernel, and the 21 dependencies of the main theorem were checked.
  Upstream's single-process `ReplayAllDegrees.lean` runs out of memory under a 4 GiB limit, so the
  replay was split into one process per module; the kernel rejected nothing.

**Not yet reviewed:** a lemma-by-lemma comparison of the paper's Lemmas 2–6 with the corresponding
upstream Lean lemmas. Correctness does not depend on it, since the kernel checks the main theorem end to end;
it only concerns how closely the formal proof follows the paper's structure.

Optional improvements suggested by the audit, not applied: make `ThomasseStatement` universe-polymorphic,
and add `Nat.card V = 2 * d + 1` to `SharpnessStatement`.
