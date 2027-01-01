# Palomar submission checklist

The root [formalization.yaml](formalization.yaml) records the human roles and use
of AI. Review those commitments before submitting. The [initial GitHub Actions job](evidence/Actions.json)
and the [local replays](evidence/Replay.log) have separate scopes. See also the
[export comparison result](evidence/Comparator.json).
The sandboxed Comparator stopped during dependency resolution because Bubblewrap could not create a mount point on the read-only file system. A second attempt without a build cache stopped at the same point.
The local checks above ran separately. Palomar verification and registration
have not taken place.

## Scope of the submission

For a fixed natural number `d ≥ 2` and each complex number `c`, let `z₀ = 0` and `zₙ₊₁ = zₙ^d + c`. The set of parameters for which this sequence is bounded is locally connected in the relative topology of the complex plane. The compared statement includes every parameter in that set, including infinitely renormalizable cases. It places no further assumptions on orbits, puzzle pieces, parameter rays or moduli.

In `Challenge.lean`, the set is written out using only Mathlib. The two deliberate `sorry` markers identify the propositions for comparison. `Solution.lean` imports the public project entry and proves both statements. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The two modules declare the same two names and must be built separately. Never import both into one Lean file.

The [Formal Conjectures formulation](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Mandelbrot.lean) uses nonescape and includes degrees zero and one. The source development addresses the equivalence in `GeneralMultibrot/Base.lean` and the two elementary cases in `GeneralMultibrot/LowDegree.lean`. The second compared theorem uses this definition directly. The equivalence between the two universal statements is proved in `GeneralMultibrot/AllDegrees.lean`. The substantive proof for degrees at least two is imported by Solution.

## Relationship to earlier work

The degree-two instance is the Mandelbrot local connectivity problem. [Kaarel Kurik's registered development](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000167&version=1) treats that instance. The project adapts several pieces of that development. Source credits and the pinned comparison revisions are in [ported/CHANGES.md](ported/CHANGES.md).

In higher degrees, [Schleicher](https://arxiv.org/abs/math/9902155) treats Misiurewicz points and hyperbolic component boundaries. [Avila, Kahn, Lyubich and Shen](https://arxiv.org/abs/math/0507240) cover at most finitely renormalizable maps whose periodic points are all repelling. These results leave other cases to justify. The project includes arguments for infinitely many primitive stages and for satellite tails with bounded or unbounded denominators. It cites [Manvir Jaswal's preprints](https://hexagonmath.org/users/user_1551e047-7e62-41ba-8e1c-43a5bdf2acbd). A complete comparison of the cited arguments, their degree restrictions and the Lean implementation is pending. Priority and novelty have not been established.

## Verification before submission

Check in a clean Linux checkout using the committed toolchain and manifest. The local comparator script needs working user namespaces, Bubblewrap (`bwrap`), Git and Python 3. For the sandboxed comparison use a second fresh checkout with no pre-existing .lake directory. Lake resolves the pinned dependencies there.

```sh
python3 VERIFY/preflight.py
bash VERIFY/run.sh
REPLAY_PROOF_ONLY=1 LEAN_NUM_THREADS=3 bash VERIFY/replay.sh full

# In the separate checkout without .lake, run the following.
bash check-comparator.sh
```

The Comparator script adds the toolchain's con-ron and NanoDa to a temporary local configuration and requires both plus Lean to succeed. Palomar runs its own protected checks. An independent local run can help diagnose failures but cannot register the project.

1. Confirm every proof dependency, run the final axiom checks, and retain the comparison logs. Rebuild after each source change. Every tracked Lean file, including tests, needs a `module` header and at most 10,000 physical lines. Exclude generated build outputs.
2. Review `formalization.yaml`, the responsibilities of the human named in both fields, the source credits, AI disclosure and review status. The file ending in `.yaml.in` is an unused template. Retain the distinction between proof checking and human review.
3. Retain the root `LICENSE` and the corresponding `Apache-2.0` identifier in the metadata. Confirm redistribution rights, preserve third-party notices and document any further modifications.
4. Recheck the [official policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) and [template](https://github.com/PalomarRegistry/PalomarTemplate). When all checks pass, an authorized submitter can use a public GitHub repository, the full 40-character commit SHA and `comparator.json` at [Palomar](https://submit.palomar-registry.org/).
