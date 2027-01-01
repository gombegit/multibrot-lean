# Local connectivity of Multibrot sets in every degree

For each integer $d \ge 2$ and complex parameter $c$, put $z_0 = 0$ and
$z_{k+1}=z_k^d+c$. The set $M_d$ consists of the parameters for which that
orbit is bounded. The bound may depend on $c$. The theorem states that $M_d$
is locally connected in its subspace topology. Every point has a basis of
connected relative neighbourhoods, including at infinitely renormalizable
parameters. For $d=2$ this is the Mandelbrot set.

## The two theorems

[Solution.lean](Solution.lean) exposes two declarations checked with Lean 4.37.1
and the Mathlib revision pinned in [lake-manifest.json](lake-manifest.json).

| Declaration | Quantifier and definition |
|---|---|
| `GeneralMultibrot.all_multibrot_sets_locally_connected` | Every natural degree $d \ge 2$, using boundedness of the orbit of zero |
| `Mandelbrot.MLC_general_exponent` | Every natural exponent $n$, using failure of the orbit to tend to infinity |

The first statement has no extra assumptions on parameters, types of
renormalization or separation of points. [AllDegrees.lean](GeneralMultibrot/AllDegrees.lean)
proves equivalence of the universal statements. For exponent zero the parameter
set is the plane. For exponent one it is the singleton containing zero.

## Verification record

The [bounded-orbit](evidence/CheckSolution.log) and [all-exponent](evidence/CheckAllDegrees.log) axiom reports list only `propext`,
`Classical.choice` and `Quot.sound` for both theorems. The proof modules
contain no unresolved placeholders. [Challenge.lean](Challenge.lean) states
both targets independently using Mathlib. Its two intentional placeholders
are isolated from the proof. [Lean compared the types](evidence/CompareTypes.log)
in the environment of the challenge imports.

The release test used a separate Git checkout of the publication sources.
It reused the pinned package dependencies and compiled project modules.
It rebuilt the final case split, GeneralMultibrot, Solution and Challenge,
then rechecked the targets with Lake's `--rehash`.
[The verification log](evidence/checks.log) records the compiler,
statement comparison, axiom reports and proof scan. Check the inputs and
reports with `sha256sum -c evidence/SHA256SUMS` on Linux.

### GitHub Actions for the first public release

[Check full on 4.37.1](https://github.com/gombegit/multibrot-lean/actions/runs/53148406477/job/164581848794)
completed successfully on **2027-01-01 at 15:53:40 UTC** for
[commit d6ba5c2](https://github.com/gombegit/multibrot-lean/commit/d6ba5c29f938a60ec77c20205be10fa5ef6a473f).
The full job ran [VERIFY/run.sh](VERIFY/run.sh), including the build, axiom audits,
type comparison and compiled proof scan. [Saved job fields and step outcomes](evidence/Actions.json)
come from the public GitHub API. This record covers that commit. The proof
sources and the workflow are unchanged in this documentation update.

### Additional local checks

[Verified con-ron and NanoDa](evidence/Replay.log) accepted the exported solution.
Con-ron accepted 146,008 declarations including library dependencies and
confirmed both named targets against the independent Challenge. The standalone
stock `leanchecker` exhausted memory without returning a verdict on the full
export. [Lake Comparator](evidence/Comparator.json) accepted both the statement
comparison and the axiom check on the supplied exports. Bubblewrap could not
start the sandboxed kernel, so the complete Comparator run did not pass.

Some Lean source comments retain status labels and digests from earlier
drafts. The release results refer to the files listed in the
[verification manifest](evidence/SHA256SUMS). The two Solution statements
use the same normed field instance for the complex numbers as the minimal
Challenge environment.

The sandboxed Comparator stopped during dependency resolution because Bubblewrap could not create a mount point on the read-only file system. A second attempt without a build cache stopped at the same point.
The local checks above ran separately. Palomar verification and registration
have not taken place.
No claim is made about priority or independent human peer review.

## Guide to the proof

1. [Classify parameters](GeneralMultibrot/ActualParameterCensus.lean) and treat
   [irrationally neutral cycles](GeneralMultibrot/ActualIrrationalNeutralMLC.lean).
   The [finite-cut argument](GeneralMultibrot/ActualRepellingPairFiniteCutReduction.lean)
   and [boundary reduction](GeneralMultibrot/ActualPrimitiveMixedBoundaryBridge.lean)
   would turn a failure of local connectivity into a pair of distinct
   boundary parameters with a separation obstruction.
2. The [final case split](GeneralMultibrot/ActualGeneralMultibrotLocalConnectedDirect.lean)
   brings together the [finite prefix](GeneralMultibrot/ActualFinitePrefixParameterRigidity.lean)
   and [recurrent](GeneralMultibrot/ActualAKLSRecurrentOriginalPlane.lean) results
   with the [mixed alternative](GeneralMultibrot/ActualB13MixedTailRetainsPrimitiveWitness.lean).
3. The remaining arguments cover [infinitely many marked primitive stages](GeneralMultibrot/ActualPrimitiveStandaloneActualGeneratorRigidity.lean)
   and satellite tails with [bounded](GeneralMultibrot/ActualH4BalancedRawTailDirectRigidity.lean)
   or [unbounded](GeneralMultibrot/ActualUnboundedTailCopyShrinkage.lean)
   relative periods. [The branch audit](evidence/CheckBranches.log) records the
   axioms of the six results used in the final split. The conditional tests
   under `VERIFY/` are separate from the proof.

## Several complex variables

The [exterior principal solution](GeneralMultibrot/ActualPrimitivePrincipalJointExterior.lean)
depends on a parameter in a complex normed space and a complex variable. Its
domain need not be a subset of the complex plane. The proof now uses
[SeveralVariables.analytic_of_diff](GeneralMultibrot/SeveralVariables.lean).
On an open set in a complex normed space, a complex-valued Fréchet differentiable
function has a convergent local multilinear power series. The proof bounds the
derivative using Schwarz estimates, applies the Cauchy integral formula on
lines, and sums the resulting Taylor series. The coefficient bounds follow
the approach in [BanachAnalyticLimit](GeneralMultibrot/ActualPrimitiveBanachAnalyticLimit.lean).
The projection maps on tangent spaces use the Banach-space-valued version
[BanachAnalytic.analytic_of_diff](GeneralMultibrot/BanachAnalytic.lean).
Its proof uses vector-valued Cauchy integrals and the same norm estimates.
Each lemma can be checked on its own.

## Reproduce

Use a clean Linux checkout, Git, Bash, Python 3.11+, curl, tar and zstd.
The scripts use Lean and Mathlib 4.37.1. The manifest pins the dependencies.
On Linux x86-64 the setup script can fetch the pinned Lean release and check
its SHA-256 when Lean is absent. With a standalone installation, set LEAN_BIN
to the directory containing the matching lean and lake executables.
Set LEAN_NUM_THREADS to limit parallelism. Allow substantial time and disk space
for the full dependency tree. Run commands from the root of the checkout.

| Command | Scope |
|---|---|
| `python3 VERIFY/preflight.py` | Static checks of imports, headers, line limits, two target signatures and placeholder tokens |
| `bash VERIFY/run.sh` | Full build, original theorem, two Solution signatures and axiom reports, isolated Challenge build and kernel comparison of both statement types |
| `bash VERIFY/repairs.sh` | Rebuild the 49 modules from the first failed migration pass and additional previously failing modules |
| `bash VERIFY/local-cases.sh` | Check attracting and irrationally neutral parameters, and the reduction to separation of repelling parameters |
| `bash VERIFY/dispatcher.sh` | Check the final assembly under two explicit rigidity assumptions |
| `bash VERIFY/boundary.sh` | Test the final boundary reduction section with its own prerequisites and print its SHA-256 |
| `bash VERIFY/milestones.sh` | Rebuild selected intermediate results and all 147 ported files, then check 105 intermediate and 6 ported declarations for axioms |
| `bash VERIFY/foundations.sh` | Low degrees, equivalence of formulations and supporting global properties |
| `bash VERIFY/reduction.sh` | Set up the environment, audit and replay the low degrees and equivalence in leanchecker, con-ron and NanoDa |
| `bash VERIFY/attracting.sh` | Build, check axioms and replay the attracting case, parameter classification and conditional two-class reduction |
| `bash VERIFY/replay.sh local-cases` | After the local cases build, replay the irrationally neutral case and two finite-cut results |
| `bash VERIFY/replay.sh analytic` | Build and replay the normed-space power series lemma |
| `bash VERIFY/replay.sh banach` | Replay the Banach-space-valued version for projection maps |
| `bash VERIFY/scan-proofs.sh` | Match ordinary source names within compiled modules and inspect private proof bodies for local axioms and direct uses of placeholders and compiler trust primitives. Add `--partial` for a work in progress. |
| `bash VERIFY/replay.sh mixed` | Check the primitive versus satellite alternative for a given marked sequence |
| `bash VERIFY/replay.sh unbounded` | Check that the copies in a satellite tower with unbounded relative periods have singleton intersection |
| `bash VERIFY/replay.sh full` | Replay both main declarations and compare them with the isolated Challenge in con-ron verified mode |
| `bash check-comparator.sh` | Separate sandboxed statement comparison requiring a working Bubblewrap environment |

### Replaying large proofs

On this host the default `leanexport` process hit the Linux mapping limit
while loading the full solution. To run the alternate export, use

```sh
REPLAY_PROOF_ONLY=1 LEAN_NUM_THREADS=3 bash VERIFY/replay.sh full
```

This option builds [a small driver](VERIFY/ProofExport.lean) with the
toolchain's `leanc` and `libLeanExport`. It loads every local module's
public, server and private proof data, skipping executable intermediate
representation for local modules during export. Lean's own
`LeanExport.dumpEnv` writes the proof terms. The checkers and their
axiom policy are unchanged. The standard and alternate drivers produced
byte-identical Challenge exports and the same SHA-256 digest for the
four low-degree and equivalence declarations. The full local export used the same dependency traversal with a preallocated expression index and an explicit final flush.

When disk space is limited, set `REPLAY_STREAM=1` to compress the export
using zstd and feed the decompressed bytes to leanchecker and NanoDa.
The con-ron stage requires a regular file. Set `REPLAY_WORKDIR` to an
existing directory with space for the uncompressed export during that
stage. It defaults to the system temporary directory. The reduction
replay passed in both modes with the same uncompressed SHA-256.
Set `REPLAY_RETAIN=1` to preserve the exports locally for diagnosis.
The full replay exports both Challenge statements in a separate process.
It requires con-ron to justify each of their names with the checked Solution.
The command also checks for the names in the proof export before replay.
The scripts record the SHA-256 of the decompressed proof stream.
A local run does not use the Palomar sandbox.

After the build, `lake env lean --run VERIFY/CompareTypes.lean` reads the two
compiled theorem signatures separately. Lean checks that these propositions
are definitionally equal in the environment of the imports of Challenge.
This check relies on current build artifacts and only checks types. The proofs
require their own audit and replay.

The [manual GitHub workflow](.github/workflows/check.yml) separates full and partial
checks. A partial job never establishes the main result. A long job can exceed
hosted runner limits. The terminal status of the full build and the two final
axiom reports must be checked on the same commit. The expected foundational
axioms are propext, Classical.choice and Quot.sound. Warnings are still present.
Verification runs create separate directories under verification-runs. Local
kernel replay does not substitute for the registry's independent verification.

## Sources and production

See [the source comparison](SOURCES.md) and [porting notes](ported/CHANGES.md).
The human initiator asked the AI to explain obstacles and reconsider which
features of the quadratic argument were essential. They proposed grouping
one inverse branch separately from the other $d-1$, representing $d$-way
branching by a chain of binary splits, and testing intermediate claims by
looking for counterexamples. They also questioned whether strong rigidity
was necessary for local connectivity. The AI explored these suggestions,
including a graph interpretation of binary splitting. These examples
describe the search for a proof. They do not identify a decisive step in
the final argument or assign authorship of any particular lemma.

AI systems produced the entire original mathematical narrative and Lean formalization,
drawing on the cited literature and pre-existing code. The migration, testing
scripts and documentation also used AI. The source credits for third-party
work remain in place. No independent human review of every step is claimed.

This project is distributed under the [Apache License, Version 2.0](LICENSE).
Third-party authors retain their credits and licence notices. See
[the porting record](ported/CHANGES.md) and [sources](SOURCES.md).
See [the project metadata](formalization.yaml) and the [Palomar checklist](PALOMAR.md).
The file ending in `.yaml.in` is an unused template.

## 日本語

複素パラメータ $c$ ごとに $0$ から $z \mapsto z^d + c$ を反復します。
各整数 $d \ge 2$ で軌道が有界になるパラメータの集合は、複素平面から入る相対位相で局所連結です。
軌道が無限遠に逃げないという定義では、次数0・1を含む全自然数版も検証しました。

Lean 4.37.1 で両定理の証明、使用公理、問題文との型の一致を確認し、
con-ron と NanoDa による証明項の再検査にも成功しました。標準版 leanchecker による全証明の再検査はメモリ不足で判定に至りませんでした。
初回公開版 `d6ba5c2` は日本時間 2027 年 1 月 2 日 00:53:40 に GitHub Actions の [Check full on 4.37.1](evidence/Actions.json) に合格しました。
`Challenge.lean` の2か所の仮証明は照合する問題文だけにあり、証明に読み込まれません。
書き出したデータに対し Comparator の命題・公理の照合が成功しました。隔離環境を起動できず、Comparator 全体は未完了です。

発起人は AI に難所を説明させ、二次の場合に固有の条件や強い剛性の必要性を問い直しました。
また、逆枝を一つと残りに分ける案、$d$ 分岐を二分岐の連鎖で扱う案、中間命題の反例を探す案を提案しました。
AI は分岐をグラフで扱う方法などを検討しました。これらは証明を探る過程での役割を記したものです。
各提案が最終証明に及ぼした影響は確定していません。既存の研究やコードを利用し、
本プロジェクトの自然言語原稿と Lean 形式化の全編を AI が作成しました。
