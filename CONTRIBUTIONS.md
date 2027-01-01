# Contributions and provenance

## Human role

The public handle **gombegit** identifies the human project initiator and
maintainer. The initiator selected the density and fiber questions, directed
the AI work, asked about obstacles and verification progress, and chose to
publish the two developments together with separate statements and evidence.

During the earlier local connectivity project, the initiator also asked AI
systems to explain repeated obstacles and suggested changes of direction.
The [base revision](https://github.com/gombegit/multibrot-lean/blob/b4f2547edcda1cade9055abbab00c50b564c3471/README.md)
records that history. The effect of particular suggestions on the new proofs
has not been established.

## AI and existing work

AI systems generated the mathematical exposition and Lean code for both
extensions. This includes proof planning, writing lemmas, adapting existing
proofs and assembling the final arguments. AI also prepared the statement
checks, automation, publication text and verification records. The human
initiator makes no claim of sole mathematical authorship or independent
line-by-line verification.

- The density development reuses the local connectivity proof and its
  boundary rigidity argument. The benchmark definitions are credited in
  [DensityBenchmarkDefinitions.lean](GeneralMultibrot/DensityBenchmarkDefinitions.lean).
- The fiber development uses rational separation lines following
  [Schleicher, Definitions 3.1 and 3.2](https://arxiv.org/pdf/math/9902155#page=9).
  It specializes arguments in the original Lean development to rational ray
  pairs and uses the density development for hyperbolic components.
- The existing credits for mathematical sources and reused software remain
  in [SOURCES.md](SOURCES.md), [ported/CHANGES.md](ported/CHANGES.md)
  and the individual source files.

This account does not assign a percentage of discovery credit. No claim of
priority or endorsement by an earlier author is made.

## 日本語での貢献の記録

**gombegit** は人間の発起人・管理者です。双曲性の稠密性とファイバーの
自明性を課題に選び、AI に作業を指示し、難所と検証状況を確認し、
二つの結果を同じ場所に掲載して検証記録を分ける方針を決めました。

両結果について、今回の数学的な説明と Lean 形式化の全編を AI が作成しました。
証明方針の検討、先行研究や既存コードの利用・改変、補題の証明、
最終定理の組み立て、エラー修正、検査の実行、公開資料の準備にも AI を用いました。
以前の局所連結性の研究では、発起人が AI に行き詰まった理由を説明させ、
別の方針を提案したこともあります。個々の提案が今回の二つの証明にどう
影響したかは確定していません。発起人が単独で数学的証明を構成したことや、
証明全体を人手で独立に検証したことを主張しません。
