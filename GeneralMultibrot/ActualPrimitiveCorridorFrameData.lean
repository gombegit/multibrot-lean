/- The literal bounded corridor framed-return record. Isolated from
atlas election so the compact eligible graph imports only this type,
not redundant finite atlas consumers. -/
module
public import GeneralMultibrot.FramedUnicriticalGerm
public import GeneralMultibrot.RigidityLocalQC
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
namespace GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
structure CorridorFrame(d:ℕ)(Y:Set ℂ)(b B C ρ:ℝ) where
  P:ℂ→ℂ
  L:Frame d P
  zero:(0:ℂ)∈fill L
  fLo:b≤‖deriv L.source.φ 0‖
  fHi:‖deriv L.source.φ 0‖≤B
  gLo:b≤‖deriv L.target.φ 0‖
  gHi:‖deriv L.target.φ 0‖≤B
  critical:‖P 0‖≤C
  nest:L.U⊆L.target.φ ''closedBall (0:ℂ) ρ
  jet:(deriv L.source.φ 0)^d=L.ω*deriv L.target.φ 0
  a:ℂ
  label:a∈Y
  J:ℂ≃ₜℂ
  β:BeltramiCoeff
  qc:IsQCAnalytic J β
  center:J 0=0
  img:J ''fill L=filledJuliaSet d a
  O:Set ℂ
  Oopen:IsOpen O
  core:fill L⊆O
  conj:∀z∈O,J (P z)=criticalIter d a (J z)
  ae:∀ᵐ z:ℂ,z∈fill L→DifferentiableAt ℂ J z

end GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
