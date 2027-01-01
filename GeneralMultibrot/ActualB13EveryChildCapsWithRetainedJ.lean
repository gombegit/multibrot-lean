/- Actual complete d-cap family at every child, using the 
same retained J as the partial rectangle cap. The original
Census/Base and trace are inputs, so no independently chosen
rank or deck is introduced. Source-only. -/
module
public import GeneralMultibrot.ActualB13EveryChildRankFactorWithRetainedJ
public import GeneralMultibrot.ActualB13TowerRankEveryChildPhysicalGeometry
public import GeneralMultibrot.ActualB13TowerStageCapsWithOrdinaryInverse
public import GeneralMultibrot.ActualB13AbsolutePhaseRankCapsWithExactInputPin
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualTubeSheetSelection GeneralMultibrot.ActualJordanRingHeight
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻" => ball (0:ℂ) 1
set_option maxHeartbeats 6500000

theorem actual_every_child_caps_with_retained_J {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)(hm:0<m)(n:ℕ)
    {RawW:Set ℂ}
    (R:RawRankCensus hd c (T.p (n+1)) (T.cell (n+1)).y (T.cell (n+1)).A
      (T.cell (n+1)).B 1 (criticalIter d c ''littleFill (T.L (n+1))) RawW)
    (hCyc:∀a,R.w a=R.v (rankSuccessor hd a))
    {zret:ℝ×ℝ→ℂ}
    (Base:StageRankedCapData R ((V.W n (zeroPhase T n)).g (zeroChild T n))
      (V.W n (zeroPhase T n)).Φ ((V.full n (zeroPhase T n)).data.Dyn.G^[T.q n]) zret m C)
    (hzc:ContinuousOn zret (Icc (T.cell (n+1)).A (T.cell (n+1)).B×ˢIoo (0:ℝ) 1))
    (hzm:MapsTo zret (Icc (T.cell (n+1)).A (T.cell (n+1)).B×ˢIoo (0:ℝ) 1) 𝔻)
    (hzLim:Tendsto (fun t:ℝ=>zret ((T.cell (n+1)).A,t)) (𝓝[>]0) (𝓝 0))
    (i:Fin (T.p n))(j:Fin (T.q n))
    {J:ℂ→ℂ}(hJd:DifferentiableOn ℂ J 𝔻)(hJm:MapsTo J 𝔻 𝔻)(hJ0:J 0=0)
    (hJ:∀z∈𝔻,(criticalIter d c)^[T.p (n+1)-(T.child n i j).val]
      ((V.W n i).Φ (J z))=(V.W n (zeroPhase T n)).Φ z):
    let f:=criticalIter d c
    let e:=(T.child n i j).val
    let A:=(V.full n i).data
    let L:=(V.W n (zeroPhase T n)).g (zeroChild T n)
    ∃S₀:RelativePhysicalCapFamily (c:=c) hd A.B A.D₂ A.p ((d:ℝ)^e/(d:ℝ)^(T.p (n+1))) d,
      (∀a,S₀.U a=(d:ℝ)^e*R.Uall a∧S₀.V a=(d:ℝ)^e*R.Vall a)∧
      (∀a,S₀.x a=f^[e] (R.v a)∧S₀.y a=f^[e] (R.w a))∧
      S₀.u ⟨0,by omega⟩=0∧
      (∀a,dd 0 (S₀.u a)≤2*C+π*(d:ℝ)/m)∧
      (∀a,dd 0 (S₀.v a)≤2*C+π*((d+1:ℕ):ℝ)/m)∧
      (∀a,S₀.u a=J (L.T' (L.T 0+Base.left.j a))):=by
  intro f e A L
  let i₀:=zeroPhase T n
  let j₀:=zeroChild T n
  let W₀:=V.W n i₀
  let A₀:=(V.full n i₀).data
  let N:=T.cell (n+1)
  have hGc:ContinuousOn (A₀.Dyn.G^[T.q n]) 𝔻:=
    (actual_physical_inverse_iterate (F:=f^[T.p n]) (R:=W₀.Φ)
      A₀.Dyn.Gdiff A₀.Dyn.Gmaps A₀.Dyn.Gzero
      (actual_bush_inverse_physical_identity (show 0 < d by omega) A₀.A A₀.B A₀.R A₀.J A₀.D₁ A₀.D₂ A₀.hPow A₀.Dyn)
      (T.q n)).1.continuousOn
  obtain ⟨w,hw,hwi,hNear⟩:=W₀.hNear j₀
  obtain ⟨D⟩:=actual_every_child_joint_ring_package V n i j
  obtain ⟨K,hKd,hKm,hK0,hK,hKJ,hJP⟩:=actual_every_child_rank_factor_with_retained_J V n i j hJd hJm hJ0 hJ
  obtain ⟨hDeck,hKinj⟩:=actual_every_child_joint_ring_factor_control D hJd hJm hJ0 hKd hKm hK0 hK hJ
  have hG:=actual_tower_rank_every_child_physical_geometry T hc n R i j
  have hIn:f^[e] ''range R.v⊆T.K n i:=by
    rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    exact (hG.2.2.1 a).1
  have hNC:∀a:Fin d,a.val≠0→IsPreconnected (T.K n i\{f^[e] (R.v a)}):=by
    intro a ha
    apply hG.2.2.2 a
    intro he
    have hEq:=hG.1 (he.trans hG.2.1.symm)
    exact ha (congrArg Fin.val hEq)
  exact actual_absolute_phase_rank_caps_with_exact_input_pin hd hc.1 R hCyc L Base.left Base.caps N.gap.2.2.1
    hzc hzm hzLim hGc A.B A.D₂ D.phaseRing.M hJd hJm hJ0 hK0 hKJ hJP hDeck hKinj
    D.phaseRing.host.symm (fun z hz=>D.Hᵢ.physical _ (D.phaseSafe.trans sdiff_subset hz))
    D.Hᵢ.cap hIn hNC hw hwi hNear hm (W₀.hHeight j₀).1

end GeneralMultibrot.ActualNormalizedFilledEnd
