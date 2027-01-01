/- Reconstructed actual value-stage rank census and actual absolute
phase forward noncut rank tips. Fresh kernel checking required. -/
module
public import GeneralMultibrot.ActualB13RawRankCyclic
public import GeneralMultibrot.ActualB13AuxiliaryNoncutBridge
public import GeneralMultibrot.ActualPhaseABoundedMetricTower
public import GeneralMultibrot.ActualPhaseAValuePhysicalPetals
public import GeneralMultibrot.ActualRelativeMarkedChildGeometry
public import GeneralMultibrot.ActualDLPhysicalFatComponents
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRelativeMarkedChildGeometry
open GeneralMultibrot.ActualDLSinglePetalNoncut GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualDLPhysicalFatComponents
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3600000

theorem actual_stage_raw_rank_census {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)(n:ℕ):
    let N:=T.cell (n+1)
    let a:=N.y
    let p:=T.p (n+1)
    let i₀:Fin p:=⟨0,T.p_pos (n+1)⟩
    let Q:=criticalIter d c '' littleFill (T.L (n+1))
    ∃R:RawRankCensus hd c p a N.A N.B 1 Q (N.W i₀),
      ∀j:Fin d,R.w j=R.v ⟨(j.val+1)%d,Nat.mod_lt _ (by omega)⟩:=by
  intro N a p i₀ Q
  let f:=criticalIter d c
  have hp0:0 < T.p n:=T.p_pos n
  obtain ⟨haP,haQ⟩:=actual_next_state_anchor hd (T.qBound n).1
    (T.yPeriod n) (T.L n) (T.L (n+1)) (T.cell n) N
  obtain ⟨hAP,hBP⟩:=actual_PhaseA_value_gap_both_fixed hd (T.qBound n).1 hc
    (T.yPeriod n) (T.L n) (T.L (n+1)) (T.cell n) N
  have haF:f^[p] a=a:=by
    change f^[T.p n*T.q n] N.y=N.y
    rw[iterate_mul]
    exact Function.iterate_fixed haP.periodic.2 (T.q n)
  have hNo:=critical_orbit_cannot_meet_preperiodic hc (m:=0) haP.1
    (by simpa[orbitPoint] using haP.periodic.2)
  have hReg:a∉criticalValueSet d c p:=not_mem_criticalValueSet_iff.2 fun k _ _=>(hNo k).symm
  let M:MarkedStrip hd c p a N.A N.B 1 Q (N.W i₀):=by
    have hM:=N.marks i₀
    rw[N.mExact i₀] at hM
    simpa only[i₀,Nat.sub_zero,zero_add,iterate_one,Q,a] using hM
  have hW:N.W i₀=connectedComponentIn (f^[p] ⁻¹' sectorBelow hd c N.A N.B 1 a) c:=by
    rw[N.WExact]
    simp[rawSource,i₀,f,criticalIter,zero_pow (by omega:0 < d).ne',a]
    rfl
  exact actual_raw_rank_census_complete_caps hd hc.1 one_pos N.gap.2.2.1 N.gapWidth N.gap.1 N.gap.2.1
    hAP hBP hReg haQ haF M hW
    (fun v hv hn θ hθ=>actual_PhaseA_value_access_angle_normalization hd (T.qBound n).1 hc
      (T.yPeriod n) (T.L n) (T.L (n+1)) (T.G (n+1)) (T.cell n) N hv hn hθ)

end GeneralMultibrot.ActualNormalizedFilledEnd
