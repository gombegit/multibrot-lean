/- Actual finite center level and exact agreement with any previously
constructed narrow survivor phase from the same physical ray pair.
No arbitrary choice of a little return or hidden Stage reindexing. -/
module
public import GeneralMultibrot.ActualDLStageGeometry
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualHybridRegularLift GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.CutTopology GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualFixedPortraitTransitive
namespace GeneralMultibrot.ActualDLLevelAlignment
set_option maxHeartbeats 1400000

theorem actual_DL_level_at_center {d p q N:ℕ}{hd:2≤d}{E:ExteriorData d}{a:ℂ}
    (S:Stage hd E a p q)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c:ℂ}(hc:c∈S.copy)(hne:c≠S.r)(hCenter:IsCenter d c N):
    ∃y K,Nonempty (Level (n:=p*q) hd c y S.A S.B K):=by
  apply actual_DL_level_of_stage S hE hc hne
  intro y hy hRep k h
  have hμ:cycleMultiplier d c y p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hRep).ne')
  have hNo:=center_critical_orbit_avoids_regular_periodic hd hCenter hy.periodic hμ (k+1)
  apply hNo
  change (criticalIter d c)^[k+1] 0=y
  rw[iterate_succ_apply,PolynomialCovering.criticalIter_zero (by omega:0<d)]
  exact h

theorem actual_DL_level_matches_value_survivor {d n:ℕ}{hd:2≤d}{c y:ℂ}{A B:ℝ}{K C:Set ℂ}
    (hc:c∈multibrotSet d)(G:Level (n:=n) hd c y A B K)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)
    (hC:C={z:ℂ|∀j:ℕ,((criticalIter d c)^[n])^[j] z∈closure (narrowPuzzle hd c n A B)})
    (hcC:c∈C):
    G.W (base G)=narrowPuzzle hd c n A B ∧ K=C:=by
  let f:=criticalIter d c
  let V:=sectorBelow hd c A B 1 y
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact G.gap.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact G.gap.2.1
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have hFyc:f^[n] c∈V:=by
    have hzK:=G.invariant G.critical
    have hGz:=G.global hzK
    have hIn:f^[n] c∈inside hd c y A B:=by
      rcases closure_comp hLine.1 _ (G.closed_capture hzK) with h|h
      · exact h
      · have he:f^[n] c∈filledJuliaSet d c∩cut hd c y A B:=⟨hGz,h⟩
        have hzy:f^[n] c=y:=mem_singleton_iff.1 (hLine.2 ▸ he)
        exact (G.avoidOrbit n hzy).elim
    exact ⟨hIn,by change greenPotential d c (f^[n] c)<1;rw[greenPotential_zero_of_mem_filled hd hGz];norm_num⟩
  have hVo:IsOpen V:=(hLine.1.isOpen_compl.connectedComponentIn).inter
    (isOpen_lt ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const)
  have hP:narrowPuzzle hd c n A B=connectedComponentIn (f^[n] ⁻¹' V) (narrowSample hd c n A B):=
    actual_narrow_puzzle_eq_raw_component hd hc G.gap.2.2.1 G.short G.gap.1 G.gap.2.1 hAP
  have hcCl:c∈closure (narrowPuzzle hd c n A B):=by
    have h:=hC ▸ hcC
    simpa only [iterate_zero,id_eq] using h 0
  have hOpenC:c∈narrowPuzzle hd c n A B:=by
    rw[hP] at hcCl ⊢
    have hClose:IsClosed (f^[n] ⁻¹' V)ᶜ:=(hVo.preimage (return_continuous d c n)).isClosed_compl
    have hS:closure (connectedComponentIn (f^[n] ⁻¹' V) (narrowSample hd c n A B))⊆
      connectedComponentIn (f^[n] ⁻¹' V) (narrowSample hd c n A B)∪(f^[n] ⁻¹' V)ᶜ:=by
      simpa only [compl_compl] using closure_comp hClose (narrowSample hd c n A B)
    exact (hS hcCl).resolve_right (fun h=>h hFyc)
  have hW:G.W (base G)=narrowPuzzle hd c n A B:=by
    have h:=G.raw (base G)
    rw[hP] at hOpenC ⊢
    simpa [base,connectedComponentIn_eq hOpenC] using h
  refine ⟨hW,?_⟩
  have hW':G.W ⟨0,G.pos⟩=narrowPuzzle hd c n A B:=hW
  rw[G.survivor,hW',hC]

end GeneralMultibrot.ActualDLLevelAlignment
