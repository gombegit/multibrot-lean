/- RECONSTRUCTED AFTER VOLUME ROLLBACK: unverified source; original theorem previously checked, this reconstruction requires a fresh Lean check. -/
/- Actual state-level complete raw-channel selection for arbitrary
degree and every genuine access of the next value-petal anchor.
The complete d preimage marks are the state's own physical record. -/
module
public import GeneralMultibrot.ActualPhaseAValueAccessAngles
public import GeneralMultibrot.ActualB13AuxiliaryRawChannelNonfixed
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualCompleteRawStrip
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2700000

theorem actual_PhaseA_selected_raw_channel_nonfixed {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {c y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lmid:LittleReturn d c (p*q))(G:ReturnGeom Lmid)
    (St:CellSystem hd c 1 Lold X)
    (N:CellSystem hd c 1 Lmid (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    {v:ℂ}(hv:v∈criticalIter d c ''littleFill Lmid)
    (hvReturnNe:(criticalIter d c)^[p*q] v≠N.y)(hvNe:v≠N.y)
    {θ:ℝ}(hθ:θ∈landingAngles d hd c v):
    let Q:=criticalIter d c ''littleFill Lmid
    let i:Fin (p*q):=⟨0,Nat.mul_pos hy.1 (by omega)⟩
    ∃α U V:ℝ,∃k:ℤ,
      α∈landingAngles d hd c v∧phaseAngle α=phaseAngle θ∧
      (d:ℝ)^(p*q)*U=N.A+k∧(d:ℝ)^(p*q)*V=N.B+k∧
      N.A≤U∧U < α∧α < V∧V≤N.B∧
      physicalStrip hd c '' (Ioo 0 (1/(d:ℝ)^(p*q))×ˢ Ioo U V)⊆N.W i∧
      ∃u w:ℂ,u∈Q∧w∈Q∧(criticalIter d c)^[p*q] u=N.y∧(criticalIter d c)^[p*q] w=N.y∧
        U∈landingAngles d hd c u∧V∈landingAngles d hd c w:=by
  intro Q i
  let f:=criticalIter d c
  have hn:0 < p*q:=i.pos
  have hD:0 < (d:ℝ)^(p*q):=by positivity
  obtain ⟨α,hαI,hα,hαθ⟩:=actual_PhaseA_value_access_angle_normalization hd hq hc hy Lold Lmid G St N hv hvNe hθ
  obtain ⟨hAfix,hBfix⟩:=actual_PhaseA_value_gap_both_fixed hd hq hc hy Lold Lmid St N
  obtain ⟨hAper,hAY⟩:=actual_next_state_anchor hd hq hy Lold Lmid St N
  have hNo:=critical_orbit_cannot_meet_preperiodic hc (m:=0) hAper.1
    (by simpa[orbitPoint] using hAper.periodic.2)
  have hReg:N.y∉criticalValueSet d c (p*q):=not_mem_criticalValueSet_iff.2 fun k _ _=>(hNo k).symm
  let M:MarkedStrip hd c (p*q) N.y N.A N.B 1 Q (N.W i):=by
    have hM:=N.marks i
    rw[N.mExact i] at hM
    simpa only[i,Nat.sub_zero,zero_add,iterate_one,Q] using hM
  have hW:N.W i=connectedComponentIn (f^[p*q] ⁻¹' sectorBelow hd c N.A N.B 1 N.y) c:=by
    rw[N.WExact]
    simp[rawSource,i,f,criticalIter,zero_pow (by omega:0 < d).ne']
  obtain ⟨k,U,V,hU,hV,hAU,hUθ,hθV,hVB,hSW,u,w,hu,hw⟩:=
    actual_all_degree_raw_channel_nonfixed hd hn hc.1 one_pos N.gap.2.2.1 N.gapWidth
      N.gap.1 N.gap.2.1 hAfix hBfix M hW hReg hv hvReturnNe hα hαI
  have hUeq:(d:ℝ)^(p*q)*U=N.A+k:=by rw[hU];field_simp
  have hVeq:(d:ℝ)^(p*q)*V=N.B+k:=by rw[hV];field_simp
  have huF:M.x u∈{z|z∈Q∧f^[p*q] z=N.y}:=M.filled_fiber ▸ mem_range_self u
  have hwF:M.x w∈{z|z∈Q∧f^[p*q] z=N.y}:=M.filled_fiber ▸ mem_range_self w
  exact ⟨α,U,V,k,hα,hαθ,hUeq,hVeq,hAU,hUθ,hθV,hVB,hSW,M.x u,M.x w,huF.1,hwF.1,
    huF.2,hwF.2,hu,hw⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
