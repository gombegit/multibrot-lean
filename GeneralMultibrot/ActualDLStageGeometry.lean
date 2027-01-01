/- Exact full marked geometry at each actual finite satellite level.
All d boundary marks and all absolute phase residues are retained. -/
module
public import GeneralMultibrot.ActualDLLevel
public import GeneralMultibrot.ActualSatelliteCopyStage
public import GeneralMultibrot.ActualDLCharacteristicPhaseAvoidance
public import GeneralMultibrot.ActualDLStripFirstExit
public import GeneralMultibrot.ActualLittleConnected
public import GeneralMultibrot.ActualHybridRegularLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualFullWakeSeparatedReturn
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualWakeNarrowCopyReturn
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDLCharacteristicPhaseAvoidance GeneralMultibrot.ActualDLStripFirstExit
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualHybridRegularLift
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.CutTopology
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ExteriorCovering
namespace GeneralMultibrot.ActualDLStageGeometry
set_option maxHeartbeats 2200000

theorem actual_DL_level_of_stage {d p q:ℕ}{hd:2≤d}{E:ExteriorData d}{a:ℂ}
    (S:Stage hd E a p q)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c:ℂ}(hc:c∈S.copy)(hne:c≠S.r)
    (hRegular:∀y:ℂ,ExactPeriodicPoint d c y p→1<‖cycleMultiplier d c y p‖→
      ∀k:ℕ,(criticalIter d c)^[k] c≠y):
    ∃y K,Nonempty (Level (n:=p*q) hd c y S.A S.B K):=by
  classical
  let n:=p*q
  let f:=criticalIter d c
  have hn:0<n:=S.pos
  have hcM:c∈multibrotSet d:=hc.1
  have hcW:c∈S.wake:=(hc.2.resolve_left hne).1
  obtain ⟨y,hy,hyR,hyA,hyB,hSame,hcS,L,hLU,hVc,hVb,hVf,hSkip,h0,hyK,hcK,hKC,hNC,hCl,hSurv,_,hLower⟩:=
    actual_wake_narrow_copy_separated_returns hd S.q_ge E hE S.aM S.xExact S.xRep S.AB S.B1 S.aLeft S.aRight
      S.AP S.BP S.AM S.shortest S.excluded S.leftRay S.rightRay S.aWake S.wakeColand c hc hne
  let K:=f '' littleFill L
  have hNoY:=hRegular y hy hyR
  obtain ⟨z,_,_,hzA,_,_,_,hEx0,hAvoid0⟩:=S.mark hE hcM hcW
  have he:z=y:=tendsto_nhds_unique hzA hyA
  subst z
  have hGap:NextGap (landingAngles d hd c y) S.A S.B:=⟨hyA,hyB,S.AB,S.B1.le,fun w hw=>hEx0 0 w (by simpa only [orbitPoint,iterate_zero,id_eq] using hw)⟩
  have hKK:K⊆filledJuliaSet d c:=by
    rintro _ ⟨z,hz,rfl⟩
    change z∈f ⁻¹' filledJuliaSet d c
    rw [preimage_filledJuliaSet hd]
    exact littleCycle_subset_filled hn L (mem_littleCycle.2 ⟨0,hn,z,hz,by simp⟩)
  have hInv:MapsTo (f^[n]) K K:=by
    rintro _ ⟨z,hz,rfl⟩
    rw[show f^[n] (f z)=f (f^[n] z) by rw[←iterate_succ_apply,iterate_succ_apply']]
    exact mem_image_of_mem _ (littleFill_return_invariant L hz)
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,S.A)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hyA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,S.B)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hyB
  have hLine:=actual_closed_pair_line hd hcM hAL hBL
  have hPart:K\{y}⊆inside hd c y S.A S.B:=by
    intro w hw
    rcases closure_comp hLine.1 _ (hCl hw.1) with h|h
    · exact h
    · have he:w∈filledJuliaSet d c∩cut hd c y S.A S.B:=⟨hKK hw.1,h⟩
      rw[show filledJuliaSet d c∩cut hd c y S.A S.B={y} from hLine.2] at he
      exact (hw.2 he).elim
  have hFyc:f^[n] c∈sectorBelow hd c S.A S.B 1 y:=by
    have hFcK:=hInv hcK
    exact ⟨hPart ⟨hFcK,hNoY n⟩,by
      change greenPotential d c (f^[n] c)<1
      rw[greenPotential_zero_of_mem_filled hd (hKK hFcK)]
      norm_num⟩
  let V:=sectorBelow hd c S.A S.B 1 y
  have hVo:IsOpen V:=(hLine.1.isOpen_compl.connectedComponentIn).inter
    (isOpen_lt ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const)
  have hVbd:Bornology.IsBounded V:=(isCompact_greenSet hd c (I:=Icc 0 1) isCompact_Icc).isBounded.subset
    (fun w hw=>⟨greenPotential_nonneg d hd c w,hw.2.le⟩)
  let W:Fin n→Set ℂ:=fun i=>connectedComponentIn ((f^[n-i.val])⁻¹' V) (f^[i.val] c)
  let i₀:Fin n:=⟨0,hn⟩
  have hW0:W i₀=connectedComponentIn ((f^[n])⁻¹' V) c:=by simp[W,i₀]
  have hEqP:narrowPuzzle hd c n S.A S.B=connectedComponentIn ((f^[n])⁻¹' V) (narrowSample hd c n S.A S.B):=
    actual_narrow_puzzle_eq_raw_component hd hcM S.AB S.B1 hyA hyB S.AP
  have hcCl:c∈closure (narrowPuzzle hd c n S.A S.B):=by
    have h:=hcK
    change c∈K at h
    have hS:K={z:ℂ|∀j:ℕ,(f^[n])^[j] z∈closure (narrowPuzzle hd c n S.A S.B)}:=hSurv
    rw[hS] at h
    simpa using h 0
  have hcRaw:c∈narrowPuzzle hd c n S.A S.B:=by
    rw[hEqP] at hcCl ⊢
    have hClose:IsClosed ((f^[n])⁻¹' V)ᶜ:=(hVo.preimage (return_continuous d c n)).isClosed_compl
    have hComp:closure (connectedComponentIn ((f^[n])⁻¹' V) (narrowSample hd c n S.A S.B))⊆
      connectedComponentIn ((f^[n])⁻¹' V) (narrowSample hd c n S.A S.B)∪((f^[n])⁻¹' V)ᶜ:=by
      simpa only [compl_compl] using closure_comp hClose (narrowSample hd c n S.A S.B)
    exact (hComp hcCl).resolve_right (fun h=>h hFyc)
  have hNarrow:narrowPuzzle hd c n S.A S.B=W i₀:=by
    rw[hW0,hEqP]
    rw[hEqP] at hcRaw
    exact connectedComponentIn_eq hcRaw
  have hFix:orbitPoint d c y n=y:=(show IsPeriodicPt f p y from hy.periodic.2).mul_const q
  have hRep:1<‖cycleMultiplier d c y n‖:=by
    rw[show n=p*q from rfl,cycleMultiplier_multiple hy.periodic,norm_pow]
    exact one_lt_pow₀ hyR (by have:=S.q_ge;omega)
  have hcV:c∈V:=⟨hcS,by change greenPotential d c c<1;rw[greenPotential_zero_of_mem_filled hd (hKK hcK)];norm_num⟩
  have hPick:∀i:Fin n,∃M:MarkedStrip hd c (n-i.val) y S.A S.B 1 (f^[i.val] '' K) (W i),
      ∃j:Fin d,M.x j=f^[i.val] y:=by
    intro i
    have hReg:y∉criticalValueSet d c (n-i.val):=by
      apply not_mem_criticalValueSet_iff.2
      intro k hk _ he
      apply hNoY (k-1)
      have e:criticalOrbit d c k=f^[k-1] c:=by
        change f^[k] 0=f^[k-1] c
        calc
          f^[k] 0=f^[(k-1)+1] 0:=by congr 1;omega
          _=f^[k-1] (f 0):=iterate_succ_apply _ _ _
          _=f^[k-1] c:=congrArg (f^[k-1]) (criticalIter_zero (by omega:0<d) c)
      rw[←e];exact he.symm
    have haC:f^[i.val] c∈f^[i.val+1] '' littleFill L:=by
      obtain ⟨w,hw,he⟩:=hcK
      exact ⟨w,hw,by rw[iterate_succ_apply];exact congrArg (f^[i.val]) he⟩
    have ha:f^[n-i.val] (f^[i.val] c)∈V:=by
      rw[←iterate_add_apply,Nat.sub_add_cancel i.isLt.le]
      exact hFyc
    have he:(criticalIter d c)^[i.val+1] '' littleFill L=f^[i.val] '' K:=by change f^[i.val+1] '' littleFill L=f^[i.val] '' K;rw[iterate_succ,image_comp]
    rw[←he]
    exact actual_complete_child_raw_strip hd hn i.isLt hcM L hLU hVc hVb hVf hSkip h0 hyK hNC
      S.AB S.B1 one_pos hyA hyB S.AP S.AM hFix hRep hEx0 hAvoid0 hReg hcV haC ha
  choose M hM using hPick
  have hNoOther:=actual_satellite_nonvalue_phases_avoid_characteristic hd S.q_ge hcM hy hyR L hLU hVc hVb hVf
    hSkip h0 hGap S.B1 S.AP S.AM hAvoid0 hyK hCl hLower
  have hNe:(K\{y}).Nonempty:=⟨c,hcK,by simpa using hNoY 0⟩
  refine ⟨y,K,⟨⟨hn,W,M,?_,fun _=>rfl,hGap,S.B1,hAvoid0,hCl,hInv,hKK,hcK,?_,?_,hNoOther,hNoY,hyK,hNe⟩⟩⟩
  · intro i
    rw[hW0]
    exact phase_image_component hd c i.isLt.le hVo hVbd hFyc
  · exact hNarrow ▸ hSurv
  · simpa only [i₀,iterate_zero,id_eq] using hM i₀

end GeneralMultibrot.ActualDLStageGeometry
