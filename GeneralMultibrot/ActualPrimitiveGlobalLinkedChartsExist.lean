/- Pointwise strict chart construction for every actual global linked
graph member. No limit or new own-copy identification is needed here:
uniform original recovery gives a phase-safe literal frame, and the
narrow Green trap is made *inside that frame*. The same construction
works at the model center y=0, without dividing by the critical value.
Together with core upper semicontinuity this supplies a genuine local
chart for the whole linked graph, not merely a selected family. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
public import GeneralMultibrot.ActualPrimitiveGlobalLinkedLocalChart
public import GeneralMultibrot.ActualPrimitiveUniformNarrowChartBarrierWithQ
public import GeneralMultibrot.ActualPrimitiveGenericModelRoomStrictEligible
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPrimitiveLinkedPaths GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveGlobalLinkedGraph GeneralMultibrot.ActualPrimitiveGlobalLinkedLocalChart
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveWeakModelChart GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveGenericModelRoomStrictEligible
open GeneralMultibrot.ActualPrimitiveUniformNarrowChartBarrierWithQ
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
namespace GeneralMultibrot.ActualPrimitiveGlobalLinkedChartsExist
set_option autoImplicit false
set_option maxHeartbeats 4200000

theorem actual_global_linked_graph_member_strict_chart {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    (σ:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(a:ℂ)(hFrames:FixedCenterFrameProvider d n a)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    {q₀:ℂ × ℂ}(hq₀:q₀∈GlobalLinkedGraph d (n+1) a Y):
    ∃G:ℂ→ℂ,G=actualReturn d n σ q₀.1∧
    ∃M N:Set ℂ,∃X:ModelChart G M N,
      ∃Up:Set ℂ,∃cap:ℝ,IsCompact (closure Up)∧
        q₀.1∈X.openClass d (n+1) (coeffScale d n σ) cap Up a∧
        q₀∈ActualEligibleGraph (d:=d) (n:=n) X σ cap Up a Y∧
        (∀ᶠ q in 𝓝 q₀,q∈GlobalLinkedGraph d (n+1) a Y↔
          q∈ActualEligibleGraph (d:=d) (n:=n) X σ cap Up a Y):=by
  have hGraph := hq₀
  obtain ⟨hy,hc,R,hSep,hLink,J,β,hJ,hJ0,hImg,O,hO,hKO,hConj,hAE⟩:=hq₀
  have hFramesCopy := hFrames
  obtain ⟨b,B,C,ρ,hb,hB,hC,hρ,hρ1,hFrame⟩:=hFramesCopy
  obtain ⟨T,R',hSc,hP,hLabel,hFU,hFV,hK,hSame,hRoom,hPhase,hLinked⟩:=
    hFrame le_rfl le_rfl le_rfl le_rfl (by omega:2≤n+1) hσ hc R hSep hLink
      hy J β hJ hJ0 hImg hO hKO hConj hAE
  let N:=T.O∩T.L.U
  have hN:IsOpen N:=T.Oopen.inter T.L.Uopen
  have hKN:fill T.L⊆N:=fun z hz=>⟨T.core hz,fill_sub_source _ hz⟩
  have hF0:T.P 0∈fill T.L:=by
    intro k
    rw[←iterate_succ_apply]
    exact T.zero (k+1)
  have hG:DifferentiableOn ℂ T.P N:=by
    rw[hP]
    exact (actual_return_holomorphic d n σ q₀.1).differentiableOn
  obtain ⟨X,Up,hUp,hUpc,hUpcomp,hUpN,hWUp,hQN,hWN⟩:=
    actual_narrow_model_chart_from_local_hybrid_with_Q hd (hYM T.label) T.J T.img
      T.zero hF0 hN hKN subset_rfl hG (fun z hz=>T.conj z hz.1)
  have hModelFit:fill T.L⊆X.Q:=
    X.core.trans (subset_closure.trans (X.HW.trans (subset_closure.trans X.WQ)))
  obtain ⟨L,hL⟩:=isBounded_iff_forall_norm_le.1
    (hUpcomp.image_of_continuousOn (hG.continuousOn.mono hUpN)).isBounded
  let cap:ℝ:=4*(max L 0+1)
  have hCap:∀z∈closure Up,‖T.P z‖<cap/2:=by
    intro z hz
    have h:=hL (T.P z) (mem_image_of_mem _ hz)
    dsimp[cap]
    linarith[le_max_left L 0,le_max_right L 0]
  have hFit:ModelRoomFits T.L X Up cap:=
    ⟨hUpN.trans inter_subset_right,hQN.trans inter_subset_right,hModelFit,
      fun z hz=>by rw[dist_self];exact half_pos X.Rpos,hCap⟩
  have hc4:‖q₀.1‖<4:=(mem_closedBall_zero_iff.1 (multibrotSet_subset_closedBall hd hc)).trans_lt (by norm_num)
  obtain ⟨hStrict,hElig⟩:=actual_generic_model_room_frame_fit_strict_eligible hd hp hYM hc4 hSc R'
      hRoom hPhase hLinked T hP hFU hK X Up cap hFit
  have hFit':(fun z:ℂ=>coeffScale d n σ q₀.1*z) ''littleFill R'.L⊆X.Q:=hK ▸ hModelFit
  have hGerm:=actual_global_linked_graph_local_chart_germ hd hp σ hσ a hFrames hY hYM hClass
    X cap Up hUpcomp hGraph hStrict R' hFit'
  have hElig':q₀∈ActualEligibleGraph (d:=d) (n:=n) X σ cap Up a Y:=by simpa[hLabel] using hElig
  exact ⟨T.P,hP,fill T.L,N,X,Up,cap,hUpcomp,hStrict,hElig',hGerm⟩

end GeneralMultibrot.ActualPrimitiveGlobalLinkedChartsExist
