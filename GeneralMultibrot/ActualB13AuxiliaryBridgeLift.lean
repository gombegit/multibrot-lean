/- Reconstructed relative-lift continuation. The bridge is in the
actual annular component; it does NOT identify arbitrary deck sheets. -/
module
public import GeneralMultibrot.ActualB13AuxiliaryNoncutBridge
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualJordanRingHeight (RingCoordinates)
open GeneralMultibrot.CanonicalStripAutomorphism (cs ds ds_cs cs_mem ds_diff ds_mem)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000
local notation "𝔻" => ball (0:ℂ) 1

structure RelativeOuterAccessLift (p R:ℂ→ℂ)(h:ℝ)(κ:ℝ→ℂ)(v:ℂ)(l:ℂ→ℂ):Prop where
  holo:DifferentiableOn ℂ l (S h)
  maps:MapsTo l (S h) 𝔻
  proj:∀z∈S h,p (l z)=R z
  arc:∃ε>0,∃γ:ℝ→ℂ,ContinuousOn γ (Ioo 0 ε)∧
    (∀t∈Ioo 0 ε,γ t∈S h∧R (γ t)=κ t)∧
    Tendsto (fun t=>l (γ t)) (𝓝[>]0) (𝓝 v)

theorem actual_outer_to_relative {p R:ℂ→ℂ}{h:ℝ}{κ:ℝ→ℂ}{l:ℂ→ℂ}
    (L:OuterAccessLift p R h κ l):RelativeOuterAccessLift p R h κ 0 l:=
  ⟨L.holo,L.maps,L.proj,L.arc⟩

/-- Lift any continued physical arc on the same strip image,
without requiring the terminal lift to coincide with the disk base. -/
theorem actual_relative_access_from_image {Y W K:Set ℂ}{p l:ℂ→ℂ}
    (hp:Univ Y p)(A:RingCoordinates W K)(hWY:W\K⊆Y)
    (hl:DifferentiableOn ℂ l (S A.h))(hlm:MapsTo l (S A.h) 𝔻)(hle:∀z∈S A.h,p (l z)=A.P z)
    (hWK:IsOpen (W\K)){κ g:ℝ→ℂ}{v:ℂ}{ε:ℝ}(hε:0 < ε)
    (hgc:ContinuousOn g (Ioo 0 ε))(hgm:MapsTo g (Ioo 0 ε) 𝔻)
    (hgP:∀t∈Ioo 0 ε,p (g t)=κ t)(hκ:MapsTo κ (Ioo 0 ε) (W\K))
    (hgL:Tendsto g (𝓝[>]0) (𝓝 v))
    {t:ℝ}(ht:t∈Ioo 0 ε)(htIm:g t∈l '' S A.h):
    RelativeOuterAccessLift p A.P A.h κ v l:=by
  obtain ⟨z,hz,hzEq⟩:=htIm
  let Q:=A.P∘ds A.h
  have hQ:=actual_end_disk_cover A.chart.af
  have hQz:Q (cs A.h z)=κ t:=by
    change A.P (ds A.h (cs A.h z))=κ t
    rw[ds_cs A.chart.af.h_pos hz,←hle _ hz,hzEq,hgP _ ht]
  have hκc:ContinuousOn κ (Ioo 0 ε):=(hp.diff.continuousOn.comp hgc hgm).congr
    (fun x hx=>(hgP _ hx).symm)
  obtain ⟨a,hac,ham,haP,ha0⟩:=GeneralMultibrot.UnboundedMotionLiftCompare.actual_lift_convex hQ hWK (convex_Ioo 0 ε) hκc hκ ht
    (cs_mem A.chart.af.h_pos hz) hQz
  let γ:=fun s=>ds A.h (a s)
  have hγc:ContinuousOn γ (Ioo 0 ε):=(ds_diff A.h).continuousOn.comp hac ham
  have hγm:MapsTo γ (Ioo 0 ε) (S A.h):=fun s hs=>ds_mem A.chart.af.h_pos (ham hs)
  have hγP:∀s∈Ioo 0 ε,A.P (γ s)=κ s:=haP
  have hEq:∀s∈Ioo 0 ε,l (γ s)=g s:=local_lift_eq isPreconnected_Ioo
    (hl.continuousOn.comp hγc hγm) hgc
    (fun s hs=>hp.inj_near (mem_ball_zero_iff.1 (hlm (hγm hs))))
    (fun s hs=>by rw[hle _ (hγm hs),hγP _ hs,hgP _ hs]) ht
    (by dsimp[γ];rw[ha0,ds_cs A.chart.af.h_pos hz,hzEq])
  exact ⟨hl,hlm,hle,ε,hε,γ,hγc,fun s hs=>⟨hγm hs,hγP _ hs⟩,
    hgL.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hε) fun s hs=>(hEq _ hs).symm)⟩

/-- One actual connected local bridge around the endpoint propagates
membership of a fixed whole outer-strip image to another ray lift.
All inverse operations take place on a single true local sheet. -/
theorem actual_outer_component_propagates {Y W K:Set ℂ}{p l:ℂ→ℂ}
    (hp:Univ Y p)(A:RingCoordinates W K)(hWY:W\K⊆Y)
    (hl:DifferentiableOn ℂ l (S A.h))(hlm:MapsTo l (S A.h) 𝔻)(hle:∀z∈S A.h,p (l z)=A.P z)
    {U C:Set ℂ}(hU:IsOpen U)(hUD:U⊆𝔻)(hInj:InjOn p U)
    (hCp:IsPreconnected C)(hC:C⊆p '' U∩(W\K))
    {v:ℂ}(hv:v∈l '' S A.h∩U)(hvC:p v∈C)
    {w:ℂ}(hw:w∈U)(hwC:p w∈C):w∈l '' S A.h:=by
  let a:=invFunOn p U
  have ha:DifferentiableOn ℂ a (p '' U):=(hp.diff.mono hUD).invFunOn hU hInj
  have haB:BijOn a (p '' U) U:=hInj.bijOn_image.symm hInj.bijOn_image.invOn_invFunOn.symm
  have haM:MapsTo a (p '' U) U:=haB.mapsTo
  have haP:∀z∈p '' U,p (a z)=z:=hInj.bijOn_image.invOn_invFunOn.2
  have hLeft:∀z∈U,a (p z)=z:=hInj.leftInvOn_invFunOn
  obtain ⟨z,hz,hzEq⟩:=hv.1
  have hA:=actual_same_outer_lift_along_path hp A hWY hl hlm hle hCp
    (ha.continuousOn.mono (hC.trans inter_subset_left))
    ((haM.mono_right hUD).mono_left (hC.trans inter_subset_left))
    (fun z hz=>by rw[haP _ (hC hz).1];exact (hC hz).2)
    hvC hz (by rw[hLeft _ hv.2,hzEq])
  have H:=hA hwC
  rwa[hLeft _ hw] at H

theorem actual_outer_relative_access_same_lift_of_local_bridge {Y W K:Set ℂ}{p l:ℂ→ℂ}
    (hp:Univ Y p)(A:RingCoordinates W K)(hWY:W\K⊆Y)
    (hl:DifferentiableOn ℂ l (S A.h))(hlm:MapsTo l (S A.h) 𝔻)(hle:∀z∈S A.h,p (l z)=A.P z)
    {v:ℂ}(hv:v∈𝔻){g₀ g₁:ℝ→ℂ}
    (hL₀:Tendsto g₀ (𝓝[>]0) (𝓝 v))(hL₁:Tendsto g₁ (𝓝[>]0) (𝓝 v))
    (h₀:∀ᶠ t in 𝓝[>]0,g₀ t∈l '' S A.h)
    (hBridge:∀O∈𝓝 (p v),∃C:Set ℂ,IsPreconnected C∧C⊆O∩(W\K)∧
      (∀ᶠ t in 𝓝[>]0,p (g₀ t)∈C)∧(∀ᶠ t in 𝓝[>]0,p (g₁ t)∈C)):
    ∀ᶠ t in 𝓝[>]0,g₁ t∈l '' S A.h:=by
  obtain ⟨G,hGo,hGv,hGi⟩:=hp.inj_near (mem_ball_zero_iff.1 hv)
  let U:=G∩𝔻
  have hUo:IsOpen U:=hGo.inter isOpen_ball
  have hvU:v∈U:=⟨hGv,hv⟩
  have hUD:U⊆𝔻:=inter_subset_right
  have hInj:InjOn p U:=hGi.mono inter_subset_left
  have hPo:IsOpen (p '' U):=actual_regular_open_image hUo (hp.diff.mono hUD) (fun z hz=>hp.deriv_ne z (hUD hz))
  obtain ⟨C,hCc,hCU,hC₀,hC₁⟩:=hBridge (p '' U) (hPo.mem_nhds (mem_image_of_mem _ hvU))
  obtain ⟨t,⟨htL,htU⟩,htC⟩:=((h₀.and (hL₀.eventually (hUo.mem_nhds hvU))).and hC₀).exists
  filter_upwards[hL₁.eventually (hUo.mem_nhds hvU),hC₁] with s hs hsC
  exact actual_outer_component_propagates hp A hWY hl hlm hle hUo hUD hInj hCc hCU ⟨htL,htU⟩ htC hs hsC

end GeneralMultibrot.ActualNormalizedFilledEnd
