/- A sewn cap's genuine lifted attachment phase is the transported
physical marked ray phase at its original vertex. This holds for
EVERY chosen sewn attachment region containing that point, not
just the conveniently transformed sector. Distinct prescribed
physical attachment vertices therefore have distinct actual sewn
ordinary phases. -/
module
public import GeneralMultibrot.ActualDLAttachmentSectorMarks
public import GeneralMultibrot.ActualDLEmbeddedEndTransport
public import GeneralMultibrot.ActualFilledEndDataCore
public import GeneralMultibrot.ActualDLGlobalOrdinaryReturn
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLAttachmentSectorMarks
open GeneralMultibrot.ActualDLClipAttachment GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.CutTopology
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualInverseSectorEveryVertex
open GeneralMultibrot.ExteriorCovering GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLEmbeddedEndTransport
open GeneralMultibrot.CanonicalQuadCore (S)
namespace GeneralMultibrot.ActualDLSewnAttachmentPhase
set_option maxHeartbeats 2000000

/-- The phase of an arbitrary actual sewn attachment is exactly
the transported ordinary phase of this original physical ray pair. -/
theorem actual_sewn_lifted_attachment_phase {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {Y K Q T:Set ℂ}(A:FilledEnd Y K)(hQ:IsCompact Q)(hQK:Q⊆K)(hQT:Q⊆T)
    (hTK:T⊆K)(hTG:T⊆filledJuliaSet d c)
    (C₀:RingCoordinates A.V Q)(C:RingCoordinates A.D (A.H ''Q))
    (R₀:ReflectedOrdinaryEnd C₀.theta C₀.P C₀.h)(RC:ReflectedOrdinaryEnd C.theta C.P C.h)
    (J:EndTransport C₀.P C.P A.H C₀.h C.h)
    (D:LiftedAttachment (A.H ''T) (A.H ''Q) (A.D\(A.H ''Q)) C.theta C.P C.h RC)
    (R:RaySector hd c)(hx:R.x∈Q)(hDis:Disjoint Q R.reg)(hClose:closure R.reg∩Q={R.x})
    {z:ℂ}(hz:z∈T\Q)(hzR:z∈R.reg)(hzD:A.H z∈D.sector.B):
    ∃x:ℝ,D.sector.p=A.H R.x∧RC.axisPhase D.mark=RC.axisPhase (J.k x)∧
      Tendsto (C₀.theta∘completedRay hd c R.A R.x) (𝓝[>] 0) (𝓝 (R₀.axisPhase x)):=by
  let P:=connectedComponentIn (T\Q) z
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,R.A)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Al
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,R.B)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Bl
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have hOff:P⊆(cut hd c R.x R.A R.B)ᶜ:=by
    intro w hw h
    have he:w∈T\Q:=connectedComponentIn_subset _ _ hw
    have hwx:w=R.x:=mem_singleton_iff.1 (hLine.2 ▸ (show w∈filledJuliaSet d c∩cut hd c R.x R.A R.B from ⟨hTG he.1,h⟩))
    exact he.2 (hwx.symm ▸ hx)
  have hPR:P⊆R.reg:=by
    rw[show R.reg=connectedComponentIn (cut hd c R.x R.A R.B)ᶜ z from connectedComponentIn_eq hzR]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hz) hOff
  have hImDiff:A.H ''(T\Q)=(A.H ''T)\(A.H ''Q):=Set.image_sdiff A.H.injective _ _
  have hz':A.H z∈(A.H ''T)\(A.H ''Q):=hImDiff ▸ mem_image_of_mem _ hz
  obtain ⟨hPC,hCl⟩:=D.sector.components (A.H z) ⟨hzD,hz'⟩
  have hComp:A.H ''P=connectedComponentIn ((A.H ''T)\(A.H ''Q)) (A.H z):=by
    rw[←hImDiff];exact A.H.image_connectedComponentIn hz
  rw[←hComp,←A.H.image_closure] at hCl
  rw[←hComp] at hPC
  obtain ⟨w,hw,hwe⟩:=hCl
  obtain ⟨v,hv,hve⟩:=D.sector.contact
  have hwQ:w∈Q:=A.H.injective (hwe.trans hve.symm) ▸ hv
  have he:w=R.x:=mem_singleton_iff.1 (hClose ▸ (show w∈closure R.reg∩Q from ⟨closure_mono hPR hw,hwQ⟩))
  have hContact:D.sector.p=A.H R.x:=by rw[←he];exact hwe.symm
  have hClx:R.x∈closure P:=he ▸ hw
  haveI hNe:NeBot (𝓝[P] R.x):=mem_closure_iff_nhdsWithin_neBot.1 hClx
  let Cap:=R.reg∩{z|greenPotential d c z<1}
  have hPcap:P⊆Cap:=by
    intro v hv
    refine ⟨hPR hv,?_⟩
    change greenPotential d c v<1
    rw[greenPotential_zero_of_mem_filled hd (hTG ((connectedComponentIn_subset _ _ hv).1))]
    norm_num
  obtain ⟨r,hr,hLim,hRay,_,_⟩:=actual_outside_sector_ordinary_mark hc hQ (hQT.trans hTG) C₀.exteriorPair R hx hDis hClose
  obtain ⟨x,hx'⟩:=R₀.axisPhase_onto_sphere hr
  have hPhase:Tendsto (C₀.theta∘id) (𝓝[P] R.x) (𝓝 (R₀.axisPhase x)):=by
    rw[hx'];exact hLim.mono_left (nhdsWithin_mono _ hPcap)
  have hJT:Tendsto J.T (𝓝[S C₀.h] (x:ℂ)) (𝓝[S C.h] (J.k x:ℂ)):=
    tendsto_nhdsWithin_iff.2 ⟨J.low _,eventually_mem_nhdsWithin.mono J.m⟩
  have hComm:∀ᶠ z in 𝓝[S C₀.h] (x:ℂ),C.P (J.T z)=A.H (C₀.P z):=eventually_mem_nhdsWithin.mono fun _ hz=>J.c _ hz
  have hApproach:∀ᶠ v in 𝓝[P] R.x,id v∈A.V\Q:=eventually_mem_nhdsWithin.mono fun v hv=>
    ⟨A.KV (hTK ((connectedComponentIn_subset _ _ hv).1)),(connectedComponentIn_subset _ _ hv).2⟩
  have hL:=actual_filtered_mark_return_low_germ C₀.exteriorPair C₀.chart.af (show A.V\Q⊆Qᶜ from fun _ hz=>hz.2)
    R₀ RC hJT hComm hApproach hPhase
  have hHD:Tendsto A.H (𝓝[P] R.x) (𝓝[D.sector.B] D.sector.p):=by
    rw[hContact]
    exact tendsto_nhdsWithin_iff.2 ⟨A.H.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun v hv=>hPC (mem_image_of_mem _ hv)⟩
  have hL':Tendsto (C.theta∘A.H) (𝓝[P] R.x) (𝓝 (RC.axisPhase D.mark)):=D.phaseLimit.comp hHD
  exact ⟨x,hContact,tendsto_nhds_unique hL' hL,by rw[hx'];exact hRay⟩

/-- Distinct true original sector contacts force different actual
ordinary phases of any corresponding sewn attachments. -/
theorem actual_distinct_sewn_attachment_phases {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {Y K Q T:Set ℂ}(A:FilledEnd Y K)(hQ:IsCompact Q)(hQK:Q⊆K)(hQT:Q⊆T)
    (hTK:T⊆K)(hTG:T⊆filledJuliaSet d c)
    (C₀:RingCoordinates A.V Q)(C:RingCoordinates A.D (A.H ''Q))
    (R₀:ReflectedOrdinaryEnd C₀.theta C₀.P C₀.h)(RC:ReflectedOrdinaryEnd C.theta C.P C.h)
    (J:EndTransport C₀.P C.P A.H C₀.h C.h)
    (D E:LiftedAttachment (A.H ''T) (A.H ''Q) (A.D\(A.H ''Q)) C.theta C.P C.h RC)
    (R S:RaySector hd c)(hx:R.x∈Q)(hy:S.x∈Q)(hne:R.x≠S.x)
    (hDis:Disjoint Q R.reg)(hClose:closure R.reg∩Q={R.x})
    (hDis':Disjoint Q S.reg)(hClose':closure S.reg∩Q={S.x})
    {z w:ℂ}(hz:z∈T\Q)(hzR:z∈R.reg)(hzD:A.H z∈D.sector.B)
    (hw:w∈T\Q)(hwS:w∈S.reg)(hwE:A.H w∈E.sector.B):
    RC.axisPhase D.mark≠RC.axisPhase E.mark:=by
  obtain ⟨x,_,hD,hRx⟩:=actual_sewn_lifted_attachment_phase hc A hQ hQK hQT hTK hTG C₀ C R₀ RC J D R hx hDis hClose hz hzR hzD
  obtain ⟨y,_,hE,hSy⟩:=actual_sewn_lifted_attachment_phase hc A hQ hQK hQT hTK hTG C₀ C R₀ RC J E S hy hDis' hClose' hw hwS hwE
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,R.A)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Al
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,S.A)) (𝓝[>] 0) (𝓝 S.x):=by simp only[physicalStrip_eq_angle_ray];exact S.Al
  have hRayOut(U:RaySector hd c)(hL:Tendsto (fun t=>physicalStrip hd c (t,U.A)) (𝓝[>] 0) (𝓝 U.x)):
      ∀t∈Ioc (0:ℝ) 1,completedRay hd c U.A U.x t∈Qᶜ:=by
    intro t ht h
    have he:=greenPotential_zero_of_mem_filled hd (hTG (hQT h))
    rw[completedRay_green hd hc hL t ht.1.le] at he
    exact ht.1.ne' he
  have hDiff:R₀.axisPhase x≠R₀.axisPhase y:=actual_landed_arcs_distinct_direction C₀.exteriorPair
    (completedRay_continuous hd hc hAL) (completedRay_continuous hd hc hBL)
    (hRayOut R hAL) (hRayOut S hBL) (R₀.axisPhase_norm _) (R₀.axisPhase_norm _) hRx hSy
    (by simpa[completedRay,extendLanding] using hne) hQ
  intro h
  rw[hD,hE] at h
  obtain ⟨j,hj⟩:=RC.axisPhase_fibers.1 h
  have hJp:J.k (x+j)=J.k x+j:=by simpa using actual_real_return_integer_period (D:=1) (by simpa using J.kp) x j
  exact hDiff (R₀.axisPhase_fibers.2 ⟨j,J.km.injective (hj.trans hJp.symm)⟩)

end GeneralMultibrot.ActualDLSewnAttachmentPhase
