/-
The actual attachment sector of an obstacle supplies a single
ordinary mark, and distinct physical contacts have distinct
ordinary marks. Every clipped region selected for the same
physical component has this exact contact and circular phase.
-/
module
public import GeneralMultibrot.ActualDLClipAttachment
public import GeneralMultibrot.ActualDLFreeSideCollar
public import GeneralMultibrot.ActualDLObstacleContacts
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDLClipAttachment GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLObstacleContacts
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.CutTopology
open GeneralMultibrot.ActualCharacteristicPath GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualInverseSectorEveryVertex
open GeneralMultibrot.ExteriorCovering
namespace GeneralMultibrot.ActualDLAttachmentSectorMarks
set_option maxHeartbeats 1500000

/-- Every point outside an attached compact obstacle has an actual
bounded clipped sector, universally accounting for all components
meeting that sector. -/
theorem actual_all_attachment_regions {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {T K D:Set ℂ}(hT:IsCompact T)(hTc:IsPreconnected T)(hTG:T⊆filledJuliaSet d c)
    (hK:IsCompact K)(hKT:K⊆T)(hD:IsOpen D)(hDb:Bornology.IsBounded D)
    (hDf:IsPreconnected Dᶜ)(hTD:T⊆D)(hAtt:Attached hd c K):
    ∀z∈T\K,∃P:PhysicalAttachment T K (D\K),z∈P.B:=by
  intro z hz
  obtain ⟨R,hx,hzR,hDis,hClose⟩:=hAtt z ⟨hTG hz.1,hz.2⟩
  exact actual_clipped_physical_attachment hc R.AB R.B1 R.Al R.Bl hT hTc hTG hK hKT hD hDb hDf hTD hx hDis hClose hz hzR

/-- Both actual external rays of a genuine obstacle-free sector
have the same ordinary circular mark; all points in that sector
of arbitrarily low Green height converge to that mark at its
physical contact. -/
theorem actual_outside_sector_ordinary_mark {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {K:Set ℂ}(hK:IsCompact K)(hKG:K⊆filledJuliaSet d c)
    {φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)(R:RaySector hd c)
    (hx:R.x∈K)(hDis:Disjoint K R.reg)(hClose:closure R.reg∩K={R.x}):
    let B:=R.reg∩{z|greenPotential d c z<1}
    ∃q:ℂ,‖q‖=1∧Tendsto θ (𝓝[B] R.x) (𝓝 q)∧
      Tendsto (θ∘completedRay hd c R.A R.x) (𝓝[>] 0) (𝓝 q)∧
      Tendsto (θ∘completedRay hd c R.B R.x) (𝓝[>] 0) (𝓝 q)∧
      (∀w∈closure (θ ''B),‖w‖=1→w=q):=by
  let Cap:Set ℂ:={z|greenPotential d c z<1}
  let B:=R.reg∩Cap
  have hCapOpen:IsOpen Cap:=isOpen_lt ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const
  have hCapK:filledJuliaSet d c⊆Cap:=by
    intro z hz;change greenPotential d c z<1
    rw[greenPotential_zero_of_mem_filled hd hz];norm_num
  have hCapBound:Bornology.IsBounded Cap:=(isCompact_greenSet hd c (I:=Icc 0 1) isCompact_Icc).isBounded.subset
    (fun z hz=>⟨greenPotential_nonneg d hd c z,(show greenPotential d c z<1 from hz).le⟩)
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,R.A)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Al
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,R.B)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Bl
  have hBK:B⊆Kᶜ:=fun z hz hzK=>disjoint_left.1 hDis hzK hz.1
  have hContact:∀z∈closure B,z∈K→z=R.x:=fun z hz hzK=>mem_singleton_iff.1 (hClose ▸ (show z∈closure R.reg∩K from ⟨closure_mono inter_subset_left hz,hzK⟩))
  have hxCl:R.x∈closure B:=by
    have hh:R.x∈closure R.reg:=pair_landing_in_sector_closure hd hc R.AB R.B1 R.Al R.Bl
    apply _root_.mem_closure_iff.2
    intro U hU hUx
    obtain ⟨z,hz,hz'⟩:=_root_.mem_closure_iff.1 hh (U∩Cap) (hU.inter hCapOpen) ⟨hUx,hCapK (hKG hx)⟩
    exact ⟨z,hz.1,⟨hz',hz.2⟩⟩
  have hApproach:TauCeti.IsPreconnectedApproachAt B R.x:=by
    have hh:=actual_sector_isPreconnectedApproachAt hd hc R.AB R.B1 hAL hBL
    rw[TauCeti.isPreconnectedApproachAt_def] at hh ⊢
    intro s hs
    have hCapN:Cap∈𝓝 R.x:=hCapOpen.mem_nhds (hCapK (hKG hx))
    obtain ⟨u,hu,hus,huPre⟩:=hh _ (inter_mem hs hCapN)
    refine ⟨u,hu,hus.trans inter_subset_left,?_⟩
    have he:B∩u=R.reg∩u:=by
      ext z;constructor
      · rintro ⟨hz,hu'⟩;exact ⟨hz.1,hu'⟩
      · rintro ⟨hz,hu'⟩;exact ⟨⟨hz,(hus hu').2⟩,hu'⟩
    rw[he];exact huPre
  obtain ⟨q,hq,hLim,hAll⟩:=actual_bounded_sector_one_circular_attachment E hK hx
    (hCapBound.subset inter_subset_right) hBK hxCl hContact hApproach
  have hRayOut(s:ℝ)(hs:Tendsto (fun t=>physicalStrip hd c (t,s)) (𝓝[>] 0) (𝓝 R.x)):
      ∀t∈Ioc (0:ℝ) 1,completedRay hd c s R.x t∈Kᶜ:=by
    intro t ht h
    have he:=greenPotential_zero_of_mem_filled hd (hKG h)
    rw[completedRay_green hd hc hs t ht.1.le] at he
    exact ht.1.ne' he
  have hBound:∀t∈Ioo (0:ℝ) 1,physicalStrip hd c (t,R.A)∈closure B∧physicalStrip hd c (t,R.B)∈closure B:=by
    intro t ht
    exact ⟨(actual_raw_sector_boundary_closure hd hc R.AB R.B1 one_pos hAL hBL).2.1 t ht,
      (actual_raw_sector_boundary_closure hd hc R.AB R.B1 one_pos hAL hBL).2.2 t ht⟩
  have hRay(s:ℝ)(hs:Tendsto (fun t=>physicalStrip hd c (t,s)) (𝓝[>] 0) (𝓝 R.x))
      (hB:∀t∈Ioo (0:ℝ) 1,physicalStrip hd c (t,s)∈closure B):
      Tendsto (θ∘completedRay hd c s R.x) (𝓝[>] 0) (𝓝 q):=by
    obtain ⟨v,hv,hl,_⟩:=actual_landed_arc_direction E hK (completedRay_continuous hd hc hs)
      (by simpa[completedRay,extendLanding] using hx) (hRayOut s hs)
    have hEv:∀ᶠ t in 𝓝[>] (0:ℝ), (θ∘completedRay hd c s R.x) t∈closure (θ ''B):=by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num:0<(1:ℝ))] with t ht
      have hOut:=hRayOut s hs t ⟨ht.1,ht.2.le⟩
      have htB:completedRay hd c s R.x t∈closure B:=by
        rw[completedRay,extendLanding,if_pos ht.1]
        exact hB t ht
      exact mem_closure_image (E.theta_diff.continuousOn.continuousAt (hK.isClosed.isOpen_compl.mem_nhds hOut)) htB
    have he:v=q:=hAll _ (isClosed_closure.mem_of_tendsto hl hEv) hv
    rwa[←he]
  exact ⟨q,hq,hLim,hRay _ hAL (fun t ht=>(hBound t ht).1),hRay _ hBL (fun t ht=>(hBound t ht).2),hAll⟩

/-- The real attachment of any continued lift over an actual
obstacle component has the same physical vertex and the same
ordinary phase as its genuine outside sector. This identifies
the vertex without assuming that the clipped selections coincide. -/
theorem actual_lifted_contact_of_ray_sector {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {T K D:Set ℂ}(hTG:T⊆filledJuliaSet d c)
    (hK:IsCompact K)(hKG:K⊆filledJuliaSet d c)
    {φ θ P:ℂ→ℂ}{h:ℝ}(E:ExteriorPair K φ θ)(R₀:ReflectedOrdinaryEnd θ P h)
    (A:LiftedAttachment T K (D\K) θ P h R₀)(R:RaySector hd c)
    (hx:R.x∈K)(hDis:Disjoint K R.reg)(hClose:closure R.reg∩K={R.x})
    {z:ℂ}(hz:z∈T\K)(hzR:z∈R.reg)(hzA:z∈A.sector.B):
    A.sector.p=R.x∧Tendsto (θ∘completedRay hd c R.A R.x) (𝓝[>] 0) (𝓝 (R₀.axisPhase A.mark))∧
      Tendsto (θ∘completedRay hd c R.B R.x) (𝓝[>] 0) (𝓝 (R₀.axisPhase A.mark)):=by
  let C:=connectedComponentIn (T\K) z
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,R.A)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Al
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,R.B)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Bl
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have hOff:C⊆(cut hd c R.x R.A R.B)ᶜ:=by
    intro w hw h
    have he:w∈T\K:=connectedComponentIn_subset _ _ hw
    have hwx:w=R.x:=mem_singleton_iff.1 (hLine.2 ▸ (show w∈filledJuliaSet d c∩cut hd c R.x R.A R.B from ⟨hTG he.1,h⟩))
    exact he.2 (hwx.symm ▸ hx)
  have hCR:C⊆R.reg:=by
    rw[show R.reg=connectedComponentIn (cut hd c R.x R.A R.B)ᶜ z from connectedComponentIn_eq hzR]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hz) hOff
  obtain ⟨hCA,hpC⟩:=A.sector.components z ⟨hzA,hz⟩
  have he:A.sector.p=R.x:=mem_singleton_iff.1 (hClose ▸ (show A.sector.p∈closure R.reg∩K from ⟨closure_mono hCR hpC,A.sector.contact⟩))
  let B:=R.reg∩{z|greenPotential d c z<1}
  have hCB:C⊆B:=by
    intro w hw
    refine ⟨hCR hw,?_⟩
    change greenPotential d c w<1
    rw[greenPotential_zero_of_mem_filled hd (hTG ((connectedComponentIn_subset _ _ hw).1))]
    norm_num
  obtain ⟨q,hq,hL,hR1,hR2,_⟩:=actual_outside_sector_ordinary_mark hc hK hKG E R hx hDis hClose
  haveI hNb:NeBot (𝓝[C] A.sector.p):=mem_closure_iff_nhdsWithin_neBot.1 hpC
  have h1:=A.phaseLimit.mono_left (nhdsWithin_mono _ hCA)
  have h2:Tendsto θ (𝓝[C] A.sector.p) (𝓝 q):=by rw[he];exact hL.mono_left (nhdsWithin_mono _ hCB)
  have hEq:=tendsto_nhds_unique h1 h2
  exact ⟨he,hEq.symm ▸ hR1,hEq.symm ▸ hR2⟩

/-- Distinct physical contacts of two actual attached sectors
force distinct real lift marks, even when their deck choices are
unrelated. -/
theorem actual_distinct_attachment_sector_mark {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {T K D:Set ℂ}(hTG:T⊆filledJuliaSet d c)
    (hK:IsCompact K)(hKG:K⊆filledJuliaSet d c)
    {φ θ P:ℂ→ℂ}{h:ℝ}(E:ExteriorPair K φ θ)(R₀:ReflectedOrdinaryEnd θ P h)
    (A A':LiftedAttachment T K (D\K) θ P h R₀)(R S:RaySector hd c)
    (hx:R.x∈K)(hy:S.x∈K)(hne:R.x≠S.x)
    (hDis:Disjoint K R.reg)(hClose:closure R.reg∩K={R.x})
    (hDis':Disjoint K S.reg)(hClose':closure S.reg∩K={S.x})
    {z w:ℂ}(hz:z∈T\K)(hzR:z∈R.reg)(hzA:z∈A.sector.B)
    (hw:w∈T\K)(hwS:w∈S.reg)(hwA:w∈A'.sector.B):
    R₀.axisPhase A.mark≠R₀.axisPhase A'.mark:=by
  have hA:=actual_lifted_contact_of_ray_sector hc hTG hK hKG E R₀ A R hx hDis hClose hz hzR hzA
  have hB:=actual_lifted_contact_of_ray_sector hc hTG hK hKG E R₀ A' S hy hDis' hClose' hw hwS hwA
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,R.A)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Al
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,S.A)) (𝓝[>] 0) (𝓝 S.x):=by simp only[physicalStrip_eq_angle_ray];exact S.Al
  have hRayOut(U:RaySector hd c)(hL:Tendsto (fun t=>physicalStrip hd c (t,U.A)) (𝓝[>] 0) (𝓝 U.x)):
      ∀t∈Ioc (0:ℝ) 1,completedRay hd c U.A U.x t∈Kᶜ:=by
    intro t ht h
    have he:=greenPotential_zero_of_mem_filled hd (hKG h)
    rw[completedRay_green hd hc hL t ht.1.le] at he
    exact ht.1.ne' he
  exact actual_landed_arcs_distinct_direction E (completedRay_continuous hd hc hAL) (completedRay_continuous hd hc hBL)
    (hRayOut R hAL) (hRayOut S hBL) (R₀.axisPhase_norm _) (R₀.axisPhase_norm _) hA.2.1 hB.2.1
    (by simpa[completedRay,extendLanding] using hne) hK

end GeneralMultibrot.ActualDLAttachmentSectorMarks
