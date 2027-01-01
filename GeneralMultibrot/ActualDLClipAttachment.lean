/-
Genuine physical one-contact sectors clipped to a bounded full
ambient domain. Compact boundary bumping proves the universal
component condition required for actual lifted attachment marks.
-/
module
public import GeneralMultibrot.ActualDLPhysicalAttachmentLabels
public import GeneralMultibrot.ActualSectorSimplyConnected
public import GeneralMultibrot.ActualSectorJordanApproach
public import GeneralMultibrot.ActualDLCompactInverseChain
public import GeneralMultibrot.WholeCopy
@[expose] public section
noncomputable section
open Set Function Filter Topology Metric Complex Bornology
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.LittleCycleFullness
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualSectorSimplyConnected GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualDLCompactInverseChain GeneralMultibrot.CutTopology
namespace GeneralMultibrot.ActualDLClipAttachment
set_option maxHeartbeats 1500000

/-- A genuine component of a relatively open part of a compact
continuum must touch the removed compact subset in its closure. -/
theorem actual_compact_component_bumps {T K:Set ℂ}(hT:IsCompact T)(hTc:IsPreconnected T)
    (hK:IsCompact K)(hKn:K.Nonempty)(hKT:K⊆T){z:ℂ}(hz:z∈T\K):
    (closure (connectedComponentIn (T\K) z)∩K).Nonempty:=by
  let C:=connectedComponentIn (T\K) z
  have hzC:z∈C:=mem_connectedComponentIn hz
  by_contra! h
  have hCC:closure C⊆T:=closure_minimal ((connectedComponentIn_subset _ _).trans diff_subset) hT.isClosed
  have hCl:IsCompact (closure C):=hT.of_isClosed_subset isClosed_closure hCC
  obtain ⟨w,hw,hMin⟩:=hCl.exists_isMinOn ⟨z,subset_closure hzC⟩ (continuous_infDist_pt K).continuousOn
  have hwK:w∉K:=fun hwK=>by
    have he:w∈closure C∩K:=⟨hw,hwK⟩
    rw[show closure C∩K=∅ from h] at he
    exact he
  let m:=infDist w K
  have hm:0<m:=(hK.isClosed.notMem_iff_infDist_pos hKn).1 hwK
  let u:ℂ→ℝ:=fun z=>-infDist z K
  let ρ:ℝ:= -m/2
  have hρ:ρ<0:=by dsimp[ρ];linarith
  have hzle:u z≤ρ:=by
    have he:infDist w K ≤ infDist z K:=hMin (subset_closure hzC)
    dsimp[u,ρ,m] at *;linarith
  let D:=connectedComponentIn {x∈T|u x≤ρ} z
  have hDC:D⊆C:=connectedComponentIn_mono z (show {x∈T|u x≤ρ}⊆T\K from by
    intro x hx;refine ⟨hx.1,?_⟩;intro h';have he:=hx.2;change -infDist x K≤ρ at he;rw[infDist_zero_of_mem h',neg_zero] at he;exact (not_le_of_gt hρ) he)
  have hStrict:∀x∈D,u x≠ρ:=by
    intro x hx he
    have hle:infDist w K ≤ infDist x K:=hMin (subset_closure (hDC hx))
    dsimp[u,ρ,m] at he hm
    linarith
  have hAll:= (WholeCopy.lt_of_component hT hTc ((continuous_infDist_pt K).neg.continuousOn) hz.1 hzle hStrict).1
  obtain ⟨p,hp⟩:=hKn
  have hp' :=hAll p (hKT hp)
  change -infDist p K<ρ at hp'
  rw[infDist_zero_of_mem hp,neg_zero] at hp'
  exact (not_lt_of_ge hρ.le) hp'

/-- Given an actual outside sector with sole contact at the marked
obstacle, its actual clipped component produces the complete
physical attachment condition, not just one sample component. -/
theorem actual_clipped_physical_attachment {d:ℕ}{hd:2≤d}{c x z:ℂ}{A B:ℝ}
    (hc:c∈multibrotSet d)(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c x)(hB:B∈landingAngles d hd c x)
    {T K D:Set ℂ}(hT:IsCompact T)(hTc:IsPreconnected T)(hTG:T⊆filledJuliaSet d c)
    (hK:IsCompact K)(hKT:K⊆T)(hD:IsOpen D)(hDb:Bornology.IsBounded D)(hDf:IsPreconnected Dᶜ)
    (hTD:T⊆D)(hx:x∈K)
    (hDis:Disjoint K (inside hd c x A B))
    (hClose:closure (inside hd c x A B)∩K={x})
    (hz:z∈T\K)(hzU:z∈inside hd c x A B):
    ∃P:PhysicalAttachment T K (D\K),z∈P.B:=by
  let U:=inside hd c x A B
  let V:=connectedComponentIn (U∩D) z
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x):=by simp only[physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 x):=by simp only[physicalStrip_eq_angle_ray];exact hB
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have hUo:IsOpen U:=hLine.1.isOpen_compl.connectedComponentIn
  have hGcon:IsConnected (cut hd c x A B):=by
    have hAc:IsPreconnected (actualClosedRay hd c A x):=isPreconnected_Ici.image _ (completedRay_continuous hd hc hAL).continuousOn
    have hBc:IsPreconnected (actualClosedRay hd c B x):=isPreconnected_Ici.image _ (completedRay_continuous hd hc hBL).continuousOn
    have hxA:x∈actualClosedRay hd c A x:=⟨0,le_rfl,by simp[completedRay,extendLanding]⟩
    have hxB:x∈actualClosedRay hd c B x:=⟨0,le_rfl,by simp[completedRay,extendLanding]⟩
    exact ⟨⟨x,Or.inl hxA⟩,hAc.union x hxA hxB hBc⟩
  have hUf:IsPreconnected Uᶜ:=compl_comp_preconn hLine.1 hGcon _
  have hUDo:IsOpen (U∩D):=hUo.inter hD
  have hVo:IsOpen V:=hUDo.connectedComponentIn
  have hzD:z∈U∩D:=⟨hzU,hTD hz.1⟩
  have hzV:z∈V:=mem_connectedComponentIn hzD
  have hVsub:V⊆U∩D:=connectedComponentIn_subset _ _
  have hMeet:(Uᶜ∩Dᶜ).Nonempty:=by
    have hNot:=actual_completed_ray_unbounded hd hc hAL
    have h':¬actualClosedRay hd c A x⊆D:=fun h=>hNot (hDb.subset h)
    obtain ⟨w,hw,hwo⟩:=not_subset.1 h'
    exact ⟨w,fun huv=>connectedComponentIn_subset _ _ huv (Or.inl hw),hwo⟩
  have hConn:IsConnected (U∩D)ᶜ:=by
    rw[compl_inter]
    obtain ⟨w,hwU,hwD⟩:=hMeet
    exact ⟨⟨w,Or.inl hwU⟩,hUf.union w hwU hwD hDf⟩
  have hVf:IsPreconnected Vᶜ:=by
    have h:=compl_comp_preconn hUDo.isClosed_compl hConn z
    simpa only[compl_compl] using h
  have hVbd:Bornology.IsBounded V:=hDb.subset (hVsub.trans inter_subset_right)
  have hVunb:¬Bornology.IsBounded Vᶜ:=unbounded_compl_of_bounded hVbd
  have hVsim:IsSimplyConnected V:=TauCeti.isSimplyConnected_of_filledHull_subset hVo
    ⟨⟨z,hzV⟩,isPreconnected_connectedComponentIn⟩ (TauCeti.filledHull_eq_self hVf hVunb).le
  have hVC:∀y∈V∩(T\K),connectedComponentIn (T\K) y⊆V∧x∈closure (connectedComponentIn (T\K) y):=by
    intro y hy
    let C:=connectedComponentIn (T\K) y
    have hC0:C⊆(cut hd c x A B)ᶜ:=by
      intro w hw hcut
      have hw':w∈T\K:=connectedComponentIn_subset _ _ hw
      have he:w=x:=mem_singleton_iff.1 (hLine.2 ▸ (show w∈filledJuliaSet d c∩cut hd c x A B from ⟨hTG hw'.1,hcut⟩))
      exact hw'.2 (he.symm ▸ hx)
    have hCU:C⊆U:=by
      have he:U=connectedComponentIn (cut hd c x A B)ᶜ y:=connectedComponentIn_eq (hVsub hy.1).1
      rw[he]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hy.2) hC0
    have hCD:C⊆D:=fun w hw=>hTD (connectedComponentIn_subset _ _ hw).1
    have hCV:C⊆V:=by
      rw[show V=connectedComponentIn (U∩D) y from connectedComponentIn_eq hy.1]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hy.2) (fun w hw=>⟨hCU hw,hCD hw⟩)
    obtain ⟨p,hpC,hpK⟩:=actual_compact_component_bumps hT hTc hK ⟨x,hx⟩ hKT hy.2
    have he:p=x:=mem_singleton_iff.1 (hClose ▸ (show p∈closure U∩K from ⟨closure_mono hCU hpC,hpK⟩))
    exact ⟨hCV,he ▸ hpC⟩
  have hxV:x∈closure V:=closure_mono ((hVC z ⟨hzV,hz⟩).1) ((hVC z ⟨hzV,hz⟩).2)
  have hUapproach:=actual_sector_isPreconnectedApproachAt hd hc hAB hB1 hAL hBL
  have hXadh:TauCeti.IsPreconnectedApproachAt V x:=by
    rw[TauCeti.isPreconnectedApproachAt_def] at hUapproach ⊢
    intro s hs
    have hDn:D∈𝓝 x:=hD.mem_nhds (hTD (hKT hx))
    obtain ⟨t,ht,hTS,hUt⟩:=hUapproach (s∩D) (inter_mem hs hDn)
    obtain ⟨w,hwt,hwV⟩:=mem_closure_iff_nhds.1 hxV t ht
    have hEQ:V=connectedComponentIn (U∩D) w:=connectedComponentIn_eq hwV
    have hSub:U∩t⊆V:=hEQ.symm ▸ hUt.subset_connectedComponentIn ⟨(hVsub hwV).1,hwt⟩ (fun z hz=>⟨hz.1,(hTS hz.2).2⟩)
    have he:V∩t=U∩t:=subset_antisymm (fun z hz=>⟨(hVsub hz.1).1,hz.2⟩) (fun z hz=>⟨hSub hz,hz.2⟩)
    exact ⟨t,ht,hTS.trans inter_subset_left,he.symm ▸ hUt⟩
  refine ⟨⟨V,x,hVo,hVsim,hVbd,?_,hx,hxV,?_,hXadh,hVC⟩,hzV⟩
  · intro w hw
    exact ⟨(hVsub hw).2,fun hwK=>disjoint_left.1 hDis hwK (hVsub hw).1⟩
  · intro w hw hwK
    exact mem_singleton_iff.1 (hClose ▸ (show w∈closure U∩K from ⟨closure_mono (hVsub.trans inter_subset_left) hw,hwK⟩))

end GeneralMultibrot.ActualDLClipAttachment
