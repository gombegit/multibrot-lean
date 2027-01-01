/- An actual topological sector yields the clipped attachment
certificate whenever its boundary meets the ACTUAL selected
compact obstacle at only one old marked contact. The sector may
be the true hybrid inverse of a normalized model ray sector:
we do NOT identify its exterior with original global ray angles.
Retain exact component and contact equality for the reference
paths. -/
module
public import GeneralMultibrot.ActualDLClipAttachment
public import GeneralMultibrot.ActualDLReferenceAttachedLine

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology unitInterval
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.CutTopology
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2200000

/-- Actual clipped topological sector, with exact contact
and connected component. The boundary avoidance is required
only on the true compact obstacle T, not on all global filled
Julia points outside its chosen old phase. -/
theorem actual_clipped_topological_attachment {T K D U:Set ℂ}{x z:ℂ}
    (hT:IsCompact T)(hTc:IsPreconnected T)(hK:IsCompact K)(hKT:K⊆T)
    (hD:IsOpen D)(hDb:IsBounded D)(hDf:IsPreconnected Dᶜ)(hTD:T⊆D)
    (hU:IsOpen U)(hUf:IsPreconnected Uᶜ)(hUunb:¬IsBounded Uᶜ)
    (hx:x∈K)(hDis:Disjoint K U)(hClose:closure U∩K={x})
    (hFront:frontier U∩T⊆{x})(hApp:TauCeti.IsPreconnectedApproachAt U x)
    (hz:z∈T\K)(hzU:z∈U):
    ∃P:PhysicalAttachment T K (D\K),P.B=connectedComponentIn (U∩D) z∧P.p=x∧z∈P.B:=by
  let V:=connectedComponentIn (U∩D) z
  have hUD:IsOpen (U∩D):=hU.inter hD
  have hVo:IsOpen V:=hUD.connectedComponentIn
  have hzV:z∈V:=mem_connectedComponentIn ⟨hzU,hTD hz.1⟩
  have hVsub:V⊆U∩D:=connectedComponentIn_subset _ _
  have hMeet:(Uᶜ∩Dᶜ).Nonempty:=by
    obtain ⟨w,hw,hwo⟩:=not_subset.1 (fun h=>hUunb (hDb.subset h) : ¬Uᶜ⊆D)
    exact ⟨w,hw,hwo⟩
  have hConn:IsConnected (U∩D)ᶜ:=by
    rw [compl_inter]
    obtain ⟨w,hwU,hwD⟩:=hMeet
    exact ⟨⟨w,Or.inl hwU⟩,hUf.union w hwU hwD hDf⟩
  have hVf:IsPreconnected Vᶜ:=by
    have h:=compl_comp_preconn hUD.isClosed_compl hConn z
    simpa only [compl_compl] using h
  have hVbd:IsBounded V:=hDb.subset (hVsub.trans inter_subset_right)
  have hVunb:¬IsBounded Vᶜ:=LittleCycleFullness.unbounded_compl_of_bounded hVbd
  have hVsim:IsSimplyConnected V:=TauCeti.isSimplyConnected_of_filledHull_subset hVo
    ⟨⟨z,hzV⟩,isPreconnected_connectedComponentIn⟩ (TauCeti.filledHull_eq_self hVf hVunb).le
  have hVC:∀y∈V∩(T\K),connectedComponentIn (T\K) y⊆V∧x∈closure (connectedComponentIn (T\K) y):=by
    intro y hy
    let C:=connectedComponentIn (T\K) y
    have hCU:C⊆U:=by
      have hSub:C⊆U∪(closure U)ᶜ:=by
        intro w hw
        by_cases h:w∈U
        · exact Or.inl h
        · refine Or.inr (fun hc=>?_ )
          have hwt:w∈T\K:=connectedComponentIn_subset _ _ hw
          have hFr:w∈frontier U:=by rw [frontier,hU.interior_eq];exact ⟨hc,h⟩
          have he:w=x:=mem_singleton_iff.mp (hFront ⟨hFr,hwt.1⟩)
          exact hwt.2 (he.symm ▸ hx)
      rcases IsPreconnected.subset_or_subset hU isClosed_closure.isOpen_compl
        (disjoint_left.2 (fun w hw hn=>hn (subset_closure hw))) hSub
        (show IsPreconnected C from isPreconnected_connectedComponentIn) with h|h
      · exact h
      · exact False.elim (h (mem_connectedComponentIn hy.2) (subset_closure (hVsub hy.1).1))
    have hCD:C⊆D:=fun w hw=>hTD (connectedComponentIn_subset _ _ hw).1
    have hCV:C⊆V:=by
      rw [show V=connectedComponentIn (U∩D) y from connectedComponentIn_eq hy.1]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hy.2)
        (fun w hw=>⟨hCU hw,hCD hw⟩)
    obtain ⟨p,hpC,hpK⟩:=GeneralMultibrot.ActualDLClipAttachment.actual_compact_component_bumps
      hT hTc hK ⟨x,hx⟩ hKT hy.2
    have hp:p=x:=mem_singleton_iff.1 (hClose ▸ (show p∈closure U∩K from ⟨closure_mono hCU hpC,hpK⟩))
    exact ⟨hCV,hp ▸ hpC⟩
  have hxV:x∈closure V:=closure_mono ((hVC z ⟨hzV,hz⟩).1) ((hVC z ⟨hzV,hz⟩).2)
  have hVapp:TauCeti.IsPreconnectedApproachAt V x:=by
    rw [TauCeti.isPreconnectedApproachAt_def] at hApp ⊢
    intro s hs
    have hDn:D∈𝓝 x:=hD.mem_nhds (hTD (hKT hx))
    obtain ⟨t,ht,hTS,hUt⟩:=hApp (s∩D) (inter_mem hs hDn)
    obtain ⟨w,hwt,hwV⟩:=mem_closure_iff_nhds.1 hxV t ht
    have hEQ:V=connectedComponentIn (U∩D) w:=connectedComponentIn_eq hwV
    have hSub:U∩t⊆V:=hEQ.symm ▸ hUt.subset_connectedComponentIn ⟨(hVsub hwV).1,hwt⟩
      (fun z hz=>⟨hz.1,(hTS hz.2).2⟩)
    have he:V∩t=U∩t:=subset_antisymm (fun z hz=>⟨(hVsub hz.1).1,hz.2⟩)
      (fun z hz=>⟨hSub hz,hz.2⟩)
    exact ⟨t,ht,hTS.trans inter_subset_left,he.symm ▸ hUt⟩
  refine ⟨⟨V,x,hVo,hVsim,hVbd,?_,hx,hxV,?_,hVapp,hVC⟩,rfl,rfl,hzV⟩
  · intro w hw
    exact ⟨(hVsub hw).2,fun hwK=>disjoint_left.1 hDis hwK (hVsub hw).1⟩
  · intro w hw hwK
    exact mem_singleton_iff.1 (hClose ▸ (show w∈closure U∩K from ⟨closure_mono (hVsub.trans inter_subset_left) hw,hwK⟩))

/-- Two actual reference paths in the same topological sector
and cap necessarily lie in the same clipped attachment component.
The target starts at the contact; the new source starts in the
component and both use the same physical divider endpoint. -/
theorem actual_H4_inside_paths_same_clipped_attachment {T K U D:Set ℂ}{x z a:ℂ}
    (B:PhysicalAttachment T K (D\K))
    (hB:B.B=connectedComponentIn (U∩D) z)(hx:B.p=x)
    (Γ:Path x a)(Λ:Path z a)
    (hΓ:∀t:I,0<t→Γ t∈U∩D)(hΛ:∀t:I,Λ t∈U∩D):
    (∀t:I,0<t→Γ t∈B.B)∧(∀t:I,Λ t∈B.B):=by
  have hSource:range Λ⊆B.B:=by
    rw [hB]
    exact (isPreconnected_range Λ.continuous).subset_connectedComponentIn ⟨0,Λ.source⟩
      (by rintro _ ⟨t,rfl⟩;exact hΛ t)
  have ha:a∈B.B:=Λ.target ▸ hSource (mem_range_self (1:I))
  have hTarget:Γ '' Ioc (0:I) 1⊆B.B:=by
    rw [hB,connectedComponentIn_eq (hB ▸ ha)]
    refine (isPreconnected_Ioc.image _ Γ.continuous.continuousOn).subset_connectedComponentIn
      ⟨1,⟨by norm_num,le_rfl⟩,Γ.target⟩ ?_
    rintro _ ⟨t,ht,rfl⟩;exact hΓ t ht.1
  exact ⟨fun t ht=>hTarget ⟨t,⟨ht,t.2.2⟩,rfl⟩,fun t=>hSource (mem_range_self t)⟩

end GeneralMultibrot.ActualDLRealAttachment
