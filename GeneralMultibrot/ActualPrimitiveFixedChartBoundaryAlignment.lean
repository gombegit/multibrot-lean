/- Align the exact corrected/raw fixed-model limit with the selected
reference on a uniformly chosen positive physical cap. The auxiliary
self-conjugacy is the literal composition of two charts of the SAME
base core, not a marked-access selection. -/
module
public import GeneralMultibrot.CompactFilter
public import GeneralMultibrot.ActualPrimitiveFixedChartBoundaryHybridLimit
public import GeneralMultibrot.ActualPrimitiveUniformFixedMultiplierCap
public import GeneralMultibrot.ActualPrimitiveNormalizedHybridComparisonUnique
public import GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveFixedChartBoundaryHybridLimit
open GeneralMultibrot.ActualPrimitiveUniformFixedMultiplierCap
open GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
open GeneralMultibrot.ActualPrimitiveWeakGreenTrap
open GeneralMultibrot.ActualPrimitiveNormalizedHybridComparisonUnique
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityMRMT GeneralMultibrot.RigidityLocalQC
namespace GeneralMultibrot.ActualPrimitiveFixedChartBoundaryAlignment
set_option maxHeartbeats 4500000

theorem actual_fixed_chart_boundary_uniform_alignment_cap
    {d:ℕ}(hd:2≤d)(X:CopyCorridorRoomChart d hd){Δ ξ:ℝ}(hξ:0<ξ):
    ∃e>0,{z:ℂ|greenPotential d X.a (X.J z)≤e}⊆X.model.W∧
      ∀G:ℂ≃ₜℂ,IsQCGeometric G Δ→G 0=0→G (X.G 0)=X.a→
        G ''fill X.frame=filledJuliaSet d X.a→
        ∀z,greenPotential d X.a (X.J z)≤e→ greenPotential d X.a (G z)<ξ:=by
  have hW:fill X.frame⊆X.model.W:=by
    rw[←X.scaled];exact X.model.core.trans (subset_closure.trans X.model.HW)
  obtain ⟨e,he,hRoom,hAll⟩:=actual_uniform_fixed_multiplier_physical_cap hd
    (F:={X.a}) (isCompact_singleton) (by simpa using X.nonzeroLabel.symm)
    X.model.Wopen hW X.J X.map X.scale hξ (Δ:=Δ)
  exact ⟨e,he,hRoom,fun G hG h0 hm hMap z hz=>hAll X.a (mem_singleton _) G hG h0 hm hMap z hz⟩

theorem actual_fixed_chart_boundary_align_on_cap
    {ι:Type*}{l:Filter ι}[NeBot l]{d:ℕ}(hd:2≤d)
    (X:CopyCorridorRoomChart d hd)
    {F:ι→ℂ→ℂ}{K:ι→Set ℂ}{J:ι→ℂ≃ₜℂ}{β:ι→BeltramiCoeff}
    (hJ:∀j,IsQCAnalytic (J j) (β j))(hJ0:∀j,J j 0=0)
    (hMap:∀j,J j ''K j=filledJuliaSet d X.a)
    (hAE:∀j,∀ᵐ z:ℂ,z∈K j→DifferentiableAt ℂ (J j) z)
    {ξ:ℝ}(hξ:0<ξ)
    (hConj:∀j z,greenPotential d X.a (J j z)<ξ→
      J j (F j z)=criticalIter d X.a (J j z))
    {G:ℂ≃ₜℂ}{γ:BeltramiCoeff}(hG:IsQCAnalytic G γ)(hG0:G 0=0)
    (hGMap:G ''fill X.frame=filledJuliaSet d X.a)
    (hGAE:∀ᵐ z:ℂ,z∈fill X.frame→DifferentiableAt ℂ G z)
    (hGC:∀z∈X.model.W,greenPotential d X.a (G z)<ξ→
      G (X.G z)=criticalIter d X.a (G z))
    (hJoint:∀z:ℂ,Tendsto (fun u:ι × ℂ=>J u.1 u.2) (l×ˢ𝓝 z) (𝓝 (G z)))
    (hInv:∀z:ℂ,Tendsto (fun u:ι × ℂ=>(J u.1).symm u.2) (l×ˢ𝓝 z) (𝓝 (G.symm z)))
    {C:Set ℂ}(hC:IsCompact C)(hCW:C⊆X.model.W)
    (hCG:∀z∈C,greenPotential d X.a (G z)<ξ):
    ∃I:ι→ℂ≃ₜℂ,∃βI:ι→BeltramiCoeff,
      (∀j,IsQCAnalytic (I j) (βI j))∧(∀j,I j 0=0)∧
      (∀j,I j ''K j=filledJuliaSet d X.a)∧
      (∀j,∀ᵐ z:ℂ,z∈K j→DifferentiableAt ℂ (I j) z)∧
      (∀z:ℂ,Tendsto (fun u:ι × ℂ=>I u.1 u.2) (l×ˢ𝓝 z) (𝓝 (X.J z)))∧
      (∀z:ℂ,Tendsto (fun u:ι × ℂ=>(I u.1).symm u.2) (l×ˢ𝓝 z) (𝓝 (X.J.symm z)))∧
      (∀ᶠ j in l,∀z∈C,I j (F j z)=criticalIter d X.a (I j z)):=by
  let O:=X.model.W∩{z:ℂ|greenPotential d X.a (G z)<ξ}
  have hPair:Continuous (fun z:ℂ=>(X.a,G z)):=continuous_const.prodMk G.continuous
  have hGreenCont:Continuous (fun z:ℂ=>greenPotential d X.a (G z)):=(continuous_greenPotential d hd).comp hPair
  have hO:IsOpen O:=X.model.Wopen.inter (isOpen_lt hGreenCont continuous_const)
  have hCoreO:fill X.frame⊆O:=by
    intro z hz
    have hW:fill X.frame⊆X.model.W:=by rw[←X.scaled];exact X.model.core.trans (subset_closure.trans X.model.HW)
    have hZ:greenPotential d X.a (G z)=0:=greenPotential_zero_of_mem_filled hd
      (hGMap ▸ mem_image_of_mem _ hz)
    exact ⟨hW hz,hZ.trans_lt hξ⟩
  have hWO:X.model.W⊆X.O:=subset_closure.trans (X.model.Wmodel.trans X.Nsub)
  let S:ℂ≃ₜℂ:=G.symm.trans X.J
  obtain ⟨γI,hGi,hGiAE⟩:=actual_inverse_hybrid_AE_full_core hG hGMap hGAE
  obtain ⟨γS,hSQC⟩:=qc_comp X.qc hGi
  have hSQC':IsQCAnalytic S γS:=hSQC
  have hS0:S 0=0:=by change X.J (G.symm 0)=0;rw[←hG0,G.symm_apply_apply,X.zero,hG0]
  have hSAE:∀ᵐ z:ℂ,z∈filledJuliaSet d X.a→DifferentiableAt ℂ S z:=by
    rw[←hGMap]
    exact actual_globalized_hybrid_comparison_ae hG X.qc hGAE X.hol
  have hSMap:S ''filledJuliaSet d X.a=filledJuliaSet d X.a:=by
    rw[←hGMap]
    change (X.J∘G.symm) '' (G ''fill X.frame)=_
    simp only[image_image,Function.comp_apply,G.symm_apply_apply]
    exact X.map.trans hGMap.symm
  let Os:=G ''O
  have hSC:∀z∈Os,S (criticalIter d X.a z)=criticalIter d X.a (S z):=by
    rintro _ ⟨z,hz,rfl⟩
    change X.J (G.symm (criticalIter d X.a (G z)))=criticalIter d X.a (X.J (G.symm (G z)))
    rw[←hGC z hz.1 hz.2,G.symm_apply_apply,G.symm_apply_apply,X.conj z (hWO hz.1)]
  let I(j:ι):ℂ≃ₜℂ:=(J j).trans S
  have hIQ(j:ι):∃β':BeltramiCoeff,IsQCAnalytic (I j) β':=qc_comp (f:=S) (g:=J j) hSQC' (hJ j)
  choose βI hIQ using hIQ
  have hI0(j:ι):I j 0=0:=by change S (J j 0)=0;rw[hJ0 j,hS0]
  have hIMap(j:ι):I j ''K j=filledJuliaSet d X.a:=by
    change (S∘(⇑(J j))) ''K j=_
    rw[Set.image_comp,hMap j,hSMap]
  have hIAE(j:ι):∀ᵐ z:ℂ,z∈K j→DifferentiableAt ℂ (I j) z:=by
    filter_upwards[hAE j,GeneralMultibrot.ActualAKLSQCLocalDistortion.actual_qc_ae_pull (hJ j) hSAE] with z hz hw hK
    exact (hw (hMap j ▸ mem_image_of_mem _ hK)).comp z (hz hK)
  have hSG(z:ℂ):S (G z)=X.J z:=by change X.J (G.symm (G z))=X.J z;rw[G.symm_apply_apply]
  have hIS(z:ℂ):G.symm (S.symm z)=X.J.symm z:=by
    apply X.J.injective
    change S (S.symm z)=X.J (X.J.symm z)
    rw[S.apply_symm_apply,X.J.apply_symm_apply]
  have hIJ(z:ℂ):Tendsto (fun u:ι × ℂ=>I u.1 u.2) (l×ˢ𝓝 z) (𝓝 (X.J z)):=by
    have hT:=(S.continuous.tendsto (G z)).comp (hJoint z)
    rw[hSG] at hT
    exact hT
  have hII(z:ℂ):Tendsto (fun u:ι × ℂ=>(I u.1).symm u.2) (l×ˢ𝓝 z) (𝓝 (X.J.symm z)):=by
    have hfst:Tendsto (@Prod.fst ι ℂ) (l×ˢ𝓝 z) l:=tendsto_fst
    have hT:=(hInv (S.symm z)).comp (hfst.prodMk
      ((S.symm.continuous.tendsto z).comp tendsto_snd))
    rw[hIS] at hT
    exact hT
  have hFit:∀ᶠ j in l,∀z∈C,G.symm (J j z)∈O:=by
    apply GeneralMultibrot.eventually_forall_on_compact hC
    intro z hz
    have hT:=(G.symm.continuous.tendsto (G z)).comp (hJoint z)
    have hZ:Tendsto (fun u:ι × ℂ=>G.symm (J u.1 u.2)) (l×ˢ𝓝 z) (𝓝 z):=by
      rw[G.symm_apply_apply] at hT
      exact hT
    exact hZ.eventually_mem (hO.mem_nhds ⟨hCW hz,hCG z hz⟩)
  have hOnCap:∀ᶠ j in l,∀z∈C,I j (F j z)=criticalIter d X.a (I j z):=by
    filter_upwards[hFit] with j hj z hz
    have hGreen:greenPotential d X.a (J j z)<ξ:=by
      have he:(G.symm (J j z))∈O:=hj z hz
      simpa only[O,mem_inter_iff,mem_setOf_eq,G.apply_symm_apply] using he.2
    have hOz:J j z∈Os:=⟨G.symm (J j z),hj z hz,G.apply_symm_apply _⟩
    change S (J j (F j z))=criticalIter d X.a (S (J j z))
    rw[hConj j z hGreen,hSC _ hOz]
  exact ⟨I,βI,hIQ,hI0,hIMap,hIAE,hIJ,hII,hOnCap⟩
end GeneralMultibrot.ActualPrimitiveFixedChartBoundaryAlignment
