/- On a constant-label subsequence of the finite actual multiplier
fiber, uniform QC charts can be aligned to the prescribed base
hybrid chart without any canonical marking assumption. Positive
Green room gives the strict original source limit; the same filled
core is identified by actual framed core uniqueness. Postcomposition
with one fixed genuine a-to-y hybrid comparison retains a common
open collar and produces joint convergence to the prescribed H. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingAnchorsQCUltrafilter
public import GeneralMultibrot.ActualPrimitiveCorridorFrameLimitExactCore
public import GeneralMultibrot.ActualPrimitiveAnyPeriodHybridLimit
public import GeneralMultibrot.ActualPrimitiveNormalizedHybridComparisonUnique
public import GeneralMultibrot.ActualPrimitiveWeakGreenTrap
public import GeneralMultibrot.ActualPrimitiveSmallQCCompactness
public import GeneralMultibrot.ActualPrimitiveFiniteMultiplierHybridSamples
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveMovingAnchorsQCUltrafilter
open GeneralMultibrot.ActualPrimitiveCorridorFrameLimitExactCore GeneralMultibrot.ActualPrimitiveAnyPeriodHybridLimit
open GeneralMultibrot.ActualPrimitiveNormalizedHybridComparisonUnique GeneralMultibrot.ActualPrimitiveWeakGreenTrap
open GeneralMultibrot.ActualPrimitiveSmallQCCompactness GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityMRMT GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualUniformGRTubingQC (geom_of_analytic)
namespace GeneralMultibrot.ActualPrimitiveFixedMultiplierLimitOnCapHybrid
set_option autoImplicit false
set_option maxHeartbeats 5500000

theorem actual_fixed_multiplier_limit_aligns_base_hybrid_on_cap_hybrid
    {ι:Type*}(l:Ultrafilter ι){d p:ℕ}(hd:2≤d)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)
    {q₀:Tan d X}(q:ι→Tan d X)(hq:Tendsto q l (𝓝 q₀))
    (L:Frame d (fn q₀))(hUX:closure L.U⊆X)
    (hCrit0:fn q₀ 0≠0)
    {a y w:ℂ}(ha:a∈multibrotSet d)(ha0:a≠0)(hy:y∈multibrotSet d)
    (hPer:PeriodicPointOfPeriod d a w p)(hAtt:‖cycleMultiplier d a w p‖<1)
    (K:∀j,Frame d (fn (q j)))(hKU:∀j,(K j).U⊆L.U)
    {J:ι→ℂ≃ₜℂ}{β:ι→BeltramiCoeff}{Δ:ℝ}(hΔ:1≤Δ)
    (hJ:∀j,IsQCAnalytic (J j) (β j))(hJK:∀j,(β j).K≤Δ)(hJ0:∀j,J j 0=0)
    (hMap:∀j,J j ''fill (K j)=filledJuliaSet d a)
    (hAE:∀j,∀ᵐ z:ℂ,z∈fill (K j)→DifferentiableAt ℂ (J j) z)
    {ξ:ℝ}(hξ:0<ξ)
    (hConj:∀j z,greenPotential d a (J j z)<ξ→z∈(K j).U∧
      J j (fn (q j) z)=criticalIter d a (J j z))
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hHM:H ''fill L=filledJuliaSet d y)
    {N:Set ℂ}(hN:IsOpen N)(hKN:fill L⊆N)
    (hHConj:∀z∈N,H (fn q₀ z)=criticalIter d y (H z))
    (hHAE:∀ᵐ z:ℂ,z∈fill L→DifferentiableAt ℂ H z)
    {C:Set ℂ}(hC:IsCompact C)(hCN:C⊆N)
    (hAllRoom:∀G:ℂ≃ₜℂ,∀γ:BeltramiCoeff,IsQCGeometric G Δ→IsQCAnalytic G γ→
      G 0=0→G (fn q₀ 0)=a→G ''fill L=filledJuliaSet d a→
      (∀ᵐ z:ℂ,z∈fill L→DifferentiableAt ℂ G z)→
      (∀z,greenPotential d a (G z)<ξ→G (fn q₀ z)=criticalIter d a (G z))→
      ∀z∈C,greenPotential d a (G z)<ξ):
    ∃S:ℂ≃ₜℂ,∃γ:ι→BeltramiCoeff,∃τ>0,
      let I(j:ι):ℂ≃ₜℂ:=(J j).trans S
      (∀j,IsQCAnalytic (I j) (γ j))∧(∀j,I j 0=0)∧
      (∀j,I j ''fill (K j)=filledJuliaSet d y)∧
      (∀j,∀ᵐ z:ℂ,z∈fill (K j)→DifferentiableAt ℂ (I j) z)∧
      (∀j z,greenPotential d y (I j z)<τ→z∈(K j).U∧
        I j (fn (q j) z)=criticalIter d y (I j z))∧
      (∀z:ℂ,Tendsto (fun u:ι × ℂ=>I u.1 u.2) (l×ˢ𝓝 z) (𝓝 (H z)))∧
      (∀z:ℂ,Tendsto (fun u:ι × ℂ=>(I u.1).symm u.2) (l×ˢ𝓝 z) (𝓝 (H.symm z)))∧
      (∀ᶠ j in l,∀z∈C,z∈(K j).U∧I j (fn (q j) z)=criticalIter d y (I j z)):=by
  have hVal(z:ℂ)(hz:z∈X):Tendsto (fun j=>fn (q j) z) l (𝓝 (fn q₀ z)):=by
    refine Metric.tendsto_nhds.2 fun ε hε=>?_
    filter_upwards[Metric.tendsto_nhds.1 hq ε hε] with j hj
    rw[dist_eq_norm] at hj ⊢
    exact (fn_sub_le (q j) q₀ (subset_closure hz)).trans_lt hj
  have hMark(j:ι):J j (fn (q j) 0)=a:=by
    have ht:greenPotential d a (J j 0)<ξ:=by rw[hJ0 j,greenPotential_zero_of_mem hd ha];exact hξ
    simpa[hJ0 j,criticalIter,zero_pow (by omega:d≠0)] using (hConj j 0 ht).2
  have hNon(j:ι):fn (q j) 0≠0:=by
    intro he
    exact ha0 (by rw[←hMark j,he,hJ0 j])
  have hGeom(j:ι):IsQCGeometric (J j) Δ:=actual_geom_QC_mono (geom_of_analytic (hJ j)) (hJK j)
  obtain ⟨G,hG,hG0,hGM,hJoint,hInv⟩:=actual_moving_anchors_QC_ultrafilter l hGeom hJ0
    (fun j=>fn (q j) 0) (fun _=>a) hNon (fun _=>ha0) hMark hCrit0 ha0 (hVal 0 hX0) tendsto_const_nhds
  obtain ⟨γG,hGNorm,hGQC⟩:=isQCAnalytic_of_isQCGeometric hΔ hG
  let O₀:Set ℂ:={z:ℂ|greenPotential d a (G z)<ξ}
  have hGO:IsOpen O₀:=isOpen_lt ((continuous_greenPotential d hd).comp
      (continuous_const.prodMk G.continuous)) continuous_const
  have hGroom(z:ℂ)(hz:z∈O₀):∀ᶠ j in l,greenPotential d a (J j z)<ξ:=by
    have hZ:Tendsto (fun j=>J j z) l (𝓝 (G z)):=(hJoint z).comp (tendsto_id.prodMk tendsto_const_nhds)
    have hGr:=((continuous_greenPotential d hd).tendsto (a,G z)).comp
      (tendsto_const_nhds.prodMk_nhds hZ)
    exact hGr.eventually (Iio_mem_nhds hz)
  have hO₀U:O₀⊆L.U:=by
    intro z hz
    obtain ⟨j,hj⟩:=(hGroom z hz).exists
    exact hKU j (hConj j z hj).1
  have hGC(z:ℂ)(hz:z∈O₀):G (fn q₀ z)=criticalIter d a (G z):=by
    have hZX:z∈X:=hUX (subset_closure (hO₀U hz))
    have hL:Tendsto (fun j=> J j (fn (q j) z)) l (𝓝 (G (fn q₀ z))):=
      (hJoint (fn q₀ z)).comp (tendsto_id.prodMk (hVal z hZX))
    have hR:Tendsto (fun j=>criticalIter d a (J j z)) l (𝓝 (criticalIter d a (G z))):=
      ((show Continuous (criticalIter d a) by unfold criticalIter;fun_prop).tendsto (G z)).comp
        ((hJoint z).comp (tendsto_id.prodMk tendsto_const_nhds))
    exact tendsto_nhds_unique hL (hR.congr' ((hGroom z hz).mono (fun j hj=>(hConj j z hj).2.symm)))
  let Kg:=G.symm ''filledJuliaSet d a
  have hKgO:Kg⊆O₀:=by
    rintro _ ⟨z,hz,rfl⟩
    change greenPotential d a (G (G.symm z))<ξ
    rw[G.apply_symm_apply,greenPotential_zero_of_mem_filled hd hz]
    exact hξ
  have hGMap:G ''Kg=filledJuliaSet d a:=by
    dsimp[Kg];rw[image_image];simp
  have hSame:fill L=Kg:=actual_corridor_frame_core_from_limit hd L ha hG0 hG0
    (hKgO.trans hO₀U) hGMap (fun z hz=>hGC z (hKgO hz))
  have hGAE:∀ᵐ z:ℂ,z∈Kg→DifferentiableAt ℂ G z:=
    actual_any_period_hybrid_limit hd (tendsto_const_nhds (x:=a)) hPer hAtt hJ hGQC hMap hAE hInv
  have hGAE':∀ᵐ z:ℂ,z∈fill L→DifferentiableAt ℂ G z:=hSame.symm ▸ hGAE
  have hGMap':G ''fill L=filledJuliaSet d a:=hSame.symm ▸ hGMap
  let S:ℂ≃ₜℂ:=G.symm.trans H
  have hGE:hGQC.1.1.homeomorph (⇑G)=G:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨γGi,hGi⟩:=hGQC.inverse_isQCAnalytic
  rw[hGE] at hGi
  obtain ⟨γS,hSQC⟩:=qc_comp hH hGi
  have hSQC':IsQCAnalytic S γS:=hSQC
  have hS0:S 0=0:=by change H (G.symm 0)=0;rw[←hG0,G.symm_apply_apply,hH0,hG0]
  have hSAE:∀ᵐ z:ℂ,z∈filledJuliaSet d a→DifferentiableAt ℂ S z:=by
    rw[←hGMap']
    exact actual_globalized_hybrid_comparison_ae hGQC hH hGAE' hHAE
  let Os:=G ''(O₀∩N)
  have hOs:IsOpen Os:=G.isOpenMap _ (hGO.inter hN)
  have hKaOs:filledJuliaSet d a⊆Os:=by
    rw[←hGMap']
    exact image_mono (subset_inter (hSame.symm ▸ hKgO) hKN)
  have hSC:∀z∈Os,S (criticalIter d a z)=criticalIter d y (S z):=by
    rintro _ ⟨z,hz,rfl⟩
    change H (G.symm (criticalIter d a (G z)))=criticalIter d y (H (G.symm (G z)))
    rw[←hGC z hz.1,G.symm_apply_apply,G.symm_apply_apply,hHConj z hz.2]
  have hSMap:S ''filledJuliaSet d a=filledJuliaSet d y:=by
    rw[←hGMap']
    change (H∘G.symm) '' (G ''fill L)=_
    simpa only[image_image,Function.comp_apply,G.symm_apply_apply] using hHM
  have hRefl:(Homeomorph.refl ℂ) ''filledJuliaSet d y=filledJuliaSet d y:=by simp
  obtain ⟨τ,hτ,hSroom⟩:=actual_green_small_closed_cap hd (Homeomorph.refl ℂ) hRefl
    (S.isOpenMap _ hOs) (hSMap ▸ image_mono hKaOs)
  let I(j:ι):ℂ≃ₜℂ:=(J j).trans S
  have hIQ(j:ι):∃γ:BeltramiCoeff,IsQCAnalytic (I j) γ:=qc_comp (f:=S) (g:=J j) hSQC' (hJ j)
  choose γ hIQ using hIQ
  have hI0(j:ι):I j 0=0:=by change S (J j 0)=0;rw[hJ0 j,hS0]
  have hIMap(j:ι):I j ''fill (K j)=filledJuliaSet d y:=by
    change (S∘(⇑(J j))) ''fill (K j)=_
    rw[Set.image_comp,hMap j,hSMap]
  have hIAE(j:ι):∀ᵐ z:ℂ,z∈fill (K j)→DifferentiableAt ℂ (I j) z:=by
    filter_upwards[hAE j,actual_qc_ae_pull (hJ j) hSAE] with z hz hw hK
    exact (hw (hMap j ▸ mem_image_of_mem _ hK)).comp z (hz hK)
  have hIC(j:ι)(z:ℂ)(hz:greenPotential d y (I j z)<τ):
      z∈(K j).U∧I j (fn (q j) z)=criticalIter d y (I j z):=by
    have hRoom:S (J j z)∈S ''Os:=hSroom hz.le
    obtain ⟨w,hw,he⟩:=hRoom
    have hzOs:J j z∈Os:=S.injective he ▸ hw
    have hSCz := hSC _ hzOs
    obtain ⟨t,ht,he'⟩:=hzOs
    have hGz:greenPotential d a (J j z)<ξ:=he' ▸ ht.1
    obtain ⟨hU,hC⟩:=hConj j z hGz
    refine ⟨hU,?_⟩
    change S (J j (fn (q j) z))=criticalIter d y (S (J j z))
    rw[hC,hSCz]
  have hSG(z:ℂ):S (G z)=H z:=by change H (G.symm (G z))=H z;rw[G.symm_apply_apply]
  have hIS(z:ℂ):G.symm (S.symm z)=H.symm z:=by
    exact G.symm_apply_apply _
  have hIJ(z:ℂ):Tendsto (fun u:ι × ℂ=>I u.1 u.2) (l×ˢ𝓝 z) (𝓝 (H z)):=by
    have hT:=(S.continuous.tendsto (G z)).comp (hJoint z)
    rw [hSG] at hT
    exact hT
  have hII(z:ℂ):Tendsto (fun u:ι × ℂ=>(I u.1).symm u.2) (l×ˢ𝓝 z) (𝓝 (H.symm z)):=by
    have hArg : Tendsto (fun u : ι × ℂ => (u.1, S.symm u.2)) (l ×ˢ 𝓝 z) (l ×ˢ 𝓝 (S.symm z)) :=
      tendsto_fst.prodMk ((S.symm.continuous.tendsto z).comp tendsto_snd)
    have hT:=(hInv (S.symm z)).comp hArg
    rw [hIS] at hT
    exact hT
  have hCO:C⊆O₀∩N:=by
    intro z hz
    exact ⟨hAllRoom G γG hG hGQC hG0 hGM hGMap' hGAE' hGC z hz,hCN hz⟩
  have hFit:∀ᶠ j in l,∀z∈C,G.symm (J j z)∈O₀∩N:=by
    suffices hall : ∀ᶠ u : ι × ℂ in ((l:Filter ι) ×ˢ 𝓝ˢ C), G.symm (J u.1 u.2)∈O₀∩N from
      hall.curry.mono fun j hj => fun w hw => hj.self_of_nhdsSet w hw
    rw [hC.prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]
    intro z hz
    have ht:=(G.symm.continuous.tendsto (G z)).comp (hJoint z)
    have hZ:Tendsto (fun u:ι × ℂ=>G.symm (J u.1 u.2)) (l×ˢ𝓝 z) (𝓝 z):=by
      simpa only[G.symm_apply_apply] using! ht
    exact hZ.eventually_mem ((hGO.inter hN).mem_nhds (hCO hz))
  have hOnCap:∀ᶠ j in l,∀z∈C,z∈(K j).U∧I j (fn (q j) z)=criticalIter d y (I j z):=by
    filter_upwards[hFit] with j hj z hz
    have hjOs:J j z∈Os:=⟨G.symm (J j z),hj z hz,G.apply_symm_apply _⟩
    have hGz:greenPotential d a (J j z)<ξ:=by
      have he:(G.symm (J j z))∈O₀:=(hj z hz).1
      change greenPotential d a (G (G.symm (J j z)))<ξ at he
      simpa only[G.apply_symm_apply] using he
    obtain ⟨hU,hCj⟩:=hConj j z hGz
    refine ⟨hU,?_⟩
    change S (J j (fn (q j) z))=criticalIter d y (S (J j z))
    rw[hCj,hSC _ hjOs]
  exact ⟨S,γ,τ,hτ,hIQ,hI0,hIMap,hIAE,hIC,hIJ,hII,hOnCap⟩
end GeneralMultibrot.ActualPrimitiveFixedMultiplierLimitOnCapHybrid
