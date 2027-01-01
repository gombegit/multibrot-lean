/- Glue a round exterior QC comparison to literal identity on
an actual open cap around a compact filled set. The exterior
coordinates are conformal; the global QC bound is unchanged.
No removability or boundary extension of the conformal maps.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualAKLSLocalQCGlobal
public import GeneralMultibrot.ActualAKLSDiskLocalQCSandwich
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains hiding dz
open GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.ActualAKLSLocalQCGlobal
open GeneralMultibrot.ActualAKLSDiskLocalQCSandwich GeneralMultibrot.ActualAKLSQCLocalDistortion
namespace GeneralMultibrot.ActualPrimitiveExteriorFilledQCTransport
set_option maxHeartbeats 6000000

theorem actual_exterior_filled_QC_transport {K U V:Set ℂ}(hK:IsClosed K)(hU:U=Kᶜ)
    (hV:IsOpen V){φ χ:ℂ→ℂ}
    (hφ:DifferentiableOn ℂ φ U)(hχ:DifferentiableOn ℂ χ V)
    (hφm:MapsTo φ U V)(hχm:MapsTo χ V U)
    (hL:∀z∈U,χ (φ z)=z)(hR:∀w∈V,φ (χ w)=w)
    {G:ℂ≃ₜℂ}{β:BeltramiCoeff}(hG:IsQCAnalytic G β)(hGV:G ''V=V)
    {C:Set ℂ}(hC:IsOpen C)(hKC:K⊆C)
    (hInner:∀z∈C∩U,G (φ z)=φ z):
    ∃B:ℂ≃ₜℂ,∃γ:BeltramiCoeff,IsQCAnalytic B γ∧γ.K≤β.K∧
      EqOn B id C∧(∀z∈U,B z=χ (G (φ z)))∧B '' U=U∧
      (∀z∈U,φ (B z)=G (φ z)):=by
  classical
  have hUo:IsOpen U:=hU.symm ▸ hK.isOpen_compl
  have hφi:InjOn φ U:=fun x hx y hy he=>(hL x hx).symm.trans ((congrArg χ he).trans (hL y hy))
  have hχi:InjOn χ V:=fun x hx y hy he=>(hR x hx).symm.trans ((congrArg φ he).trans (hR y hy))
  have hGm:MapsTo G V V:=fun w hw=>hGV ▸ mem_image_of_mem G hw
  have hGIm:MapsTo G.symm V V:=by
    intro w hw
    obtain ⟨z,hz,he⟩:=hGV.symm ▸ hw
    simpa[←he] using hz
  let B (z:ℂ):ℂ:=if z∈U then χ (G (φ z)) else z
  let Bi (z:ℂ):ℂ:=if z∈U then χ (G.symm (φ z)) else z
  have hBI:∀z∈C,B z=z:=by
    intro z hz
    by_cases h:z∈U
    · simp[B,h,hInner z ⟨hz,h⟩,hL z h]
    · simp[B,h]
  have hBI':∀z∈C,Bi z=z:=by
    intro z hz
    by_cases h:z∈U
    · have he:G.symm (φ z)=φ z:=by
        simpa only [hInner z ⟨hz,h⟩] using G.symm_apply_apply (φ z)
      simp[Bi,h,he,hL z h]
    · simp[Bi,h]
  have hBm:MapsTo B U U:=fun z hz=>by simpa[B,hz] using hχm (hGm (hφm hz))
  have hBim:MapsTo Bi U U:=fun z hz=>by simpa[Bi,hz] using hχm (hGIm (hφm hz))
  have hBC:Continuous B:=by
    rw[continuous_iff_continuousAt]
    intro z
    by_cases hz:z∈U
    · have he:B=ᶠ[𝓝 z](χ∘G∘φ):=Filter.eventually_of_mem (hUo.mem_nhds hz) (fun w hw=>ite_eq_left hw)
      have hc:ContinuousAt (χ∘G∘φ) z:=
        (hχ.continuousOn.continuousAt (hV.mem_nhds (hGm (hφm hz)))).comp_of_eq
          (G.continuous.continuousAt.comp (hφ.continuousOn.continuousAt (hUo.mem_nhds hz))) rfl
      exact hc.congr_of_eventuallyEq he
    · have hzk:z∈K:=by rwa[hU,mem_compl_iff,not_not] at hz
      exact continuousAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hC.mem_nhds (hKC hzk)) hBI)
  have hBiC:Continuous Bi:=by
    rw[continuous_iff_continuousAt]
    intro z
    by_cases hz:z∈U
    · have he:Bi=ᶠ[𝓝 z](χ∘G.symm∘φ):=Filter.eventually_of_mem (hUo.mem_nhds hz) (fun w hw=>ite_eq_left hw)
      have hc:ContinuousAt (χ∘G.symm∘φ) z:=
        (hχ.continuousOn.continuousAt (hV.mem_nhds (hGIm (hφm hz)))).comp_of_eq
          (G.symm.continuous.continuousAt.comp (hφ.continuousOn.continuousAt (hUo.mem_nhds hz))) rfl
      exact hc.congr_of_eventuallyEq he
    · have hzk:z∈K:=by rwa[hU,mem_compl_iff,not_not] at hz
      exact continuousAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hC.mem_nhds (hKC hzk)) hBI')
  have hBleft:∀z,Bi (B z)=z:=by
    intro z
    by_cases hz:z∈U
    · rw[show Bi (B z)=χ (G.symm (φ (B z))) from ite_eq_left (hBm hz),
        show B z=χ (G (φ z)) from ite_eq_left hz,hR _ (hGm (hφm hz)),G.symm_apply_apply,hL _ hz]
    · simp[B,Bi,hz]
  have hBright:∀z,B (Bi z)=z:=by
    intro z
    by_cases hz:z∈U
    · rw[show B (Bi z)=χ (G (φ (Bi z))) from ite_eq_left (hBim hz),
        show Bi z=χ (G.symm (φ z)) from ite_eq_left hz,hR _ (hGIm (hφm hz)),G.apply_symm_apply,hL _ hz]
    · simp[B,Bi,hz]
  let BH : ℂ ≃ₜ ℂ := ⟨⟨B, Bi, hBleft, hBright⟩, hBC, hBiC⟩
  have hBimage:BH '' U=U:=by
    apply subset_antisymm
    · exact image_subset_iff.2 hBm
    · intro z hz;exact ⟨Bi z,hBim hz,hBright z⟩
  let D:ℝ:=β.K
  have hD:1≤D:=β.one_le_K
  have hLoc (z:ℂ)(hz:z∈U):
      ∃W:Set ℂ,IsOpen W∧z∈W∧W⊆U∧
      (∀x∈W,∃f:ℂ→ℂ,∃δ:BeltramiCoeff,IsQCAnalytic f δ∧f=ᶠ[𝓝 x]B)∧
      (∀ᵐ x:ℂ,x∈W→DifferentiableAt ℝ B x∧dz B x≠0∧ratio B x≤(D-1)/(D+1)):=by
    obtain ⟨r,hr,hrU⟩:=Metric.isOpen_iff.1 hUo z hz
    obtain ⟨s,hs,hsV⟩:=Metric.isOpen_iff.1 hV (G (φ z)) (hGm (hφm hz))
    let W₀:=ball z r
    have hNear:ContinuousAt (G∘φ) z:=
      G.continuous.continuousAt.comp (hφ.continuousOn.continuousAt (hUo.mem_nhds hz))
    have hBall:∀ᶠ x in 𝓝 z,G (φ x)∈ball (G (φ z)) s:=
      hNear.tendsto.eventually_mem (ball_mem_nhds _ hs)
    obtain ⟨δ,hδ,hδsub⟩:=Metric.mem_nhds_iff.1 hBall
    let q:=min r δ
    have hq:0<q:=lt_min hr hδ
    let W:=ball z q
    let V':=ball (G (φ z)) s
    have hWU:W⊆U:=(ball_subset_ball (min_le_left _ _)).trans hrU
    have hWV:MapsTo (G∘φ) W V':=fun x hx=>hδsub ((ball_subset_ball (min_le_right _ _)) hx)
    have hEq:EqOn B (χ∘G∘φ) W:=fun x hx=>ite_eq_left (hWU hx)
    have hAE:=local_qc_ae_ratio hG hD le_rfl
    obtain ⟨hLoc,hRatio⟩:=actual_holomorphic_QC_sandwich_germs
      (U:=W) (V:=V') (D:=univ) (TauCeti.isJordanDomain_ball _ hq)
      (TauCeti.isJordanDomain_ball _ hs) (hφ.mono hWU) (hφi.mono hWU)
      (hχ.mono hsV) (hχi.mono hsV) hG (mapsTo_univ _ _) hWV hEq hD
      (hAE.mono fun _ hx _=>hx.2.2)
    exact ⟨W,isOpen_ball,mem_ball_self hq,hWU,hLoc,hRatio⟩
  have hLocal:∀z:ℂ,∃f:ℂ→ℂ,∃δ:BeltramiCoeff,IsQCAnalytic f δ∧f=ᶠ[𝓝 z]B:=by
    intro z
    by_cases hz:z∈U
    · obtain ⟨W,_,hzW,_,hL,_⟩:=hLoc z hz;exact hL z hzW
    · have hzk:z∈K:=by rwa[hU,mem_compl_iff,not_not] at hz
      obtain ⟨δ,hδ⟩:=qc_affine one_ne_zero 0
      refine ⟨id,δ,by simpa only [one_mul,add_zero] using! hδ,Filter.eventually_of_mem (hC.mem_nhds (hKC hzk)) ?_⟩
      intro w hw;exact (hBI w hw).symm
  let P (z:ℂ):Prop:=DifferentiableAt ℝ B z∧dz B z≠0∧ratio B z≤(D-1)/(D+1)
  have hAE:∀ᵐ z:ℂ,P z:=by
    rw[ae_iff]
    let Bad:={z:ℂ|¬P z}
    apply measure_null_of_locally_null Bad
    intro z hz
    by_cases hzU:z∈U
    · obtain ⟨W,hWo,hzW,_,_,hRatio⟩:=hLoc z hzU
      refine ⟨Bad∩W,inter_mem_nhdsWithin Bad (hWo.mem_nhds hzW),?_⟩
      refine measure_mono_null ?_ (ae_iff.mp hRatio)
      intro w hw h
      exact hw.1 (h hw.2)
    · have hzk:z∈K:=by rwa[hU,mem_compl_iff,not_not] at hzU
      refine ⟨Bad∩C,inter_mem_nhdsWithin Bad (hC.mem_nhds (hKC hzk)),?_⟩
      have hEmpty:Bad∩C=∅:=by
        apply eq_empty_iff_forall_notMem.2
        intro w hw
        have he:B=ᶠ[𝓝 w]id:=Filter.eventually_of_mem (hC.mem_nhds hw.2) hBI
        have hr:ratio (id:ℂ→ℂ) w=0:=by
          unfold ratio
          rw[dzbar_eq_zero_of_differentiableAt_complex differentiableAt_id,zero_div,norm_zero]
        have hBdz:dz B w=1:=by
          unfold dz
          rw[he.fderiv_eq]
          norm_num[Complex.I_mul_I]
        exact hw.1 ⟨differentiableAt_id.congr_of_eventuallyEq he,by rw[hBdz];exact one_ne_zero,
          by rw[actual_ratio_eq_on_eventual_eq he,hr];exact div_nonneg (by linarith) (by linarith)⟩
      rw[hEmpty,measure_empty]
  obtain ⟨γ,hγ,hγK⟩:=actual_qc_of_local_comparisons_ae_ratio BH.isHomeomorph hD hAE hLocal
  exact ⟨BH,γ,hγ,hγK,hBI,fun z hz=>ite_eq_left hz,hBimage,fun z hz=>by
    change φ (B z)=_
    rw[show B z=χ (G (φ z)) from ite_eq_left hz,hR _ (hGm (hφm hz))]⟩
end GeneralMultibrot.ActualPrimitiveExteriorFilledQCTransport
