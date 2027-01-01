/- Actual local ambient collar corrections extending analytic
motions of a compact curve while fixing a prescribed inner disk
and exterior. This is the physical patch needed in AKLS Lemma 3.2:
the moving curve need not bound an analytically parametrized disk. -/
module
public import GeneralMultibrot.ActualUniformGRDiskExtension

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot.ActualUniformGRTubingQC
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 2500000

theorem actual_local_analytic_collar_bilipschitz_correction {U₀ V₀ K₀ S:Set ℂ}
    (hU₀:IsOpen U₀)(hV₀:IsOpen V₀)(hV₀b:Bornology.IsBounded V₀)
    (hVU:closure V₀⊆U₀)(hK₀:IsCompact K₀)(hKV:K₀⊆V₀)
    {m₀:ℂ→ℂ}(hm₀:DifferentiableOn ℂ m₀ U₀)(hi₀:InjOn m₀ U₀)
    (hMap:MapsTo m₀ (closure V₀) S):
    ∃ ε>0,∀ m:ℂ→ℂ,DifferentiableOn ℂ m U₀→
      (∀w∈closure V₀,‖m w-m₀ w‖ ≤ ε∧‖deriv m w-deriv m₀ w‖ ≤ ε)→
      ∃ Ω:ℂ→ℂ,∃ b:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic Ω b∧b.K ≤ 2∧
        (∀w∈K₀,Ω (m₀ w)=m w)∧(∀z∉S,Ω z=z)∧
        (∀x y:ℂ,dist x y/2≤dist (Ω x) (Ω y)∧dist (Ω x) (Ω y)≤2*dist x y):=by
  let U:=m₀ '' U₀
  let V:=m₀ '' V₀
  let K:=m₀ '' K₀
  have hU:IsOpen U:=TauCeti.isOpen_image_of_differentiableOn_of_injOn hU₀ hm₀ hi₀
  have hV:IsOpen V:=TauCeti.isOpen_image_of_differentiableOn_of_injOn hV₀
    (hm₀.mono (subset_closure.trans hVU)) (hi₀.mono (subset_closure.trans hVU))
  have hVcl:closure V=m₀ '' closure V₀:=
    (TauCeti.image_closure_eq_closure_image (F:=m₀) hV₀b
      (hm₀.continuousOn.mono hVU) (fun _ _=>rfl)).symm
  have hVC:IsCompact (closure V):=by
    rw [hVcl]
    exact hV₀b.isCompact_closure.image_of_continuousOn (hm₀.continuousOn.mono hVU)
  have hVU':closure V⊆U:=by rw [hVcl];exact image_mono hVU
  have hKV':K⊆V:=image_mono hKV
  have hK:IsCompact K:=hK₀.image_of_continuousOn
    (hm₀.continuousOn.mono (hKV.trans (subset_closure.trans hVU)))
  have hVS:closure V⊆S:=by rw [hVcl];exact image_subset_iff.2 hMap
  obtain ⟨δ,hδ,hPatch⟩:=actual_uniform_cutoff_patch hU hV hVC hVU' hK hKV'
  let ψ:ℂ→ℂ:=invFunOn m₀ U₀
  have hψd:DifferentiableOn ℂ ψ U:=DifferentiableOn.invFunOn hm₀ hU₀ hi₀
  have hψM:MapsTo ψ U U₀:=fun z hz=>invFunOn_mem hz
  have hψL:∀w∈U₀,ψ (m₀ w)=w:=hi₀.leftInvOn_invFunOn
  have hψcl:MapsTo ψ (closure V) (closure V₀):=by
    rw [hVcl]
    rintro _ ⟨w,hw,rfl⟩
    rw [hψL _ (hVU hw)];exact hw
  have hDCon:ContinuousOn (fun z=>‖deriv ψ z‖) (closure V):=
    ((hψd.deriv hU).continuousOn.norm).mono hVU'
  obtain ⟨C,hC⟩:=(hVC.image_of_continuousOn hDCon).bddAbove
  let C₁:=max C 0
  have hC₁:0 ≤ C₁:=le_max_right _ _
  have hD(z:ℂ)(hz:z∈closure V):‖deriv ψ z‖ ≤ C₁:=
    (hC (mem_image_of_mem _ hz)).trans (le_max_left _ _)
  let ε:=δ/(1+C₁)
  have hε:0 < ε:=by dsimp [ε];positivity
  have hεδ:ε ≤ δ:=by dsimp [ε];exact div_le_self hδ.le (by linarith)
  have hεC:ε*C₁ ≤ δ:=by
    dsimp [ε]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith:0 < 1+C₁)]
    nlinarith
  refine ⟨ε,hε,?_⟩
  intro m hm hClose
  let a:ℂ→ℂ:=fun z=>(m-m₀) (ψ z)
  have had:DifferentiableOn ℂ a U:=(hm.sub hm₀).comp hψd hψM
  have hSmall(z:ℂ)(hz:z∈closure V):‖a z‖ ≤ δ∧‖fderiv ℝ a z‖ ≤ δ:=by
    have hzU:=hVU' hz
    have hψz:=hψcl hz
    have h1:=hClose (ψ z) hψz
    refine ⟨h1.1.trans hεδ,?_⟩
    have hma:=((hm.differentiableAt (hU₀.mem_nhds (hVU hψz))).hasDerivAt.sub
      (hm₀.differentiableAt (hU₀.mem_nhds (hVU hψz))).hasDerivAt).comp z
      ((hψd.differentiableAt (hU.mem_nhds hzU)).hasDerivAt)
    have ha:HasDerivAt a ((deriv m (ψ z)-deriv m₀ (ψ z))*deriv ψ z) z:=hma
    rw [ha.hasFDerivAt.restrictScalars ℝ |>.fderiv,ContinuousLinearMap.norm_restrictScalars,
      ←ha.hasFDerivAt.fderiv,←norm_deriv_eq_norm_fderiv,ha.deriv,norm_mul]
    exact (mul_le_mul h1.2 (hD z hz) (norm_nonneg _) hε.le).trans hεC
  obtain ⟨g,hg,hgK,hgOut,hgD⟩:=hPatch a had hSmall
  obtain ⟨b,hb,hbK⟩:=actual_small_ambient_correction hg hgD
  refine ⟨fun z=>z+g z,b,hb,hbK,?_,?_,?_⟩
  · intro w hw
    change m₀ w+g (m₀ w)=m w
    rw [hgK _ (mem_image_of_mem _ hw)]
    change m₀ w+(m-m₀) (ψ (m₀ w))=m w
    rw [hψL _ (hVU (subset_closure (hKV hw)))]
    simp only [Pi.sub_apply];ring
  · intro z hz
    change z+g z=z
    rw [hgOut z (fun h=>hz (hVS h)),add_zero]

  · intro x y
    have hL:=lipschitzWith_of_nnNorm_fderiv_le (C:=1/4) (hg.differentiable (by norm_num))
      (fun z=>by exact_mod_cast hgD z)
    have hG:‖g x-g y‖≤(1/4:ℝ)*‖x-y‖:=by
      have ht:=hL.dist_le_mul x y
      simpa only[dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using ht
    rw[dist_eq_norm,dist_eq_norm]
    change ‖x-y‖/2≤‖x+g x-(y+g y)‖∧‖x+g x-(y+g y)‖≤2*‖x-y‖
    have he:x+g x-(y+g y)=(x-y)+(g x-g y):=by ring
    rw[he]
    constructor
    · have ht:=norm_sub_le ((x-y)+(g x-g y)) (g x-g y)
      rw[add_sub_cancel_right] at ht
      linarith[norm_nonneg (x-y)]
    · linarith[norm_add_le (x-y) (g x-g y),norm_nonneg (x-y)]

end GeneralMultibrot.ActualB14PieceQc
