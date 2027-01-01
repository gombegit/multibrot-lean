/- Transform the literal original positive-height arm through
the same global hybrid logarithm, completing the genuine model
landing endpoint. All marked arms share ONE exact starting
complex log, and the actual low cone is retained. -/
module
public import GeneralMultibrot.ActualB13RelativeExteriorArmCap
public import GeneralMultibrot.ActualB13OneLandedExteriorLogClass
public import GeneralMultibrot.ActualB13HybridCommonExteriorLog
public import GeneralMultibrot.TauCeti.Topology.Order.ExtendIoo
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualCanonicalExteriorPair
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1

theorem actual_hybrid_high_arm_log {d:ℕ}(hd:2≤d){c a:ℂ}
    (hc:c∈multibrotSet d)(ha:a∈multibrotSet d)
    {K:Set ℂ}(hK:K⊆filledJuliaSet d c)(J:ℂ≃ₜℂ)(hImg:J '' K=filledJuliaSet d a)
    {L:ℂ→ℂ}(hL:ContinuousOn L exteriorLogHalf)
    (hExp:∀z∈exteriorLogHalf,exp (L z)=globalPhi d hd a (J (globalChi d hd c (exp z))))
    (hPos:∀z∈exteriorLogHalf,0<(L z).re)
    {x:ℂ}{H A₀ A B r C:ℝ}(hH:0<H)(hr:0<r)(hC:0≤C)
    (hLim:Tendsto (fun t:ℝ=>L ((t:ℂ)+(2*Real.pi*A:ℝ)*I)) (𝓝[>]0)
      (𝓝 ((2*Real.pi*B:ℝ)*I)))
    (hCone:∀t∈Ioo 0 r,‖L ((t:ℂ)+(2*Real.pi*A:ℝ)*I)-(2*Real.pi*B:ℝ)*I‖≤
      C*(L ((t:ℂ)+(2*Real.pi*A:ℝ)*I)).re):
    ∃G:ℝ→ℂ,ContinuousOn G I₁∧
      G 0=L ((H:ℂ)+(2*Real.pi*A₀:ℝ)*I)∧G 1=(2*Real.pi*B:ℝ)*I∧
      (∀t∈I₀,0<(G t).re)∧
      (∀ᶠ t in 𝓝[<] (1:ℝ),‖G t-(2*Real.pi*B:ℝ)*I‖≤C*(G t).re)∧
      EqOn (J∘highPhysicalArm hd c x H A₀ A) (oneLandedExteriorLogPath hd a (J x) G) I₁:=by
  let U:=highLogArm H A₀ A
  let S:=L ((H:ℂ)+(2*Real.pi*A₀:ℝ)*I)
  let B₀:ℂ:=(2*Real.pi*B:ℝ)*I
  have hUc:Continuous U:=actual_highLogArm_continuous H A₀ A
  have hUm:MapsTo U I₀ exteriorLogHalf:=fun t ht=>actual_highLogArm_pos hH ht.2
  have hU0:U 0=(H:ℂ)+(2*Real.pi*A₀:ℝ)*I:=actual_highLogArm_zero H A₀ A
  have hUat:U 0∈exteriorLogHalf:=hUm zI₀
  have hUlim0:Tendsto U (𝓝[>] (0:ℝ)) (𝓝[exteriorLogHalf] (U 0)):=tendsto_nhdsWithin_iff.2
    ⟨hUc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      (show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 1 from Ioo_mem_nhdsGT one_pos).mono
        fun t ht=>hUm ⟨ht.1.le,ht.2⟩⟩
  have hL0:Tendsto (L∘U) (𝓝[>] (0:ℝ)) (𝓝 S):=by
    change Tendsto (L∘U) (𝓝[>] (0:ℝ)) (𝓝 (L ((H:ℂ)+(2*Real.pi*A₀:ℝ)*I)))
    rw[←hU0]
    have HL:Tendsto L (𝓝[exteriorLogHalf] (U 0)) (𝓝 (L (U 0))):=hL _ hUat
    exact HL.comp hUlim0
  let v:ℝ→ℝ:=fun t=>2*H*(1-t)
  have hvpos:∀t<1,0<v t:=fun t ht=>mul_pos (by positivity) (sub_pos.2 ht)
  have hvC:Continuous v:=by dsimp[v];fun_prop
  have hvL:Tendsto v (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)):=tendsto_nhdsWithin_iff.2
    ⟨by
      have H:Tendsto v (𝓝 (1:ℝ)) (𝓝 (v 1)):=hvC.continuousAt.tendsto
      simpa[v] using H.mono_left nhdsWithin_le_nhds,
      (show ∀ᶠ t in 𝓝[<] (1:ℝ),t∈Iio 1 from self_mem_nhdsWithin).mono fun t ht=>hvpos t ht⟩
  have hUtail:∀ᶠ t in 𝓝[<] (1:ℝ),U t=(v t:ℂ)+(2*Real.pi*A:ℝ)*I:=by
    have h:∀ᶠ t in 𝓝[<] (1:ℝ),t∈Ioo (1/2) 1:=Ioo_mem_nhdsLT (by norm_num)
    exact h.mono fun t ht=>actual_highLogArm_tail H A₀ A ht.1.le
  have hL1:Tendsto (L∘U) (𝓝[<] (1:ℝ)) (𝓝 B₀):=
    (hLim.comp hvL).congr' (hUtail.mono fun t ht=>congrArg L ht.symm)
  let G:=TauCeti.extendIoo (0:ℝ) 1 S B₀ (L∘U)
  have hGc:ContinuousOn G I₁:=TauCeti.continuousOn_Icc_extendIoo
    (hL.comp hUc.continuousOn (hUm.mono_left Ioo_subset_Ico_self)) hL0 hL1
  have hG0:G 0=S:=TauCeti.extendIoo_apply_of_le_left le_rfl
  have hG1:G 1=B₀:=TauCeti.extendIoo_apply_of_left_lt_of_right_le one_pos le_rfl
  have hGI:∀t∈I₀,G t=L (U t):=by
    intro t ht
    rcases ht.1.eq_or_lt with rfl|ht0
    · rw[hG0,hU0]
    · exact TauCeti.extendIoo_apply_of_mem_Ioo ⟨ht0,ht.2⟩
  have hGP:∀t∈I₀,0<(G t).re:=by
    intro t ht
    rw[hGI t ht]
    exact hPos _ (hUm ht)
  have hGCone:∀ᶠ t in 𝓝[<] (1:ℝ),‖G t-B₀‖≤C*(G t).re:=by
    filter_upwards[hUtail,hvL.eventually (Ioo_mem_nhdsGT hr),
      (show ∀ᶠ t in 𝓝[<] (1:ℝ),t∈Ioo 0 1 from Ioo_mem_nhdsLT one_pos)]
      with t ht hvt ht'
    rw[hGI _ ⟨ht'.1.le,ht'.2⟩,ht]
    exact hCone _ hvt
  refine ⟨G,hGc,hG0,hG1,hGP,hGCone,?_⟩
  intro t ht
  by_cases e:t=1
  · simp[e,highPhysicalArm,oneLandedExteriorLogPath]
  have ht':t∈I₀:=⟨ht.1,lt_of_le_of_ne ht.2 e⟩
  let Ec:=actual_global_exterior_pair hd hc
  let Ea:=actual_global_exterior_pair hd ha
  have hE:exp (U t)∈exterior:=by
    change 1<‖exp (U t)‖
    rw[norm_exp,Real.one_lt_exp_iff]
    exact hUm ht'
  have hY:J (globalChi d hd c (exp (U t)))∈(filledJuliaSet d a)ᶜ:=by
    intro he
    obtain ⟨w,hw,h⟩:=(hImg.symm ▸ he:J (globalChi d hd c (exp (U t)))∈J '' K)
    exact Ec.phi_maps hE (J.injective h ▸ hK hw)
  simp only[Function.comp_def,highPhysicalArm,oneLandedExteriorLogPath,e,ite_false,hGI _ ht',
    hExp _ (hUm ht')]
  exact (Ea.right _ hY).symm

end GeneralMultibrot.ActualNormalizedFilledEnd
