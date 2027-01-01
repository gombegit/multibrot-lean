/- On the literal nested Green cap, a holomorphic high-jet extension
beyond the closure lies in the closed image of ANY bounded larger
physical Tan restriction. The whole Tan need not have this property.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedCapRungeTransversality
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Asymptotics
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveRungeExactJetDirection
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPrimitiveMatedCapRungeTransversality
namespace GeneralMultibrot.ActualPrimitiveMatedCapExtendedDirection
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem actual_mated_cap_extended_direction
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    (H:ℂ≃ₜℂ)(hH0:H 0=0){e t:ℝ}(he:0<e)(het:e<t)
    {X:Set ℂ}(hX:Bornology.IsBounded X)(hVX:cap d y H e⊆X)
    (q:Tan d (cap d y H e))
    {F:ℂ→ℂ}(hF:DifferentiableOn ℂ F (cap d y H t))
    (hq:∀z:closure (cap d y H e),q.1 z=F z):
    q∈closure (range (tanRestrict (d:=d) hVX)):=by
  let U:=cap d y H t
  let V:=cap d y H e
  obtain ⟨hUo,hUs,hUb,hUk,hUcl,hU0⟩:=actual_mated_open_cap hd hy H (he.trans het)
  obtain ⟨hVo,hVs,hVb,hVk,hVcl,hV0⟩:=actual_mated_open_cap hd hy H he
  have h0U:(0:ℂ)∈U:=hH0 ▸ hU0
  have h0V:(0:ℂ)∈V:=hH0 ▸ hV0
  have hCl:closure V⊆U:=fun z hz=>(hVcl hz).trans_lt het
  obtain ⟨C⟩:=actual_disk_coordinates hUo hUs hUb h0U
  obtain ⟨w,hw,hMax⟩:=hVk.exists_isMaxOn ⟨0,subset_closure h0V⟩
    (C.ψd.continuousOn.norm.mono hCl)
  let ρ:=‖C.ψ w‖
  have hρ0:0≤ρ:=norm_nonneg _
  have hρ1:ρ<1:=mem_ball_zero_iff.1 (C.ψb.mapsTo (hCl hw))
  let r:ℝ:=(ρ+1)/2
  have hr:0<r:=by dsimp[r];linarith
  have hr1:r<1:=by dsimp[r];linarith
  have hρr:ρ<r:=by dsimp[r];linarith
  have hRoom:closure V⊆C.φ ''ball 0 r:=by
    intro z hz
    have hB:‖C.ψ z‖≤ρ:=hMax hz
    exact ⟨C.ψ z,mem_ball_zero_iff.2 (hB.trans_lt hρr),C.left z (hCl hz)⟩
  obtain ⟨G,hG,hGq,hOrd⟩:=q.2
  have hEq:∀z∈V,F z=G z:=fun z hz=>
    (hq ⟨z,subset_closure hz⟩).symm.trans (hGq ⟨z,subset_closure hz⟩)
  have hJet:(fun z=>F z-F 0)=O[𝓝 0](fun z:ℂ=>z^(d+1)):=by
    refine EventuallyEq.trans_isBigO ?_ hOrd
    filter_upwards[hVo.mem_nhds h0V] with z hz
    rw[hEq z hz,hEq 0 h0V]
  have hFull:IsPreconnected (closure V)ᶜ:=(actual_mated_green_closed_cap_full hd hy H he).2
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨v,hv⟩:=actual_extended_tan_approximation hVX hX hVk hFull
    C.φd C.φb.injOn hUo h0U hF C.φb.mapsTo hr hr1 hRoom hJet q hq hε
  exact ⟨tanRestrict hVX v,⟨v,rfl⟩,by rw[dist_comm,dist_eq_norm];exact hv⟩

theorem actual_mated_cap_restricted_direction
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    (H:ℂ≃ₜℂ)(hH0:H 0=0){e t:ℝ}(he:0<e)(het:e<t)
    {X:Set ℂ}(hX:Bornology.IsBounded X)(hVX:cap d y H e⊆X)
    (q:Tan d (cap d y H t)):
    tanRestrict (show cap d y H e ⊆ cap d y H t from fun z hz=>(show matedGreen d y H z < e from hz).trans het) q∈closure (range (tanRestrict (d:=d) hVX)):=by
  obtain ⟨F,hF,hq,hOrd⟩:=q.2
  apply actual_mated_cap_extended_direction hd hy H hH0 he het hX hVX
    (tanRestrict (show cap d y H e ⊆ cap d y H t from fun z hz=>(show matedGreen d y H z < e from hz).trans het) q) hF.differentiableOn
  intro z
  rw[tanRestrict_apply,hq]

end GeneralMultibrot.ActualPrimitiveMatedCapExtendedDirection
