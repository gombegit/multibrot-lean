/- The actual nested mated Green source caps satisfy all physical
Runge prerequisites: exact full closed inner cap (from true
positive external rays), genuine conformal disk coordinates of
outer cap, compact containment in a smaller coordinate disk, and
the exact analytic upstream Tan witness. -/
module
public import GeneralMultibrot.ActualPrimitiveRungeExactJetDirection
public import GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
public import GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
public import GeneralMultibrot.ActualAKLSMarkedPuzzleMap
public import GeneralMultibrot.ActualReturnDiskNormalForm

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
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualFinitePuzzleSampleCompleteness
open GeneralMultibrot.UnboundedEquipotentialRiemann
namespace GeneralMultibrot.ActualPrimitiveMatedCapRungeTransversality
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem actual_low_green_closure {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {s:ℝ}(hs:0<s):
    closure {z:ℂ|greenPotential d y z<s}={z:ℂ|greenPotential d y z≤s}:=by
  have hGc:Continuous (greenPotential d y):=(continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  apply subset_antisymm (closure_minimal (fun z hz=>(show greenPotential d y z<s from hz).le)
    (isClosed_le hGc continuous_const))
  intro z hz
  by_cases ht:greenPotential d y z<s
  · exact subset_closure ht
  have he:greenPotential d y z=s:=le_antisymm hz (le_of_not_gt ht)
  obtain ⟨u,hu,hzRay⟩:=exists_actual_ray_of_positive_green hd hy (he.symm ▸ hs)
  let X:=rayPt (fun p=>globalChi d hd p.1 p.2) y u
  have hXs:X s=z:=by rw[←he];exact hzRay
  have hLim:Tendsto X (𝓝[<] s) (𝓝 z):=by
    rw[←hXs]
    exact ((continuousOn_ray hd (globalChart d hd) hy hu).continuousAt
      (Ioi_mem_nhds hs)).tendsto.mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto hLim (by
    filter_upwards[self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs)] with t ht ht0
    change greenPotential d y (X t)<s
    rw[show greenPotential d y (X t)=t from ray_green hd (globalChart d hd) hy hu ht0]
    exact ht)

theorem actual_mated_green_closed_cap_full {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    (H:ℂ≃ₜℂ){s:ℝ}(hs:0<s):
    closure (cap d y H s)={z:ℂ|matedGreen d y H z≤s}∧
      IsPreconnected (closure (cap d y H s))ᶜ:=by
  have he:cap d y H s=H ''{z:ℂ|greenPotential d y z<s}:=by
    ext z;constructor
    · intro hz;exact ⟨H.symm z,hz,H.apply_symm_apply z⟩
    · rintro ⟨w,hw,rfl⟩; simpa[cap,matedGreen] using hw
  have hCl:closure (cap d y H s)={z:ℂ|matedGreen d y H z≤s}:=by
    rw[he,←H.image_closure,actual_low_green_closure hd hy hs]
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩;simpa[matedGreen] using hw
    · intro hz;exact ⟨H.symm z,hz,H.apply_symm_apply z⟩
  refine ⟨hCl,?_⟩
  have hCompl:(closure (cap d y H s))ᶜ=H ''{z:ℂ|greenPotential d y z∈Ioi s}:=by
    rw[hCl]
    ext z;constructor
    · intro hz
      exact ⟨H.symm z,lt_of_not_ge hz,H.apply_symm_apply z⟩
    · rintro ⟨w,hw,rfl⟩
      simpa[matedGreen,not_le] using hw
  rw[hCompl]
  exact (connected_positive_green_interval hd hy isConnected_Ioi (fun t ht=>hs.trans ht)).isPreconnected.image _ H.continuous.continuousOn

/-- The actual upstream local scalar direction on a larger same-base
Green cap is polynomially approximable after literal restriction.
Any bounded X containing the inner cap therefore sees a nonzero
scalar differential under its own physical restriction. -/
theorem actual_nested_mated_cap_nonzero_common_restriction
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    (H:ℂ≃ₜℂ)(hH0:H 0=0){e₀ e₁:ℝ}(he₁:0<e₁)(he:e₁<e₀)
    {X:Set ℂ}(hX:Bornology.IsBounded X)(hVX:cap d y H e₁⊆X)
    (q:Tan d (cap d y H e₀))
    (L:Tan d (cap d y H e₁)→L[ℂ]ℂ)
    (hL:L (tanRestrict (show cap d y H e₁ ⊆ cap d y H e₀ from fun z hz=>(show matedGreen d y H z < e₁ from hz).trans he) q)≠0):
    L.comp (tanRestrict hVX)≠0:=by
  let U:=cap d y H e₀
  let V:=cap d y H e₁
  have hVU:V⊆U:=fun z hz=>hz.trans he
  obtain ⟨hUo,hUs,hUb,hUk,hUcl,hU0⟩:=actual_mated_open_cap hd hy H (he₁.trans he)
  obtain ⟨hVo,hVs,hVb,hVk,hVcl,hV0⟩:=actual_mated_open_cap hd hy H he₁
  have h0U:(0:ℂ)∈U:=hH0 ▸ hU0
  have h0V:(0:ℂ)∈V:=hH0 ▸ hV0
  have hCl:closure V⊆U:=fun z hz=>(hVcl hz).trans_lt he
  obtain ⟨D⟩:=actual_disk_coordinates hUo hUs hUb h0U
  obtain ⟨w,hw,hMax⟩:=hVk.exists_isMaxOn ⟨0,subset_closure h0V⟩
    (D.ψd.continuousOn.norm.mono hCl)
  let ρ:=‖D.ψ w‖
  have hρ0:0≤ρ:=norm_nonneg _
  have hρ1:ρ<1:=mem_ball_zero_iff.1 (D.ψb.mapsTo (hCl hw))
  let r:ℝ:=(ρ+1)/2
  have hr:0<r:=by dsimp[r];linarith
  have hr1:r<1:=by dsimp[r];linarith
  have hρr:ρ<r:=by dsimp[r];linarith
  have hRoom:closure V⊆D.φ ''ball 0 r:=by
    intro z hz
    have hB:‖D.ψ z‖≤ρ:=hMax hz
    exact ⟨D.ψ z,mem_ball_zero_iff.2 (hB.trans_lt hρr),D.left z (hCl hz)⟩
  obtain ⟨F,hF,hQ,hOrd⟩:=q.2
  let qV:=tanRestrict hVU q
  have hqV:∀z:closure V,qV.1 z=F z:=by
    intro z
    rw[tanRestrict_apply,hQ]
  have hFull:(IsPreconnected (closure V)ᶜ):=(actual_mated_green_closed_cap_full hd hy H he₁).2
  exact actual_nonzero_scalar_restriction_from_extended_witness hVX hX hVk hFull
    D.φd D.φb.injOn hUo h0U hF.differentiableOn D.φb.mapsTo hr hr1 hRoom hOrd qV hqV L hL

end GeneralMultibrot.ActualPrimitiveMatedCapRungeTransversality
