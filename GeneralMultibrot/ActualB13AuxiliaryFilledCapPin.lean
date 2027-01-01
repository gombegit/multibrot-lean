/- Reconstructed actual local filled-cap pin, retaining the same
physical projection and true normalized cover. Fresh check required. -/
module
public import GeneralMultibrot.ActualB13AuxiliaryBridgeLift
public import GeneralMultibrot.ActualMotionAnalyticLift
public import GeneralMultibrot.ActualCrossOuterRayGerm
public import GeneralMultibrot.ActualPhysicalNormalizedOuterAccess
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualOrbitPortraitUnlink (physicalStrip_eq_angle_ray)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3100000
local notation "𝔻" => ball (0:ℂ) 1

/-- Actual local physical cap coordinates, not an ambient global
inverse to a folded filled projection. -/
theorem actual_auxiliary_filled_cap_pin {Y K:Set ℂ}(A:FilledEnd Y K)
    {b:ℂ}(D:DiskCoordinates A.D b):
    let J:=D.ψ∘A.H
    let X:=D.ψ '' A.C
    let R:=A.Q∘D.φ
    ContinuousOn J A.V∧MapsTo J A.V 𝔻∧
    (∀z∈A.V,R (J z)=z)∧J '' K=X∧MapsTo J (A.V\K) (𝔻\X):=by
  intro J X R
  have hHV:MapsTo A.H A.V A.D:=fun z hz=>A.HV (mem_image_of_mem _ hz)
  have hJc:ContinuousOn J A.V:=D.ψd.continuousOn.comp A.H.continuous.continuousOn hHV
  have hJm:MapsTo J A.V 𝔻:=D.ψb.mapsTo.comp hHV
  have hRel:∀z∈A.V,R (J z)=z:=by
    intro z hz
    change A.Q (D.φ (D.ψ (A.H z)))=z
    rw[D.left _ (hHV hz)]
    exact A.QH hz
  have he:J '' K=X:=by dsimp[J,X];rw[image_comp,A.HC]
  refine ⟨hJc,hJm,hRel,he,?_⟩
  intro z hz
  refine ⟨hJm hz.1,?_⟩
  intro h
  obtain ⟨w,hw,hEq⟩:=he.symm ▸ h
  exact hz.2 (by rw[←hRel _ hz.1,←hEq,hRel _ (A.KV hw)];exact hw)

theorem actual_auxiliary_filled_ray_lift_near {d:ℕ}(hd:2≤d){c x:ℂ}
    (hc:c∈multibrotSet d){Y K:Set ℂ}(A:FilledEnd Y K){b:ℂ}(D:DiskCoordinates A.D b)
    (hx:x∈K){Z:Set ℂ}{p:ℂ→ℂ}(hp:Univ Z p)(hZD:Z⊆𝔻)
    {v:ℂ}(hv:v∈𝔻)(hpa:p v=D.ψ (A.H x))
    {θ:ℝ}(hθ:θ∈landingAngles d hd c x){g:ℝ→ℂ}
    (hg:Tendsto g (𝓝[>]0) (𝓝 v))
    (hRel:∀ᶠ t in 𝓝[>]0,g t∈𝔻∧A.Q (D.φ (p (g t)))=physicalStrip hd c (t,θ)):
    ∀ᶠ t in 𝓝[>]0,p (g t)=D.ψ (A.H (physicalStrip hd c (t,θ))) :=by
  let J:=D.ψ∘A.H
  let R:=A.Q∘D.φ
  obtain ⟨hJc,hJm,hJp,_,_⟩:=actual_auxiliary_filled_cap_pin A D
  obtain ⟨hPd,hPreg⟩:=actual_normalized_filled_projection_regular A D
  have hP0:p v∈𝔻:=hZD (hp.maps hv)
  have hPReg:deriv R (p v)≠0:=hPreg _ hP0
  obtain ⟨r,hr,_,hInj⟩:=ActualMotionBersDifferential.inj_near isOpen_ball hPd hP0 hPReg
  have hL:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 x):=by
    simp only[physicalStrip_eq_angle_ray];exact hθ
  have hPJ:Tendsto (p∘g) (𝓝[>]0) (𝓝 (p v)):=
    ((hp.diff.differentiableAt (isOpen_ball.mem_nhds hv)).continuousAt.tendsto.comp hg)
  have hJx:Tendsto (J∘fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 (p v)):=by
    rw[hpa]
    exact ((hJc.continuousAt (A.Vjordan.isOpen.mem_nhds (A.KV hx))).tendsto.comp hL)
  filter_upwards[hRel,hPJ.eventually (ball_mem_nhds _ hr),hJx.eventually (ball_mem_nhds _ hr),
    hL.eventually (A.Vjordan.isOpen.mem_nhds (A.KV hx))] with t ht hpB hJB htV
  exact hInj hpB hJB (ht.2.trans (hJp _ htV).symm)

theorem actual_auxiliary_normalized_noncut_bridge {d:ℕ}(hd:2≤d){c x:ℂ}
    (hc:c∈multibrotSet d){Y K:Set ℂ}(A:FilledEnd Y K){b:ℂ}(D:DiskCoordinates A.D b)
    (hKG:K⊆filledJuliaSet d c)(hx:x∈K)(hNC:IsPreconnected (K\{x}))
    {a₀ a₁:ℝ}(h01:a₀ < a₁)(h1:a₁ < a₀+1)
    (hA:a₀∈landingAngles d hd c x)(hB:a₁∈landingAngles d hd c x)
    {Z:Set ℂ}{p:ℂ→ℂ}(hp:Univ Z p)(hZD:Z⊆𝔻)
    {v:ℂ}(hv:v∈𝔻)(hpa:p v=D.ψ (A.H x))
    {g₀ g₁:ℝ→ℂ}(hL₀:Tendsto g₀ (𝓝[>]0) (𝓝 v))(hL₁:Tendsto g₁ (𝓝[>]0) (𝓝 v))
    (hRel₀:∀ᶠ t in 𝓝[>]0,g₀ t∈𝔻∧A.Q (D.φ (p (g₀ t)))=physicalStrip hd c (t,a₀))
    (hRel₁:∀ᶠ t in 𝓝[>]0,g₁ t∈𝔻∧A.Q (D.φ (p (g₁ t)))=physicalStrip hd c (t,a₁)):
    ∀O∈𝓝 (p v),∃C:Set ℂ,IsPreconnected C∧C⊆O∩(𝔻\D.ψ '' A.C)∧
      (∀ᶠ t in 𝓝[>]0,p (g₀ t)∈C)∧(∀ᶠ t in 𝓝[>]0,p (g₁ t)∈C):=by
  intro O hO
  let J:=D.ψ∘A.H
  obtain ⟨hJc,hJm,hJp,hJE,hJoff⟩:=actual_auxiliary_filled_cap_pin A D
  have hJx:J x=p v:=hpa.symm
  have hJat:ContinuousAt J x:=hJc.continuousAt (A.Vjordan.isOpen.mem_nhds (A.KV hx))
  have hEv:J ⁻¹'O∩A.V∈𝓝 x:=inter_mem (hJat (hJx.symm ▸ hO)) (A.Vjordan.isOpen.mem_nhds (A.KV hx))
  obtain ⟨r,hr,hBr⟩:=Metric.mem_nhds_iff.1 hEv
  obtain ⟨C,hCc,hC,hAev,hBev⟩:=actual_noncut_two_ray_physical_bridge hd hc h01 h1 hA hB hKG hx hNC hr
  have hCV:C⊆A.V:=fun z hz=>(hBr (hC hz).1).2
  refine ⟨J '' C,hCc.image _ (hJc.mono hCV),?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨(hBr (hC hz).1).1,hJoff ⟨hCV hz,(hC hz).2⟩⟩
  · filter_upwards[hAev,actual_auxiliary_filled_ray_lift_near hd hc A D hx hp hZD hv hpa hA hL₀ hRel₀] with t ht hEq
    rw[hEq];exact mem_image_of_mem J ht
  · filter_upwards[hBev,actual_auxiliary_filled_ray_lift_near hd hc A D hx hp hZD hv hpa hB hL₁ hRel₁] with t ht hEq
    rw[hEq];exact mem_image_of_mem J ht

end GeneralMultibrot.ActualNormalizedFilledEnd
