/- Reconstructed exact positive rescale of actual cap transfer. Unverified. -/
module
public import GeneralMultibrot.ActualB13AuxiliaryFilledCapTransfer
public import GeneralMultibrot.ActualRawBandReturnLifts
public import GeneralMultibrot.ActualPhysicalRayLoop
public import GeneralMultibrot.CanonicalActualGapMarkedClass
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualJordanRingHeight (RingCoordinates)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2600000
local notation "𝔻" => ball (0:ℂ) 1

theorem actual_auxiliary_filled_cap_transfer_scaled {d:ℕ}(hd:2≤d){c x:ℂ}
    (hc:c∈multibrotSet d){Y K:Set ℂ}(A:FilledEnd Y K){b:ℂ}(D:DiskCoordinates A.D b)
    (hKG:K⊆filledJuliaSet d c)(hx:x∈K)
    {Z:Set ℂ}{p l:ℂ→ℂ}(hp:Univ Z p)(hZD:Z⊆𝔻)
    (Q:RingCoordinates 𝔻 (D.ψ '' A.C))(hQZ:𝔻\D.ψ '' A.C⊆Z)
    (hQo:IsOpen (𝔻\D.ψ '' A.C))
    (hl:DifferentiableOn ℂ l (S Q.h))(hlm:MapsTo l (S Q.h) 𝔻)
    (hle:∀z∈S Q.h,p (l z)=Q.P z)
    {s:ℝ}(hs:0 < s){a₀ a₁:ℝ}{g:ℝ→ℂ}{v:ℂ}(hv:v∈𝔻)(hpa:p v=D.ψ (A.H x))
    (hg:ContinuousOn g (Ioo 0 1))(hgm:MapsTo g (Ioo 0 1) 𝔻)
    (hPhys:∀t∈Ioo (0:ℝ) 1,A.Q (D.φ (p (g t)))=
      physicalStrip hd c (s*actualRayLoopPotential t,actualRayLoopAngle a₀ a₁ t))
    (hEnd:Tendsto g (𝓝[<]1) (𝓝 v))(hRay:a₁∈landingAngles d hd c x)
    {t₀:ℝ}(ht₀:t₀∈Ioo 0 1)(hStart:g t₀∈l '' S Q.h):
    (∀t∈Ioo (0:ℝ) 1,g t∈l '' S Q.h)∧
    RelativeOuterAccessLift p Q.P Q.h (D.ψ∘A.H∘landedPhysicalRay hd c x a₁) v l:=by
  have hCap:∀t∈Ioo 0 1,p (g t)∈𝔻\D.ψ '' A.C:=by
    intro t ht
    apply actual_auxiliary_filled_cap_avoid hd A D hKG hp hZD (hgm ht)
    rw[hPhys _ ht,physicalStrip_green hd hc (mul_pos hs (actualRayLoopPotential_mem ht).1)]
    exact mul_pos hs (actualRayLoopPotential_mem ht).1
  obtain ⟨z,hz,hzEq⟩:=hStart
  have hAll:=actual_same_outer_lift_along_path hp Q hQZ hl hlm hle isPreconnected_Ioo hg hgm hCap ht₀ hz hzEq.symm
  refine ⟨hAll,?_⟩
  let f:=fun t:ℝ=>1-t/s
  have hFc:Continuous f:=continuous_const.sub (continuous_id.div_const _)
  have hF:Tendsto f (𝓝[>]0) (𝓝[<]1):=by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · simpa[f] using hFc.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards[self_mem_nhdsWithin] with t ht;exact sub_lt_self _ (div_pos ht hs)
  let u:=g∘f
  have hUL:Tendsto u (𝓝[>]0) (𝓝 v):=hEnd.comp hF
  have hUf:∀ᶠ t:ℝ in 𝓝[>]0,f t∈Ioo 0 1:=hF (Ioo_mem_nhdsLT zero_lt_one)
  have hUP:∀ᶠ t:ℝ in 𝓝[>]0,u t∈𝔻∧A.Q (D.φ (p (u t)))=physicalStrip hd c (t,a₁):=by
    filter_upwards[Ioo_mem_nhdsGT (show (0:ℝ) < s/3 by positivity)] with t ht
    have hts:t/s < 1/3:=(div_lt_iff₀ hs).2 (by linarith[ht.2])
    have htp:0 < t/s:=div_pos ht.1 hs
    have hf:f t∈Ioo 0 1:=⟨by dsimp[f];linarith,by dsimp[f];linarith⟩
    have hf2:(2/3:ℝ)≤f t:=by dsimp[f];linarith
    refine ⟨hgm hf,?_⟩
    change A.Q (D.φ (p (g (f t))))=_
    rw[hPhys _ hf,(actualRayLoop_end a₀ a₁ hf2).1,(actualRayLoop_end a₀ a₁ hf2).2]
    congr 1
    exact Prod.ext (by dsimp[f];field_simp;ring) rfl
  have hNorm:=actual_auxiliary_filled_ray_lift_near hd hc A D hx hp hZD hv hpa hRay hUL hUP
  obtain ⟨ε,hε,hSmall⟩:=mem_nhdsGT_iff_exists_Ioo_subset.1
    (hNorm.and (hUf.and (show ∀ᶠ t:ℝ in 𝓝[>]0,0 < t from self_mem_nhdsWithin)))
  let κ:=D.ψ∘A.H∘landedPhysicalRay hd c x a₁
  have hUM:MapsTo u (Ioo 0 ε) 𝔻:=fun t ht=>hgm (hSmall ht).2.1
  have hUC:ContinuousOn u (Ioo 0 ε):=hg.comp hFc.continuousOn (fun t ht=>(hSmall ht).2.1)
  have hUP':∀t∈Ioo 0 ε,p (u t)=κ t:=by
    intro t ht
    simpa[κ,landedPhysicalRay,ne_of_gt ht.1] using (hSmall ht).1
  have hKM:MapsTo κ (Ioo 0 ε) (𝔻\D.ψ '' A.C):=fun t ht=>(hUP' _ ht) ▸ hCap _ (hSmall ht).2.1
  have hε2:ε/2∈Ioo 0 ε:=⟨half_pos hε,half_lt_self hε⟩
  exact actual_relative_access_from_image hp Q hQZ hl hlm hle hQo hε hUC hUM hUP' hKM hUL hε2 (hAll (hSmall hε2).2.1)


end GeneralMultibrot.ActualNormalizedFilledEnd
