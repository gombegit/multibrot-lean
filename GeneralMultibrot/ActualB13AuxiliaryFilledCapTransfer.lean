/- Reconstructed all-degree actual raw cap transfer in the fixed
normalized disk. The entire positive physical cap avoids the true
hole, not just its two endpoint rays. Fresh check required. -/
module
public import GeneralMultibrot.ActualB13AuxiliaryFilledCapPin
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

/-- Positive Green height of the physical projection directly excludes
the normalized cap; no global filled projection injectivity. -/
theorem actual_auxiliary_filled_cap_avoid {d:ℕ}(hd:2≤d){c:ℂ}
    {Y K:Set ℂ}(A:FilledEnd Y K){b:ℂ}(D:DiskCoordinates A.D b)
    (hKG:K⊆filledJuliaSet d c)
    {Z:Set ℂ}{p:ℂ→ℂ}(hp:Univ Z p)(hZD:Z⊆𝔻)
    {z:ℂ}(hz:z∈𝔻)(hG:0 < greenPotential d c (A.Q (D.φ (p z)))):
    p z∈𝔻\D.ψ '' A.C:=by
  refine ⟨hZD (hp.maps hz),?_⟩
  rintro ⟨w,hw,hwe⟩
  have hw':w∈A.H '' K:=A.HC.symm ▸ hw
  obtain ⟨x,hx,rfl⟩:=hw'
  have he:A.Q (D.φ (p z))=x:=by rw[←hwe,D.left _ (A.HV (mem_image_of_mem _ (A.KV hx)))];exact A.QH (A.KV hx)
  rw[he,greenPotential_zero_of_mem_filled hd (hKG hx)] at hG
  exact (lt_irrefl _ hG)

/-- A single genuine cap lift stays in the selected whole outer
lift component, and its literal final ray has a relative mark. -/
theorem actual_auxiliary_filled_cap_transfer {d:ℕ}(hd:2≤d){c x:ℂ}
    (hc:c∈multibrotSet d){Y K:Set ℂ}(A:FilledEnd Y K){b:ℂ}(D:DiskCoordinates A.D b)
    (hKG:K⊆filledJuliaSet d c)(hx:x∈K)
    {Z:Set ℂ}{p l:ℂ→ℂ}(hp:Univ Z p)(hZD:Z⊆𝔻)
    (Q:RingCoordinates 𝔻 (D.ψ '' A.C))(hQZ:𝔻\D.ψ '' A.C⊆Z)
    (hQo:IsOpen (𝔻\D.ψ '' A.C))
    (hl:DifferentiableOn ℂ l (S Q.h))(hlm:MapsTo l (S Q.h) 𝔻)
    (hle:∀z∈S Q.h,p (l z)=Q.P z)
    {a₀ a₁:ℝ}{g:ℝ→ℂ}{v:ℂ}(hv:v∈𝔻)(hpa:p v=D.ψ (A.H x))
    (hg:ContinuousOn g (Ioo 0 1))(hgm:MapsTo g (Ioo 0 1) 𝔻)
    (hPhys:∀t∈Ioo (0:ℝ) 1,A.Q (D.φ (p (g t)))=
      physicalStrip hd c (actualRayLoopPotential t,actualRayLoopAngle a₀ a₁ t))
    (hEnd:Tendsto g (𝓝[<]1) (𝓝 v))(hRay:a₁∈landingAngles d hd c x)
    {t₀:ℝ}(ht₀:t₀∈Ioo 0 1)(hStart:g t₀∈l '' S Q.h):
    (∀t∈Ioo (0:ℝ) 1,g t∈l '' S Q.h)∧
    RelativeOuterAccessLift p Q.P Q.h (D.ψ∘A.H∘landedPhysicalRay hd c x a₁) v l:=by
  have hCap:∀t∈Ioo 0 1,p (g t)∈𝔻\D.ψ '' A.C:=by
    intro t ht
    apply actual_auxiliary_filled_cap_avoid hd A D hKG hp hZD (hgm ht)
    rw[hPhys _ ht,physicalStrip_green hd hc (actualRayLoopPotential_mem ht).1]
    exact (actualRayLoopPotential_mem ht).1
  obtain ⟨z,hz,hzEq⟩:=hStart
  have hAll:=actual_same_outer_lift_along_path hp Q hQZ hl hlm hle isPreconnected_Ioo hg hgm hCap ht₀ hz hzEq.symm
  refine ⟨hAll,?_⟩
  let f:=fun t:ℝ=>1-t
  have hFc:Continuous f:=continuous_const.sub continuous_id
  have hF:Tendsto f (𝓝[>]0) (𝓝[<]1):=by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · simpa[f] using hFc.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards[self_mem_nhdsWithin] with t ht;exact sub_lt_self _ ht
  let u:=g∘f
  have hUL:Tendsto u (𝓝[>]0) (𝓝 v):=hEnd.comp hF
  have hUf:∀ᶠ t:ℝ in 𝓝[>]0,f t∈Ioo 0 1:=hF (Ioo_mem_nhdsLT zero_lt_one)
  have hUP:∀ᶠ t:ℝ in 𝓝[>]0,u t∈𝔻∧A.Q (D.φ (p (u t)))=physicalStrip hd c (t,a₁):=by
    filter_upwards[Ioo_mem_nhdsGT (show (0:ℝ) < 1/3 by norm_num)] with t ht
    have hf:f t∈Ioo 0 1:=⟨by dsimp[f];linarith[ht.2],by dsimp[f];linarith[ht.1]⟩
    have hf2:(2/3:ℝ)≤f t:=by dsimp[f];linarith[ht.2]
    refine ⟨hgm hf,?_⟩
    change A.Q (D.φ (p (g (f t))))=_
    rw[hPhys _ hf,(actualRayLoop_end a₀ a₁ hf2).1,(actualRayLoop_end a₀ a₁ hf2).2]
    congr 1
    exact Prod.ext (by dsimp[f];ring) rfl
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

/-- Simple normalized strip cap with exact finite endpoint marks:
the actual Green rectangle gives injective PHYSICAL projection. -/
theorem actual_auxiliary_cap_literal_marks {d:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈multibrotSet d){a b:ℝ}(hab:a < b)(hb1:b < a+1)
    {h x y:ℝ}{P ρ:ℂ→ℂ}{ζ:ℝ→ℂ}
    (deck:∀z∈S h,P (z+1)=P z)
    (hζc:ContinuousOn ζ (Ioo 0 1))(hζm:MapsTo ζ (Ioo 0 1) (S h))
    (hζP:∀t∈Ioo (0:ℝ) 1,ρ (P (ζ t))=
      physicalStrip hd c (actualRayLoopPotential t,actualRayLoopAngle a b t))
    (hL:Tendsto ζ (𝓝[>]0) (𝓝 (x:ℂ)))(hR:Tendsto ζ (𝓝[<]1) (𝓝 (y:ℂ))):
    ∃γ:Path (x:ℂ) (y:ℂ),(∀t∈Ioo (0:I) 1,γ t=ζ (t:ℝ))∧
      (∀t∈Ioo (0:I) 1,γ t∈S h)∧InjOn (P∘γ) (Ioo (0:I) 1):=by
  let γ:=Path.ofContinuousOnIoo one_pos hζc hL hR
  have he:∀t∈Ioo (0:I) 1,γ t=ζ (t:ℝ):=by
    intro t ht
    simpa[γ,AffineMap.lineMap_apply_ring] using
      (Path.ofContinuousOnIoo_apply_of_mem_Ioo (show (0:ℝ) < 1 from one_pos) hζc hL hR ht)
  refine ⟨γ,he,fun t ht=>(he t ht).symm ▸ hζm ht,?_⟩
  intro t ht s hs hEq
  apply Subtype.ext
  have h1:=congrArg ρ hEq
  change ρ (P (γ t))=ρ (P (γ s)) at h1
  rw[he _ ht,he _ hs,hζP _ ht,hζP _ hs] at h1
  exact actual_physical_ray_loop_injective hd hc hab hb1 ht hs h1

end GeneralMultibrot.ActualNormalizedFilledEnd
