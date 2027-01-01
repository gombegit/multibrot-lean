/- A true ordinary dynamical ray landing on the compact actual
inflated bush supplies a genuine simple landed comparison path.
Choose its positive height small enough for the actual original
local ring neighborhood; all positive points are outside filled
Julia by the literal Green height. -/
module
public import GeneralMultibrot.ActualDLReferenceRayArm
public import GeneralMultibrot.CanonicalActualIntrinsicEndIndices
@[expose] public section
open Set Function Filter Topology Complex Metric unitInterval
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualDLReferenceRayArm GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalSectorSeparation
noncomputable section
open GeneralMultibrot.ActualOrbitPortraitUnlink (physicalStrip_eq_angle_ray)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1400000

theorem actual_H4_landed_marker_ray_access {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {K U:Set ℂ}{φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)(hK:IsCompact K)(hKG:K⊆filledJuliaSet d c)
    (hU:IsOpen U){p:ℂ}(hp:p∈K)(hpU:p∈U){A:ℝ}(hA:A∈landingAngles d hd c p):
    ∃H:ℝ,∃hH:0<H,∃q:ℂ,‖q‖=1∧
      let Λ:=heightRayPath (hd:=hd) hc hH
        (show Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 p) from by simp only[physicalStrip_eq_angle_ray];exact hA)
      (∀t:I,0<t→Λ t∈U\K)∧InjOn Λ (Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩)∧
      Tendsto (θ∘Λ.extend) (𝓝[>] (0:ℝ)) (𝓝 q):=by
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 p):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hRay:∀ᶠ t:ℝ in 𝓝[>] 0,physicalStrip hd c (t,A)∈U:=hAL.eventually (hU.mem_nhds hpU)
  obtain ⟨ε,hε,hSmall⟩:=mem_nhdsGT_iff_exists_Ioo_subset.1 hRay
  let H:=ε/2
  have hH:0<H:=half_pos hε
  let Λ:=heightRayPath (hd:=hd) hc hH hAL
  have hG(t:I):greenPotential d c (Λ t)=H*(t:ℝ):=completedRay_green hd hc hAL _ (mul_nonneg hH.le t.2.1)
  have hMap:∀t:I,0<t→Λ t∈U\K:=by
    intro t ht
    have hgt:0<H*(t:ℝ):=mul_pos hH ht
    have hlt:H*(t:ℝ)<ε:=(mul_le_mul_of_nonneg_left t.2.2 hH.le).trans_lt (by rw [mul_one]; exact half_lt_self hε)
    refine ⟨?_,fun h=>?_⟩
    · change completedRay hd c A p (H*(t:ℝ))∈U
      rw [completedRay,extendLanding,ite_eq_left hgt]
      exact hSmall ⟨hgt,hlt⟩
    · have he:=greenPotential_zero_of_mem_filled hd (hKG h)
      rw [hG] at he
      exact hgt.ne' he
  have hInj:InjOn Λ (Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩):=by
    intro t _ u _ he
    have hh:=congrArg (greenPotential d c) he
    rw [hG,hG] at hh
    exact Subtype.ext (mul_left_cancel₀ hH.ne' hh)
  obtain ⟨q,hq,hL⟩:=actual_completed_gap_start_phase E hK Λ hp (fun t ht=>(hMap t ht.1).2)
  exact ⟨H,hH,q,hq,hMap,hInj,hL⟩

end GeneralMultibrot.ActualDLRealAttachment
