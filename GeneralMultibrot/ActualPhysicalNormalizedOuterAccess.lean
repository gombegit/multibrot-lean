/- Every genuine external ray landing on the old dividing point
gives an actual normalized outer access. Its source path under the
old return is the literal rescaled physical ray in the coherent
filled source chart, NOT an independently selected root. -/
module
public import GeneralMultibrot.ActualMarkedReturnPhysicalGerm
public import GeneralMultibrot.ActualNormalizedParentOuterGeometry
public import GeneralMultibrot.ActualRayStripPullback
public import GeneralMultibrot.ActualDynamicalRaySectors
public import GeneralMultibrot.ActualOrbitPortraitUnlink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualOrbitPortraitUnlink
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2900000

def landedPhysicalRay {d:ℕ}(hd:2≤d)(c a:ℂ)(θ:ℝ)(t:ℝ):ℂ:=
  if t=0 then a else physicalStrip hd c (t,θ)

theorem actual_landed_physical_ray_continuous {d:ℕ}(hd:2≤d){c a:ℂ}(hc:c∈multibrotSet d)
    {θ:ℝ}(hθ:θ∈landingAngles d hd c a){ε:ℝ}(hε:0<ε):
    ContinuousOn (landedPhysicalRay hd c a θ) (Ico 0 ε):=by
  have ht:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>] 0) (𝓝 a):=by
    simpa only[physicalStrip_eq_angle_ray,landingAngles,mem_ofPred_eq] using hθ
  let γ:=landedPhysicalRay hd c a θ
  have hL:Tendsto γ (𝓝[>] 0) (𝓝 a):=ht.congr' (by
    filter_upwards[self_mem_nhdsWithin] with t ht
    simp[γ,landedPhysicalRay,ne_of_gt (show 0<t from ht)])
  intro t ht'
  rcases ht'.1.eq_or_lt with rfl|hpos
  · have hCW:ContinuousWithinAt γ (Ioo 0 ε) 0:=by
      rw[ContinuousWithinAt,nhdsWithin_Ioo_eq_nhdsGT hε]
      simpa[γ,landedPhysicalRay] using hL
    have hI:insert (0:ℝ) (Ioo 0 ε)=Ico 0 ε:=by
      ext t; simp only[mem_insert_iff,mem_Ioo,mem_Ico];constructor
      · rintro (rfl|h);exact ⟨le_rfl,hε⟩;exact ⟨h.1.le,h.2⟩
      · intro h;rcases h.1.eq_or_lt with H|H;exact Or.inl H.symm;exact Or.inr ⟨H,h.2⟩
    rw[←hI]
    exact continuousWithinAt_insert_self.2 hCW
  · have hCI:ContinuousOn (fun t:ℝ=>physicalStrip hd c (t,θ)) (Ioi 0):=
      (continuousOn_physicalStrip hd hc).comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht=>ht)
    have hC:ContinuousWithinAt (fun t:ℝ=>physicalStrip hd c (t,θ)) (Ioi 0) t:=hCI t hpos
    have hAt:ContinuousAt (fun t:ℝ=>physicalStrip hd c (t,θ)) t:=
      hC.continuousAt (Ioi_mem_nhds hpos)
    have hEq:γ=ᶠ[𝓝 t] fun s=>physicalStrip hd c (s,θ):=by
      filter_upwards[Ioi_mem_nhds hpos] with s hs
      simp[γ,landedPhysicalRay,ne_of_gt hs]
    exact (hAt.congr hEq.symm).continuousWithinAt

theorem actual_normalized_physical_outer_access {d:ℕ}(hd:2≤d){c a:ℂ}
    (hc:c∈multibrotSet d){Y K:Set ℂ}(B:FilledEnd Y K)
    (hK:K⊆filledJuliaSet d c)(ha:a∈K){b:ℂ}(D:DiskCoordinates B.D b)
    {θ:ℝ}(hθ:θ∈landingAngles d hd c a):
    let γ:=D.ψ∘B.H∘landedPhysicalRay hd c a θ
    let T:=D.ψ '' (B.H '' K)
    ∃ε>0,ContinuousOn γ (Ico 0 ε)∧γ 0=D.ψ (B.H a)∧
      MapsTo γ (Ioo 0 ε) (ball (0:ℂ) 1\T):=by
  intro γ T
  have hL:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>] 0) (𝓝 a):=by
    simpa only[physicalStrip_eq_angle_ray,landingAngles,mem_ofPred_eq] using hθ
  obtain ⟨ε,hε,hEv⟩:=mem_nhdsGT_iff_exists_Ioo_subset.1 (hL (B.Vjordan.isOpen.mem_nhds (B.KV ha)))
  have hMap:MapsTo (landedPhysicalRay hd c a θ) (Ico 0 ε) B.V:=by
    intro t ht
    rcases ht.1.eq_or_lt with rfl|hp
    · simpa[landedPhysicalRay] using B.KV ha
    · simpa[landedPhysicalRay,ne_of_gt hp] using hEv ⟨hp,ht.2⟩
  have hBmap:MapsTo B.H B.V B.D:=fun w hw=>B.HV (mem_image_of_mem _ hw)
  have hC:ContinuousOn γ (Ico 0 ε):=
    D.ψd.continuousOn.comp (B.H.continuous.continuousOn.comp (actual_landed_physical_ray_continuous hd hc hθ hε) hMap)
      (hBmap.comp hMap)
  refine ⟨ε,hε,hC,by simp[γ,landedPhysicalRay],?_⟩
  intro t ht
  have hv:physicalStrip hd c (t,θ)∈B.V:=hEv ht
  have hwD:B.H (physicalStrip hd c (t,θ))∈B.D:=hBmap hv
  have he:γ t=D.ψ (B.H (physicalStrip hd c (t,θ))):=by simp[γ,landedPhysicalRay,ne_of_gt ht.1]
  rw[he]
  refine ⟨D.ψb.mapsTo hwD,?_⟩
  rintro ⟨z,⟨w,hw,rfl⟩,hEq⟩
  have hW:B.H w∈B.D:=B.CD (B.HC ▸ mem_image_of_mem _ hw)
  have hSame:=B.H.injective (D.ψb.injOn hW hwD hEq)
  have hG:=greenPotential_zero_of_mem_filled hd (hK hw)
  rw[hSame,physicalStrip_green hd hc ht.1] at hG
  exact ht.1.ne' hG

end GeneralMultibrot.ActualNormalizedFilledEnd
