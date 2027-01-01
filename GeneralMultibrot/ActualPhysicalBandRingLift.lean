/- One common literal ordinary annular lift of a whole physical
angular band, including both boundary rays. The integer sheet is
chosen once on the entire convex domain and cannot be reselected
independently for different accesses. -/
module
public import GeneralMultibrot.ActualCharacteristicPhysicalBand
public import GeneralMultibrot.ActualFullReservoirPetalMark
public import GeneralMultibrot.ActualUnivalentImageFullRing
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.UnboundedMotionLiftCompare
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2100000

theorem actual_physical_band_common_ring_lift {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {W Q:Set ℂ}(A:RingCoordinates W Q)(hW:IsOpen W)(hQ:IsCompact Q)
    (hQG:Q⊆filledJuliaSet d c){H α β:ℝ}(hH:0<H)(hαβ:α≤β)
    (hBand:physicalRayBand hd c H α β⊆W):
    ∃V:ℝ×ℝ→ℂ,
      ContinuousOn V (Icc α β×ˢIoo 0 H)∧MapsTo V (Icc α β×ˢIoo 0 H) (S A.h)∧
      ∀z∈Icc α β×ˢIoo 0 H,A.P (V z)=physicalStrip hd c (z.2,z.1):=by
  let D:=Icc α β×ˢIoo 0 H
  let g:ℝ×ℝ→ℂ:=fun z=>physicalStrip hd c (z.2,z.1)
  have hD:Convex ℝ D:=(convex_Icc _ _).prod (convex_Ioo _ _)
  have hgc:ContinuousOn g D:= (continuousOn_physicalStrip hd hc).comp
    (show Continuous (fun z:ℝ×ℝ=>(z.2,z.1)) by fun_prop).continuousOn (fun _ hz=>hz.2.1)
  have hgm:MapsTo g D (W\Q):=by
    intro z hz
    have hE:g z∈physicalRayBand hd c H α β:=⟨(z.2,z.1),⟨hz.2,hz.1⟩,rfl⟩
    refine ⟨hBand hE,?_⟩
    intro h
    exact (actual_physical_ray_band_height hd hc _ hE).1.ne' (greenPotential_zero_of_mem_filled hd (hQG h))
  let z₀:ℝ×ℝ:=(α,H/2)
  have hz₀:z₀∈D:=⟨left_mem_Icc.2 hαβ,half_pos hH,half_lt_self hH⟩
  obtain ⟨a,ha,haP⟩:=A.chart.af.surj _ (hgm hz₀)
  let P:=A.P ∘ ds A.h
  have hp:Univ (W\Q) P:=actual_end_disk_cover A.chart.af
  have hb:cs A.h a∈ball 0 1:=cs_mem A.chart.af.h_pos ha
  obtain ⟨J,Jc,Jm,Je,_⟩:=actual_lift_convex hp (hW.sdiff hQ.isClosed) hD hgc hgm hz₀ hb
    (by change A.P (ds A.h (cs A.h a))=g z₀;rw[ds_cs A.chart.af.h_pos ha,haP])
  exact ⟨ds A.h∘J,(ds_diff A.h).continuousOn.comp Jc Jm,
    fun z hz=>ds_mem A.chart.af.h_pos (Jm hz),Je⟩

theorem actual_physical_band_ring_lift_lower_approach {d:ℕ}(hd:2≤d){c v:ℂ}
    {W Q:Set ℂ}(A:RingCoordinates W Q){H α β θ:ℝ}(hH:0<H)
    (hθ:θ∈GeneralMultibrot.ActualRayReturnOrder.landingAngles d hd c v)(hv:v∈Q)
    (hθI:θ∈Icc α β){V:ℝ×ℝ→ℂ}
    (hVm:MapsTo V (Icc α β×ˢIoo 0 H) (S A.h))
    (hVP:∀z∈Icc α β×ˢIoo 0 H,A.P (V z)=physicalStrip hd c (z.2,z.1)):
    ∀ε>0,∀ᶠ t:ℝ in 𝓝[>]0,(V (θ,t)).im<ε:=by
  have hV:∀ᶠ t:ℝ in 𝓝[>]0,V (θ,t)∈S A.h:=
    (show ∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 H from Ioo_mem_nhdsGT hH).mono fun _ ht=>hVm ⟨hθI,ht⟩
  have hP:Tendsto (fun t:ℝ=>A.P (V (θ,t))) (𝓝[>]0) (𝓝 v):=by
    have hL:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 v):=by
      simp only[GeneralMultibrot.ActualOrbitPortraitUnlink.physicalStrip_eq_angle_ray];exact hθ
    exact hL.congr' ((show ∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 H from Ioo_mem_nhdsGT hH).mono
      fun _ ht=>(hVP _ ⟨hθI,ht⟩).symm)
  exact actual_ring_lift_low_of_project_to_hole A hV (fun O hO=>hP.eventually (mem_nhdsSet_iff_forall.1 hO v hv))

end GeneralMultibrot.ActualNormalizedFilledEnd
