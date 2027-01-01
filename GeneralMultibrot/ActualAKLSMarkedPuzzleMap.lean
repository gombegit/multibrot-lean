/- A globally normalized marked homeomorphism really transports
completed puzzle cuts, the closed Green cap and every true
connected puzzle component.  No local connectivity premise. -/
module
public import GeneralMultibrot.ActualAKLSMarkedRayLift

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualAKLSMarkedRayLift
open GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualFinitePuzzleSampleCompleteness
namespace GeneralMultibrot.ActualAKLSMarkedPuzzleMap
set_option maxHeartbeats 3500000

/-- Exact exterior marking maps the open high exterior onto the
entire corresponding target, by actual Böttcher inverse coordinates. -/
theorem actual_exteriorMark_high_image {d:ℕ}(hd:2≤d)
    {a c:ℂ}(ha:a∈multibrotSet d)(hc:c∈multibrotSet d)
    {s:ℝ}(hs:0<s){H:ℂ→ℂ}(hExt:ExteriorMark d hd a c s H):
    H '' {z:ℂ|s<greenPotential d a z}={w:ℂ|s<greenPotential d c w}:=by
  let C:=globalChart d hd
  have haD(z:ℂ)(hz:s<greenPotential d a z):(a,z)∈dynamicalDomain d:=by
    change greenPotential d a 0<greenPotential d a z
    rw [greenPotential_zero_of_mem hd ha]
    exact hs.trans hz
  have hcD(z:ℂ)(hz:0<greenPotential d c z):(c,z)∈dynamicalDomain d:=by
    change greenPotential d c 0<greenPotential d c z
    rw [greenPotential_zero_of_mem hd hc];exact hz
  have hG(z:ℂ)(hz:s<greenPotential d a z):
      greenPotential d c (H z)=greenPotential d a z:=by
    have h:=congrArg norm (hExt z hz).2
    rw [show ‖globalPhi d hd c (H z)‖=Real.exp (greenPotential d c (H z)) from C.phi_norm _ (hcD _ (hExt z hz).1),
      show ‖globalPhi d hd a z‖=Real.exp (greenPotential d a z) from C.phi_norm _ (haD z hz)] at h
    exact Real.exp_injective h
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    change s<greenPotential d c (H z)
    rwa [hG _ hz]
  · intro hw
    let v:=globalPhi d hd c w
    have hwD:=hcD w (hs.trans hw)
    have hv:(a,v)∈dynamicalRound d:=by
      change Real.exp (greenPotential d a 0)<‖v‖
      rw [greenPotential_zero_of_mem hd ha,show ‖v‖=Real.exp (greenPotential d c w) from C.phi_norm _ hwD]
      exact Real.exp_lt_exp.2 (hs.trans hw)
    let z:=globalChi d hd a v
    have hzD:=C.chi_maps _ hv
    have he:globalPhi d hd a z=v:=C.phi_chi _ hv
    have hzn:=C.phi_norm _ hzD
    change ‖globalPhi d hd a z‖=Real.exp (greenPotential d a z) at hzn
    rw [he,show ‖v‖=Real.exp (greenPotential d c w) from C.phi_norm _ hwD] at hzn
    have hz:s<greenPotential d a z:=by rw [←Real.exp_injective hzn];exact hw
    have hHz:=hcD (H z) (hExt z hz).1
    refine ⟨z,hz,?_⟩
    calc H z=globalChi d hd c (globalPhi d hd c (H z)):=(C.chi_phi _ hHz).symm
         _=globalChi d hd c (globalPhi d hd c w):=by rw [(hExt z hz).2,he]
         _=w:=C.chi_phi _ hwD

theorem actual_high_green_closure {d:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈multibrotSet d){s:ℝ}(hs:0<s):
    closure {z:ℂ|s<greenPotential d c z}={z:ℂ|s≤greenPotential d c z}:=by
  have hGc:Continuous (greenPotential d c):=(continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hSub:{z:ℂ|s<greenPotential d c z}⊆{z:ℂ|s≤greenPotential d c z}:=fun _ hz=>(show s<greenPotential d c _ from hz).le
  apply subset_antisymm (closure_minimal hSub (isClosed_le continuous_const hGc))
  intro z hz
  by_cases h:s<greenPotential d c z
  · exact subset_closure h
  have he:greenPotential d c z=s:=le_antisymm (le_of_not_gt h) hz
  obtain ⟨u,hu,hzRay⟩:=exists_actual_ray_of_positive_green hd hc (hs.trans_le hz)
  let X:=rayPt (fun p=>globalChi d hd p.1 p.2) c u
  have hXs:X s=z:=by
    rw [←he]
    exact hzRay
  have hLim:Tendsto X (𝓝[>]s) (𝓝 z):=by
    rw [←hXs]
    exact ((continuousOn_ray hd (globalChart d hd) hc hu).continuousAt
      (Ioi_mem_nhds hs)).tendsto.mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto hLim (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change s<greenPotential d c (X t)
    rw [show greenPotential d c (X t)=t from ray_green hd (globalChart d hd) hc hu (hs.trans ht)]
    exact ht)

theorem actual_exteriorMark_cap_image {d:ℕ}(hd:2≤d)
    {a c:ℂ}(ha:a∈multibrotSet d)(hc:c∈multibrotSet d)
    {s:ℝ}(hs:0<s)(H:ℂ≃ₜℂ)(hExt:ExteriorMark d hd a c s H):
    H '' {z:ℂ|greenPotential d a z<s}={w:ℂ|greenPotential d c w<s}:=by
  have h:=actual_exteriorMark_high_image hd ha hc hs hExt
  have hCl:H '' {z:ℂ|s≤greenPotential d a z}={w:ℂ|s≤greenPotential d c w}:=by
    rw [←actual_high_green_closure hd ha hs,←actual_high_green_closure hd hc hs,H.image_closure,h]
  have hComp:=congrArg (fun V:Set ℂ=>Vᶜ) hCl
  rw [←H.image_compl] at hComp
  simpa only [compl_setOf,not_le] using hComp

/-- Real marked rays, completed by their actual landing limits. -/
theorem actual_marked_complete_ray_image {d:ℕ}(hd:2≤d)
    {a c:ℂ}{A:Set ℂ}(H:ℂ≃ₜℂ)(hMark:exactRayMark d hd a c A H):
    H '' completeRaySet hd a A=completeRaySet hd c A:=by
  ext w
  constructor
  · rintro ⟨z,⟨u,hu,⟨t,ht,rfl⟩|hz⟩,rfl⟩
    · exact ⟨u,hu,Or.inl ⟨t,ht,(hMark u hu t ht).symm⟩⟩
    · refine ⟨u,hu,Or.inr ?_⟩
      apply (H.continuous.continuousAt.tendsto.comp hz).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hMark u hu t ht
  · rintro ⟨u,hu,⟨t,ht,rfl⟩|hw⟩
    · exact ⟨_,⟨u,hu,Or.inl ⟨t,ht,rfl⟩⟩,hMark u hu t ht⟩
    · refine ⟨H.symm w,⟨u,hu,Or.inr ?_⟩,H.apply_symm_apply w⟩
      apply (H.symm.continuous.continuousAt.tendsto.comp hw).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      change H.symm (rayPt _ c u t)=rayPt _ a u t
      rw [←hMark u hu t ht,H.symm_apply_apply]

theorem actual_marked_puzzle_region_image {d:ℕ}(hd:2≤d)
    {a c:ℂ}(ha:a∈multibrotSet d)(hc:c∈multibrotSet d)
    {s:ℝ}(hs:0<s){A:Set ℂ}(H:ℂ≃ₜℂ)
    (hExt:ExteriorMark d hd a c s H)(hMark:exactRayMark d hd a c A H):
    H '' puzzleRegion hd a A s=puzzleRegion hd c A s:=by
  unfold puzzleRegion
  rw [image_diff H.injective,actual_exteriorMark_cap_image hd ha hc hs H hExt,
    actual_marked_complete_ray_image hd H hMark]

theorem actual_marked_puzzle_component_image {d:ℕ}(hd:2≤d)
    {a c:ℂ}(ha:a∈multibrotSet d)(hc:c∈multibrotSet d)
    {s:ℝ}(hs:0<s){A:Set ℂ}(H:ℂ≃ₜℂ)
    (hExt:ExteriorMark d hd a c s H)(hMark:exactRayMark d hd a c A H)
    {z:ℂ}(hz:z∈puzzleRegion hd a A s):
    H '' connectedComponentIn (puzzleRegion hd a A s) z=
      connectedComponentIn (puzzleRegion hd c A s) (H z):=by
  rw [H.image_connectedComponentIn hz,actual_marked_puzzle_region_image hd ha hc hs H hExt hMark]

end GeneralMultibrot.ActualAKLSMarkedPuzzleMap
