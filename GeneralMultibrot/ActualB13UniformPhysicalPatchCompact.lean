/- Fixed compact physical control for all finite original QC
comparisons. True high Böttcher equality for G>=1 transports
the full closed original Green sublevels at any fixed H>=1.
The two fixed hybrid charts then give compact source/target
control, independent of the final horizon or chosen ray count.
No transport of a little Julia continuum is inferred. -/
module
public import GeneralMultibrot.ActualB13PhysicalRayGraphImage
public import GeneralMultibrot.ActualB13ChooseOuterReferencePoint
public import GeneralMultibrot.ExternalRaySegmentShrink
public import GeneralMultibrot.ActualCoLandingPeriod
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ExternalRaySegmentShrink
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2300000

def physicalGreenCap (d:ℕ)(c:ℂ)(H:ℝ):Set ℂ:={z|greenPotential d c z≤H}

theorem actual_physical_green_cap_compact {d:ℕ}(hd:2≤d)(c:ℂ)(H:ℝ):
    IsCompact (physicalGreenCap d c H):=compact_dynamical_green_sublevel hd c H

theorem actual_physical_closed_green_cap_transfer {d:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (Q:ℂ≃ₜℂ)
    (hOuter:∀t≥(1:ℝ),∀θ:ℝ,Q (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    {H:ℝ}(hH:1≤H):
    Q '' physicalGreenCap d a H=physicalGreenCap d b H:=by
  have hHigh:∀u:ℂ,‖u‖=1→∀t≥(1:ℝ),Q (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b u t:=by
    intro u hu t ht
    obtain ⟨θ,hθ⟩:=ActualCoLandingPeriod.exists_real_angle hu
    simpa[directPhysicalStrip,hθ] using hOuter t ht θ
  have hImage(t:ℝ)(ht:1≤t):Q '' {z:ℂ|t≤greenPotential d a z}={z:ℂ|t≤greenPotential d b z}:=
    actual_high_region_image_from_true_rays hd ha hb Q one_pos ht hHigh
  apply subset_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    by_contra hBad
    change greenPotential d a z≤H at hz
    change ¬greenPotential d b (Q z)≤H at hBad
    have hBad' := lt_of_not_ge hBad
    let t:=greenPotential d b (Q z)
    have hQt:Q z∈{v:ℂ|t≤greenPotential d b v}:=by
      change greenPotential d b (Q z)≤greenPotential d b (Q z)
      exact le_rfl
    rw[←hImage t (hH.trans hBad'.le)] at hQt
    obtain ⟨w,hw,hEq⟩:=hQt
    have hW:w=z:=Q.injective hEq
    subst w
    exact (not_lt_of_ge hz) (hBad'.trans_le hw)
  · intro w hw
    let z:=Q.symm w
    refine ⟨z,?_,Q.apply_symm_apply w⟩
    by_contra hBad
    change greenPotential d b w≤H at hw
    change ¬greenPotential d a z≤H at hBad
    have hBad' := lt_of_not_ge hBad
    let t:=greenPotential d a z
    have hz:z∈{v:ℂ|t≤greenPotential d a v}:=by
      change greenPotential d a z≤greenPotential d a z
      exact le_rfl
    have hIn:Q z∈{v:ℂ|t≤greenPotential d b v}:=hImage t (hH.trans hBad'.le) ▸ mem_image_of_mem Q hz
    rw[show Q z=w from Q.apply_symm_apply _] at hIn
    exact (not_lt_of_ge hw) (hBad'.trans_le hIn)

theorem actual_fixed_hybrid_compact_image_pair {d:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (Ja Jb:ℂ≃ₜℂ){H:ℝ}(hH:1≤H):
    let Ca:=Ja '' physicalGreenCap d a H
    let Cb:=Jb '' physicalGreenCap d b H
    IsCompact Ca∧IsCompact Cb∧
      ∀Q:ℂ≃ₜℂ,
      (∀t≥(1:ℝ),∀θ:ℝ,Q (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))→
      (Jb∘Q∘Ja.symm) '' Ca=Cb:=by
  intro Ca Cb
  refine ⟨(actual_physical_green_cap_compact hd a H).image Ja.continuous,
    (actual_physical_green_cap_compact hd b H).image Jb.continuous,?_⟩
  intro Q hQ
  have h:=actual_physical_closed_green_cap_transfer hd ha hb Q hQ hH
  change (Jb∘Q∘Ja.symm) '' (Ja '' physicalGreenCap d a H)=Jb '' physicalGreenCap d b H
  rw[←h]
  ext z
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨Q u,⟨u,hu,rfl⟩,by simp⟩
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨Ja u,⟨u,hu,rfl⟩,by simp⟩

theorem actual_compact_inside_fixed_green_cap {d:ℕ}(hd:2≤d)(a:ℂ)
    {K:Set ℂ}(hK:IsCompact K):
    ∃H:ℝ,1≤H ∧K⊆physicalGreenCap d a H:=by
  have hG:Continuous (greenPotential d a):=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  obtain ⟨R,hR⟩:=(hK.image hG).isBounded.subset_closedBall (0:ℝ)
  refine ⟨max 1 R,le_max_left _ _,fun z hz=>?_⟩
  have h:=mem_closedBall_zero_iff.1 (hR (mem_image_of_mem _ hz))
  change greenPotential d a z≤max 1 R
  exact (le_abs_self _).trans (h.trans (le_max_right _ _))

end GeneralMultibrot.ActualNormalizedFilledEnd
