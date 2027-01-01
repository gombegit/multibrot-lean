/-
Exact compact contour parameter region determined by the image of a
compact good rectangle of the actual partial biholomorphism. Contacts
in the rectangle are equivalent to literal real and vertical inverse
coordinates of that compact contour parameter region.
-/
module
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactness.Compact
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
namespace GeneralMultibrot.ActualALCompactChartContactParameters
set_option maxHeartbeats 1200000
set_option Elab.async false

/-- Every actual contact in the compact chart block is enumerated by
its real contour parameter in the compact true preimage of that block,
and conversely. A parameter whose image is in the interior of the
block and is not a contour endpoint is interior to the parameter set. -/
theorem actual_compact_chart_contact_parameters
    (Q:OpenPartialHomeomorph ℂ ℂ)(W:Set ℂ)(hW:IsCompact W)(hWS:W⊆Q.source)
    (Γ:ℝ→ℂ)(hΓ:Continuous Γ):
    let K:Set ℝ:=Icc 0 1∩Γ⁻¹'(Q '' W)
    let f:ℝ→ℝ:=fun u=>(Q.symm (Γ u)).re
    let z:ℝ→ℝ:=fun u=>(Q.symm (Γ u)).im
    IsCompact K∧ContinuousOn f K∧ContinuousOn z K∧
      (∀w∈W,Q w∈Γ '' Icc 0 1↔∃u∈K,f u=w.re∧z u=w.im)∧
      ∀u∈Ioo (0:ℝ) 1,Q.symm (Γ u)∈interior W→Γ u∈Q.target→u∈interior K:=by
  let K:Set ℝ:=Icc 0 1∩Γ⁻¹'(Q '' W)
  let f:ℝ→ℝ:=fun u=>(Q.symm (Γ u)).re
  let z:ℝ→ℝ:=fun u=>(Q.symm (Γ u)).im
  have hImg:IsCompact (Q '' W):=hW.image_of_continuousOn (Q.continuousOn.mono hWS)
  have hK:IsCompact K:=isCompact_Icc.inter_right (hImg.isClosed.preimage hΓ)
  have hQt:MapsTo Γ K Q.target:=by
    intro u hu
    obtain ⟨w,hw,he⟩:=hu.2
    exact he ▸ Q.map_source (hWS hw)
  have hInv:ContinuousOn (Q.symm∘Γ) K:=Q.continuousOn_symm.comp hΓ.continuousOn hQt
  refine ⟨hK,continuous_re.comp_continuousOn hInv,
    continuous_im.comp_continuousOn hInv,?_,?_⟩
  · intro w hw
    constructor
    · rintro ⟨u,hu,he⟩
      have huK:u∈K:=⟨hu,⟨w,hw,he.symm⟩⟩
      have hEq:Q.symm (Γ u)=w:=by rw [he,Q.left_inv (hWS hw)]
      exact ⟨u,huK,congrArg Complex.re hEq,congrArg Complex.im hEq⟩
    · rintro ⟨u,hu,hf,hz⟩
      have he:Q.symm (Γ u)=w:=Complex.ext hf hz
      refine ⟨u,hu.1,?_⟩
      have hInvEq:Q (Q.symm (Γ u))=Γ u:=Q.right_inv (hQt hu)
      rw [he] at hInvEq
      exact hInvEq.symm
  · intro u hu hInt hTarget
    let V:Set ℂ:=Q.target∩Q.symm⁻¹'interior W
    have hVo:IsOpen V:=Q.continuousOn_symm.isOpen_inter_preimage Q.open_target isOpen_interior
    let U:Set ℝ:=Ioo 0 1∩Γ⁻¹'V
    have hUo:IsOpen U:=isOpen_Ioo.inter (hVo.preimage hΓ)
    have hUK:U⊆K:=by
      intro v hv
      have hWv:Q.symm (Γ v)∈W:=interior_subset hv.2.2
      exact ⟨Ioo_subset_Icc_self hv.1,⟨Q.symm (Γ v),hWv,Q.right_inv hv.2.1⟩⟩
    exact (interior_maximal hUK hUo) ⟨hu,⟨hTarget,hInt⟩⟩

end GeneralMultibrot.ActualALCompactChartContactParameters
