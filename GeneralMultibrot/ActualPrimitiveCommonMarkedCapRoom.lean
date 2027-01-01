/- The larger output is compared after actual restriction to the
smaller fixed Tan cap. Its marked source cap remains inside that
smaller domain by actual joint QC convergence on a fixed compact
model Green sublevel, not arbitrary per-sample domain choices.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatingJointLimits
public import GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ExteriorCovering
namespace GeneralMultibrot.ActualPrimitiveCommonMarkedCapRoom
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem actual_common_marked_cap_room
    {d:ℕ}(hd:2≤d){y:ℂ}{H:ℂ≃ₜℂ}
    {J:ℕ→ℂ≃ₜℂ}(hJ:∀z,Joint (fun j=>⇑(J j)) H z)
    {l e:ℝ}(hle:l<e):
    ∀ᶠ j in atTop,∀z,greenPotential d y z≤l→
      J j z∈{w:ℂ|matedGreen d y H w<e}:=by
  let K:={z:ℂ|greenPotential d y z≤l}
  have hK:IsCompact K:=by
    have he:K={z:ℂ|greenPotential d y z∈Icc 0 l}:=by
      ext z;exact ⟨fun hz=>⟨greenPotential_nonneg d hd y z,hz⟩,fun hz=>hz.2⟩
    rw[he]
    exact isCompact_greenSet hd y isCompact_Icc
  let W:={w:ℂ|matedGreen d y H w<e}
  have hW:IsOpen W:=isOpen_lt (matedGreen_continuous hd y H) continuous_const
  -- Joint, not pointwise, yields uniform compact inclusion.
  have hAll:∀ᶠ j in atTop,∀z∈K,J j z∈W:=by
    suffices hall : ∀ᶠ q : ℕ × ℂ in (atTop ×ˢ 𝓝ˢ K), J q.1 q.2 ∈ W from
      hall.curry.mono fun j hj => fun w hw => hj.self_of_nhdsSet w hw
    rw [hK.prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]
    intro z hz
    have hzW:H z∈W:=by
      change greenPotential d y (H.symm (H z))<e
      rw[H.symm_apply_apply]
      exact hz.trans_lt hle
    exact (hJ z).eventually_mem (hW.mem_nhds hzW)
  exact hAll
end GeneralMultibrot.ActualPrimitiveCommonMarkedCapRoom
