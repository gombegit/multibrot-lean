/- Actual jointly holomorphic return on an entire chosen compact
physical lower Green subdomain of the same mated reference.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedEnclosedDomain
public import GeneralMultibrot.ActualPrimitiveMatedCompactContourRecovery
public import GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
public import GeneralMultibrot.UnboundedEquipotentialRiemann
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open TauCeti TauCeti.Contour GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ExteriorCovering GeneralMultibrot.UnboundedEquipotentialRiemann
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedEnclosedDomain
open GeneralMultibrot.ActualPrimitiveMatedCompactContourRecovery
namespace GeneralMultibrot.ActualPrimitiveFixedUniformPhysicalContour
set_option autoImplicit false
set_option maxHeartbeats 6000000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]

theorem actual_fixed_uniform_physical_contour
    {d:ℕ}(hd:2≤d){a:ℂ}(ha:a∈multibrotSet d)(R:ℂ≃ₜℂ)
    {b c h l:ℝ}(hh:0<h)(hhb:h<b)(hbc:b≤c)
    (hcl:c/(d:ℝ)<l)(hlh:l<h)
    {W:Set ℂ}(hWLow:closure W⊆{z|matedGreen d a R z≤l}):
    ∃γ:ℝ→ℂ,ContDiff ℝ 1 γ∧γ 0=γ (2*Real.pi)∧
      (∀s∈Icc 0 (2*Real.pi),matedGreen d a R (γ s)∈Ioo (c/(d:ℝ)) h)∧
      (∀s∈Icc 0 (2*Real.pi),∀z∈closure W,γ s≠z)∧
      ∀z∈W,windingNumber γ 0 (2*Real.pi) z=1:=by
  let t:=matedGreen d a R
  let Q:=conjugateIter d a R
  let L:={z:ℂ|t z∈Icc 0 (c/(d:ℝ))∪Icc b c}
  let V:={z:ℂ|t z<h}
  let u:=(l+h)/2
  let U:={z:ℂ|t z<u}
  let K:={z:ℂ|t z≤l}
  have hdR:0<(d:ℝ):=by positivity
  have hc0:0<c:=hh.trans (hhb.trans_le hbc)
  have hl:0<l:=(div_pos hc0 hdR).trans hcl
  have hlu:l<u:=by dsimp[u];linarith
  have huh:u<h:=by dsimp[u];linarith
  have hu:0<u:=hl.trans hlu
  have hK:IsCompact K:=by
    have he:K={z:ℂ|t z∈Icc 0 l}:=by
      ext z;exact ⟨fun hz=>⟨matedGreen_nonneg hd a R z,hz⟩,fun hz=>hz.2⟩
    rw[he]
    exact isCompact_matedGreenSet hd a R isCompact_Icc
  have hUo:IsOpen U:=isOpen_lt (matedGreen_continuous hd a R) continuous_const
  have hUs:IsSimplyConnected U:=R.symm.isSimplyConnected_preimage.mpr
    (actual_green_sublevel_properties hd ha hu).2.1
  have hVs:IsSimplyConnected V:=R.symm.isSimplyConnected_preimage.mpr
    (actual_green_sublevel_properties hd ha hh).2.1
  have hVo:IsOpen V:=isOpen_lt (matedGreen_continuous hd a R) continuous_const
  have hProper:U≠univ:=by
    have hk:IsCompact {z:ℂ|t z∈Icc 0 u}:=isCompact_matedGreenSet hd a R isCompact_Icc
    intro he
    apply hk.ne_univ
    apply univ_subset_iff.mp
    intro z hz
    have hz':z∈U:=he.symm ▸ hz
    exact ⟨matedGreen_nonneg hd a R z,(show t z<u from hz').le⟩
  have hz₀:R 0∈K:=by
    change t (R 0)≤l
    simp only[t,matedGreen,R.symm_apply_apply,greenPotential_zero_of_mem hd ha]
    exact hl.le
  obtain ⟨γ,B,hγ,hEnd,hBo,hKB,hBU,hBand,hWind⟩:=
    actual_smooth_enclosed_domain hUo hUs hProper hK
      (fun z hz=>lt_of_le_of_lt hz hlu) hz₀
  refine ⟨γ,hγ,hEnd,?_,?_,?_⟩
  · intro s hs
    have hs:=hBand s
    exact ⟨hcl.trans (lt_of_not_ge hs.2),(show t (γ s)<u from hs.1.1).trans huh⟩
  · intro s hs z hz he
    exact (hBand s).1.2 (he ▸ hKB (hWLow hz))
  · intro z hz
    exact hWind z (hKB (hWLow (subset_closure hz)))
end GeneralMultibrot.ActualPrimitiveFixedUniformPhysicalContour
