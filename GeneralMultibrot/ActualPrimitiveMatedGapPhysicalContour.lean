/- Exact mated Green physical contour and support avoidance:
compact and simply connected hypotheses of the contour lemma
are discharged by actual dynamical Green sublevels, not guessed.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedSmoothContour
public import GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
public import GeneralMultibrot.UnboundedEquipotentialRiemann
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Classical Interval
open TauCeti TauCeti.Contour GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.ActualPrimitiveMatedSmoothContour
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.UnboundedEquipotentialRiemann
namespace GeneralMultibrot.ActualPrimitiveMatedGapPhysicalContour
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem actual_physical_mated_contour {d:ℕ}(hd:2≤d){a:ℂ}(ha:a∈multibrotSet d)
    (R:ℂ≃ₜℂ){b c h:ℝ}(hh:0<h)(hhb:h<b)(hbc:b≤c)(hcd:c<(d:ℝ)*h):
    let t:=matedGreen d a R
    let L:={z:ℂ|t z∈Icc 0 (c/(d:ℝ))∪Icc b c}
    let Q:=conjugateIter d a R
    ∃γ:ℝ→ℂ,ContDiff ℝ 1 γ ∧
      γ 0=γ (2*Real.pi) ∧ windingNumber γ 0 (2*Real.pi) (R 0)=1 ∧
      (∀s:ℝ,t (γ s)<h) ∧
      (∀s:ℝ,γ s∉L∧Q (γ s)∉L):=by
  dsimp only
  let t:=matedGreen d a R
  have hdR:0<(d:ℝ):=by positivity
  have hc0:0<c:=hh.trans (hhb.trans_le hbc)
  let l:= (2*(c/(d:ℝ))+h)/3
  let u:= ((c/(d:ℝ))+2*h)/3
  have hch:c/(d:ℝ)<h:=(div_lt_iff₀ hdR).2 (by rwa [mul_comm h])
  have hcl:c/(d:ℝ)<l:=by dsimp[l];linarith
  have hlu:l<u:=by dsimp[l,u];linarith
  have huh:u<h:=by dsimp[u];linarith
  have hl:0<l:=(div_pos hc0 hdR).trans hcl
  have hu:0<u:=hl.trans hlu
  have hK:IsCompact {z:ℂ|t z≤l}:=by
    have he:{z:ℂ|t z≤l}={z:ℂ|t z∈Icc 0 l}:=by
      ext z;exact ⟨fun hz=>⟨matedGreen_nonneg hd a R z,hz⟩,fun hz=>hz.2⟩
    rw[he]
    exact isCompact_matedGreenSet hd a R isCompact_Icc
  obtain ⟨hUo,hUs,hUb⟩:=actual_green_sublevel_properties hd ha hu
  have hSC:IsSimplyConnected {z:ℂ|t z<u}:=R.symm.isSimplyConnected_preimage.mpr hUs
  have hProper:{z:ℂ|t z<u}≠univ:=by
    have hk:IsCompact {z:ℂ|greenPotential d a z∈Icc 0 u}:=isCompact_greenSet hd a isCompact_Icc
    have hp:{z:ℂ|greenPotential d a z<u}≠univ:=by
      intro he
      apply hk.ne_univ
      apply univ_subset_iff.mp
      intro z hz
      have hz':greenPotential d a z<u:=show z ∈ {z:ℂ|greenPotential d a z<u} from he.symm ▸ hz
      exact ⟨greenPotential_nonneg d hd a z,hz'.le⟩
    intro he
    apply hp
    ext x
    constructor
    · intro _;exact mem_univ x
    · intro _
      have hx:R x∈{z:ℂ|t z<u}:=he.symm ▸ mem_univ _
      simpa[t,matedGreen] using hx
  have hzero:t (R 0)≤l:=by
    simp only[t,matedGreen,R.symm_apply_apply,greenPotential_zero_of_mem hd ha]
    exact hl.le
  obtain ⟨γ,hγ,hEnd,hBand,hWind⟩:=actual_mated_gap_contour
    (matedGreen_continuous hd a R) hK hlu hSC hProper hzero
  refine ⟨γ,hγ,hEnd,hWind,fun s=>(hBand s).2.trans huh,?_⟩
  intro s
  have hs:=hBand s
  have hslo:c/(d:ℝ)<t (γ s):=hcl.trans hs.1
  have hshi:t (γ s)<h:=hs.2.trans huh
  have him:c<(d:ℝ)*t (γ s):=by rw [mul_comm];exact (div_lt_iff₀ hdR).1 hslo
  refine ⟨?_,?_⟩
  · rintro (hLow|hHigh)
    · exact (not_le_of_gt hslo) hLow.2
    · exact (not_le_of_gt (hshi.trans hhb)) hHigh.1
  · rw [mem_setOf_eq, matedGreen_step hd]
    rintro (hLow|hHigh)
    · have hdc:c/(d:ℝ)≤c:=by
        apply (div_le_iff₀ hdR).2
        have h1:1≤(d:ℝ):=by exact_mod_cast (by omega:1≤d)
        nlinarith
      exact (not_le_of_gt him) (hLow.2.trans hdc)
    · exact (not_le_of_gt him) hHigh.2
end GeneralMultibrot.ActualPrimitiveMatedGapPhysicalContour
