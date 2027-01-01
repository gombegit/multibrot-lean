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
namespace GeneralMultibrot.ActualPrimitiveMatedCompactPhysicalRecovery
set_option autoImplicit false
set_option maxHeartbeats 6000000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]

theorem actual_mated_compact_physical_recovery
    {d:ℕ}(hd:2≤d){a:ℂ}(ha:a∈multibrotSet d)(R:ℂ≃ₜℂ)
    {b c h l:ℝ}(hh:0<h)(hhb:h<b)(hbc:b≤c)
    (hcl:c/(d:ℝ)<l)(hlh:l<h)
    {P:Set E}(hP:IsOpen P){p₀:E}(hp₀:p₀∈P)
    {W:Set ℂ}(hW:IsOpen W)(hWK:IsCompact (closure W))(hWne:W.Nonempty)
    (hWLow:closure W⊆{z|matedGreen d a R z≤l})
    (F:E→ℂ→ℂ)(D:E→ℂ≃ₜℂ)
    (hQ:DifferentiableOn ℂ (conjugateIter d a R) {z|matedGreen d a R z<h})
    (hF:AnalyticOnNhd ℂ (fun q:E × ℂ=>F q.1 q.2)
      (P×ˢ {z|matedGreen d a R z∈Icc 0 (c/(d:ℝ))∪Icc b c}ᶜ))
    (hD:∀p∈P,(⇑(D p):ℂ→ℂ)=F p)
    (hBase:∀z,F p₀ z=z)
    (hG:∀p∈P,DifferentiableOn ℂ ((D p)∘conjugateIter d a R∘(D p).symm)
      ((D p) '' {z|matedGreen d a R z<h})):
    ∃ε>0,ball p₀ ε⊆P∧
      AnalyticOnNhd ℂ (fun q:E × ℂ=>D q.1 (conjugateIter d a R ((D q.1).symm q.2)))
        (ball p₀ ε×ˢW):=by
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
  have hTrace(s:ℝ):γ s∈V∩Lᶜ∧Q (γ s)∈Lᶜ:=by
    have hs:=hBand s
    have hslo:c/(d:ℝ)<t (γ s):=hcl.trans (lt_of_not_ge hs.2)
    have hshi:t (γ s)<h:=(show t (γ s)<u from hs.1.1).trans huh
    have him:c<(d:ℝ)*t (γ s):=by rw [mul_comm];exact (div_lt_iff₀ hdR).1 hslo
    refine ⟨⟨hshi,?_⟩,?_⟩
    · rintro (hLow|hHigh)
      · exact (not_le_of_gt hslo) hLow.2
      · exact (not_le_of_gt (hshi.trans hhb)) hHigh.1
    · change t (Q (γ s))∉Icc 0 (c/(d:ℝ))∪Icc b c
      unfold t Q
      rw[matedGreen_step hd]
      rintro (hLow|hHigh)
      · have hdc:c/(d:ℝ)≤c:=by
          apply (div_le_iff₀ hdR).2
          have h1:1≤(d:ℝ):=by exact_mod_cast (by omega:1≤d)
          nlinarith
        exact (not_le_of_gt him) (hLow.2.trans hdc)
      · exact (not_le_of_gt him) hHigh.2
  obtain ⟨ε,hε,hJoint⟩:=actual_same_reference_compact_contour_recovery hVo hVs hQ hγ hEnd hTrace
    hW hWK hWne (fun s z hz he=> (hBand s).1.2 (he ▸ hKB (hWLow hz)))
    (fun z hz=>hWind z (hKB (hWLow (subset_closure hz))))
    hP hp₀ F D hF hD (fun z _=>hBase z) hG
  obtain ⟨r,hr,hrP⟩:=Metric.mem_nhds_iff.1 (hP.mem_nhds hp₀)
  exact ⟨min ε r,lt_min hε hr,(ball_subset_ball (min_le_right _ _)).trans hrP,
    hJoint.mono (prod_mono (ball_subset_ball (min_le_left _ _)) subset_rfl)⟩
end GeneralMultibrot.ActualPrimitiveMatedCompactPhysicalRecovery
