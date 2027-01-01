/- Actual physical inverse branch needs only compact source band:
the true return image may fall outside its Tan input domain, since
the upper interpolation is globally identity there. No evaluation
of the varying input on that target band is used. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalGreenCollarGeometry
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.ActualPrimitivePhysicalGreenCollarGeometry
namespace GeneralMultibrot.ActualPrimitivePhysicalSourceBand
set_option autoImplicit false
set_option maxHeartbeats 4000000
theorem actual_physical_source_green_band_geometry {d:ℕ}(hd:2≤d){a₀:ℂ}(ha₀:a₀∈multibrotSet d)
    (H:ℂ≃ₜℂ){O:Set ℂ}(hO:IsOpen O){g:ℂ→ℂ}
    (hg:DifferentiableOn ℂ g O)
    (hConj:∀z∈O,H (g z)=criticalIter d a₀ (H z))
    {ξ:ℝ}(hCap:{z:ℂ|greenPotential d a₀ z<ξ}⊆H '' O)
    {a' a ℓ h b c:ℝ}
    (ha':0<a')(haa:a'<a)(hal:a<ℓ)(hlh:ℓ<h)(hhb:h<b)
    (hbc:b<c)(hcl:c<(d:ℝ)*ℓ)(hcξ:c<ξ):
    let τ:=physicalGreen d a₀ H
    let S:={z:ℂ|τ z∈Icc a' c}
    let K:={z:ℂ|τ z∈Icc a b}
    let V:={z:ℂ|τ z∈Ioo a' c}
    let B:={z:ℂ|τ z∈Icc b c}
    let W:={z:ℂ|τ z∈Ioo ℓ b}
    IsCompact S∧S⊆O∧(∀z∈S,deriv g z≠0)∧
      IsCompact K∧IsOpen V∧K⊆V∧IsCompact (closure V)∧closure V⊆S∧
      IsCompact B∧B⊆closure V∧
      IsOpen W∧frontier {z:ℂ|τ z<h}⊆W∧W⊆K∧
      (∀z∈W, c<τ (g z)):=by
  dsimp only
  let τ:=physicalGreen d a₀ H
  let S:={z:ℂ|τ z∈Icc a' c}
  let K:={z:ℂ|τ z∈Icc a b}
  let V:={z:ℂ|τ z∈Ioo a' c}
  let B:={z:ℂ|τ z∈Icc b c}
  let W:={z:ℂ|τ z∈Ioo ℓ b}
  have hdR:1<(d:ℝ):=by exact_mod_cast (by omega:1<d)
  have hd0:0<(d:ℝ):=by linarith
  have hτ:=physicalGreen_continuous hd a₀ H
  have hS:IsCompact S:=physicalGreen_compact hd a₀ H isCompact_Icc
  have hSO:S⊆O:=by
    intro z hz
    obtain ⟨w,hw,he⟩:=hCap (show greenPotential d a₀ (H z)<ξ from hz.2.trans_lt hcξ)
    exact H.injective he ▸ hw
  have hReg:∀z∈S,deriv g z≠0:=fun z hz=>
    physicalGreen_regular hd ha₀ H hO hg hConj (hSO hz) (ha'.trans_le hz.1)
  have hK:IsCompact K:=physicalGreen_compact hd a₀ H isCompact_Icc
  have hV:IsOpen V:=isOpen_Ioo.preimage hτ
  have hKV:K⊆V:=fun z hz=>⟨haa.trans_le hz.1,hz.2.trans_lt hbc⟩
  have hVC:closure V⊆S:=closure_minimal
    (fun z hz=>⟨hz.1.le,hz.2.le⟩) (isClosed_Icc.preimage hτ)
  have hVc:IsCompact (closure V):=hS.of_isClosed_subset isClosed_closure hVC
  have hB:IsCompact B:=physicalGreen_compact hd a₀ H isCompact_Icc
  have hBCl:B⊆closure V:=by
    intro z hz
    have hbz:a'<τ z:=haa.trans (hal.trans (hlh.trans (hhb.trans_le hz.1)))
    rcases lt_or_eq_of_le hz.2 with hlt|he
    · exact subset_closure (show z∈V from ⟨hbz,hlt⟩)
    · have hc0:0<c:=ha'.trans (haa.trans (hal.trans (hlh.trans (hhb.trans hbc))))
      have hFr:=physicalGreen_frontier hd ha₀ H hc0
      have hzFr:z∈frontier {w:ℂ|τ w<c}:=by rw[show {w:ℂ|τ w<c}={w|physicalGreen d a₀ H w<c} from rfl,hFr];exact he
      apply _root_.mem_closure_iff.2
      intro N hN hzN
      obtain ⟨w,hwN,hwC⟩:=_root_.mem_closure_iff.1 hzFr.1
        (N∩{w:ℂ|a'<τ w}) (hN.inter (isOpen_lt continuous_const hτ)) ⟨hzN,hbz⟩
      exact ⟨w,hwN.1,⟨hwN.2,hwC⟩⟩
  have hW:IsOpen W:=isOpen_Ioo.preimage hτ
  have hWFr:frontier {z:ℂ|τ z<h}⊆W:=by
    have hh0:0<h:=ha'.trans (haa.trans (hal.trans hlh))
    rw[physicalGreen_frontier hd ha₀ H hh0]
    intro z hz
    refine ⟨by change ℓ<τ z;rw[show τ z=h from hz];exact hlh,?_⟩
    change τ z<b
    rw[show τ z=h from hz];exact hhb
  have hWK:W⊆K:=fun z hz=>⟨hal.le.trans hz.1.le,hz.2.le⟩
  refine ⟨hS,hSO,hReg,hK,hV,hKV,hVc,hVC,hB,hBCl,hW,hWFr,hWK,?_⟩
  intro z hz
  have hzS:z∈S:=hVC (subset_closure (hKV (hWK hz)))
  have he:τ (g z)=(d:ℝ)*τ z:=by
    dsimp[τ,physicalGreen]
    rw[hConj z (hSO hzS),greenPotential_step d hd]
  change c<τ (g z)
  rw[he]
  exact hcl.trans (mul_lt_mul_of_pos_left hz.1 hd0)

end GeneralMultibrot.ActualPrimitivePhysicalSourceBand
