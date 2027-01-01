/- Source-only: transport the actual two local QC fragments to
the genuine source/target physical charts. The exterior support
is the genuine inverted-coordinate disk. -/
module
public import GeneralMultibrot.ActualB14PcExUnitCollarMatch
public import GeneralMultibrot.ActualB14PieceQcRoundPatch
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualAKLSInversionLocalQC
open GeneralMultibrot.ActualAKLSPolynomialQCLift GeneralMultibrot.ActualUniformGRTubingQC
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 4500000

private theorem qc_given_homeomorph_inverse (A:ℂ≃ₜℂ)
    {b:NoWanderingDomains.BeltramiCoeff}(hA:NoWanderingDomains.IsQCAnalytic A b):
    ∃c:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic A.symm c:=by
  have he:hA.1.1.homeomorph (⇑A)=A:=by ext z;exact IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨c,hc⟩:=hA.inverse_isQCAnalytic
  rw[he] at hc
  exact ⟨c,hc⟩

private theorem actual_qc_chart_conjugation (A F B:ℂ≃ₜℂ)
    {a b c:NoWanderingDomains.BeltramiCoeff}
    (hA:NoWanderingDomains.IsQCAnalytic A a)
    (hF:NoWanderingDomains.IsQCAnalytic F b)
    (hB:NoWanderingDomains.IsQCAnalytic B c):
    ∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic (A.symm.trans (F.trans B)) β:=by
  obtain ⟨a',hAi⟩:=qc_given_homeomorph_inverse A hA
  obtain ⟨b',hG,_⟩:=actual_qc_comp_bound hF hAi
  obtain ⟨β,hD,_⟩:=actual_qc_comp_bound hB hG
  exact ⟨β,hD⟩

/-- Local physical inner chart corrections, supported strictly
inside the actual two radius-r collars. -/
theorem actual_PcEx_physical_inner_match (A F B:ℂ≃ₜℂ)
    {a b c:NoWanderingDomains.BeltramiCoeff}
    (hA:NoWanderingDomains.IsQCAnalytic A a)
    (hF:NoWanderingDomains.IsQCAnalytic F b)
    (hB:NoWanderingDomains.IsQCAnalytic B c)
    (h0:F (A.symm 0)=B.symm 0){r:ℝ}(hr:1<r):
    ∃S T:ℂ≃ₜℂ,∃β γ:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic S β∧NoWanderingDomains.IsQCAnalytic T γ∧
      S (A.symm 0)=A.symm 0∧T (B.symm 0)=B.symm 0∧
      (∀z:ℂ,r≤‖A z‖→S z=z)∧(∀z:ℂ,r≤‖B z‖→T z=z)∧
      ∀z:ℂ,‖A z‖≤1→T (F (S z))=B.symm (A z):=by
  let D:=A.symm.trans (F.trans B)
  obtain ⟨d,hD⟩:=actual_qc_chart_conjugation A F B hA hF hB
  have hD0:D 0=0:=by change B (F (A.symm 0))=0;rw[h0,B.apply_symm_apply]
  obtain ⟨S₀,T₀,s,t,hS₀,hT₀,hS₀0,hT₀0,hSout,hTout,hEq⟩:=
    actual_PcEx_unit_match D hD hD0 hr
  let S:=A.trans (S₀.trans A.symm)
  let T:=B.trans (T₀.trans B.symm)
  obtain ⟨a',hAi⟩:=qc_given_homeomorph_inverse A hA
  obtain ⟨c',hBi⟩:=qc_given_homeomorph_inverse B hB
  obtain ⟨s',hs'⟩:=actual_qc_chart_conjugation A.symm S₀ A.symm hAi hS₀ hAi
  obtain ⟨t',ht'⟩:=actual_qc_chart_conjugation B.symm T₀ B.symm hBi hT₀ hBi
  refine ⟨S,T,s',t',by simpa[S] using hs',by simpa[T] using ht',?_,?_,?_,?_,?_⟩
  · change A.symm (S₀ (A (A.symm 0)))=A.symm 0
    rw[A.apply_symm_apply,hS₀0]
  · change B.symm (T₀ (B (B.symm 0)))=B.symm 0
    rw[B.apply_symm_apply,hT₀0]
  · intro z hz
    change A.symm (S₀ (A z))=z
    rw[hSout _ hz,A.symm_apply_apply]
  · intro z hz
    change B.symm (T₀ (B z))=z
    rw[hTout _ hz,B.symm_apply_apply]
  · intro z hz
    change B.symm (T₀ (D (S₀ (A z))))=B.symm (A z)
    rw[hEq _ hz]

/-- Local physical outer chart corrections, supported in the
actual inverted-coordinate radius-r neighborhoods of infinity. -/
theorem actual_PcEx_physical_outer_match (A F B:ℂ≃ₜℂ)
    {a b c:NoWanderingDomains.BeltramiCoeff}
    (hA:NoWanderingDomains.IsQCAnalytic A a)
    (hF:NoWanderingDomains.IsQCAnalytic F b)
    (hB:NoWanderingDomains.IsQCAnalytic B c)
    (h0:F (A.symm 0)=B.symm 0){r:ℝ}(hr:1<r):
    ∃S T:ℂ≃ₜℂ,∃β γ:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic S β∧NoWanderingDomains.IsQCAnalytic T γ∧
      (∀z:ℂ,‖A z‖≤1/r→S z=z)∧(∀z:ℂ,‖B z‖≤1/r→T z=z)∧
      ∀z:ℂ,1≤‖A z‖→T (F (S z))=B.symm (A z):=by
  let D:=A.symm.trans (F.trans B)
  obtain ⟨d,hD⟩:=actual_qc_chart_conjugation A F B hA hF hB
  have hD0:D 0=0:=by change B (F (A.symm 0))=0;rw[h0,B.apply_symm_apply]
  obtain ⟨bE,hE,hE0⟩:=actual_inversion_conj_global_QC hD hD0
  let E:=hE.1.1.homeomorph (invConj D)
  have hE':NoWanderingDomains.IsQCAnalytic E bE:=hE
  obtain ⟨S₀,T₀,s,t,hS₀,hT₀,hS₀0,hT₀0,hSout,hTout,hEq⟩:=
    actual_PcEx_unit_match E hE' hE0 hr
  obtain ⟨bS,hS,hS0⟩:=actual_inversion_conj_global_QC hS₀ hS₀0
  obtain ⟨bT,hT,hT0⟩:=actual_inversion_conj_global_QC hT₀ hT₀0
  let S₁:=hS.1.1.homeomorph (invConj S₀)
  let T₁:=hT.1.1.homeomorph (invConj T₀)
  have hS₁:NoWanderingDomains.IsQCAnalytic S₁ bS:=hS
  have hT₁:NoWanderingDomains.IsQCAnalytic T₁ bT:=hT
  let S:=A.trans (S₁.trans A.symm)
  let T:=B.trans (T₁.trans B.symm)
  obtain ⟨a',hAi⟩:=qc_given_homeomorph_inverse A hA
  obtain ⟨c',hBi⟩:=qc_given_homeomorph_inverse B hB
  obtain ⟨s',hs'⟩:=actual_qc_chart_conjugation A.symm S₁ A.symm hAi hS₁ hAi
  obtain ⟨t',ht'⟩:=actual_qc_chart_conjugation B.symm T₁ B.symm hBi hT₁ hBi
  have hrp:0<r:=zero_lt_one.trans hr
  have hSO(w:ℂ)(hw:‖w‖≤1/r):S₁ w=w:=by
    by_cases h:w=0
    · subst w;exact hS0
    have hR:r≤‖w⁻¹‖:=by
      rw[norm_inv]
      exact (le_inv_comm₀ (norm_pos_iff.2 h) hrp).1 (by simpa[one_div] using hw)
    change (S₀ w⁻¹)⁻¹=w
    rw[hSout _ hR,inv_inv]
  have hTO(w:ℂ)(hw:‖w‖≤1/r):T₁ w=w:=by
    by_cases h:w=0
    · subst w;exact hT0
    have hR:r≤‖w⁻¹‖:=by
      rw[norm_inv]
      exact (le_inv_comm₀ (norm_pos_iff.2 h) hrp).1 (by simpa[one_div] using hw)
    change (T₀ w⁻¹)⁻¹=w
    rw[hTout _ hR,inv_inv]
  refine ⟨S,T,s',t',by simpa[S] using hs',by simpa[T] using ht',?_,?_,?_⟩
  · intro z hz
    change A.symm (S₁ (A z))=z
    rw[hSO _ hz,A.symm_apply_apply]
  · intro z hz
    change B.symm (T₁ (B z))=z
    rw[hTO _ hz,B.symm_apply_apply]
  · intro z hz
    have hzInv:‖(A z)⁻¹‖≤1:=by
      rw[norm_inv];exact inv_le_one_of_one_le₀ hz
    have H:=hEq (A z)⁻¹ hzInv
    change T₀ ((D ((S₀ (A z)⁻¹)⁻¹))⁻¹)=(A z)⁻¹ at H
    change B.symm ((T₀ ((D ((S₀ (A z)⁻¹)⁻¹))⁻¹))⁻¹)=B.symm (A z)
    rw[H,inv_inv]

end GeneralMultibrot.ActualB14PieceQc
