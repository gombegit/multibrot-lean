/- Reverse the exact multiplier-cylinder sewing. The actual angular
deck and the actual transverse contracting deck are interchanged
again by the conformal linear coordinate. A literal lifted calibration
therefore gives a genuine physical QC conjugacy of the local repellers,
not a potentially twisted quotient correspondence. -/
module
public import GeneralMultibrot.ActualAKLSNestedLogNormalization
public import GeneralMultibrot.ActualAKLSDoubleDeckDescent

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.ActualAKLSHomotheticLogLift
open GeneralMultibrot.ActualAKLSNestedLogNormalization GeneralMultibrot.ActualAKLSDoubleDeckDescent
open GeneralMultibrot.AnnularCollarCover
namespace GeneralMultibrot.ActualAKLSReverseMultiplierQuotient
set_option maxHeartbeats 4500000

def transverseLog (v:ℂ):ℂ:=angularDeck*angularDeck/v

theorem actual_reverse_multiplier_quotient {G N:ℂ→ℂ}{bG:NoWanderingDomains.BeltramiCoeff}
    (hG:NoWanderingDomains.IsQCAnalytic G bG)(hG0:G 0=0)
    (hNc:Continuous N)(hNE:∀z,exp (N z)=G (exp z))
    {u v:ℂ}(hu:0<u.re)(hv:0<v.re)
    (hTrans:∀z,N (z+transverseLog u)=N z+transverseLog v):
    ∃H:ℂ→ℂ,∃bH:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H bH∧H 0=0∧
      (∀z,H (exp z)=exp ((v/angularDeck)*N (angularDeck*z/u)))∧
      ∀w,H (exp u*w)=exp v*H w:=by
  have hu0:u≠0:=fun h=>by rw [h,zero_re] at hu;exact (lt_irrefl _ hu)
  have hv0:v≠0:=fun h=>by rw [h,zero_re] at hv;exact (lt_irrefl _ hv)
  obtain ⟨hN,hAng⟩:=actual_any_exp_log_lift_homeomorph hG hG0 hNc hNE
  obtain ⟨bN,hNQ,_⟩:=actual_exp_QC_lift hG hN hNE
  let c:ℝ:=2*Real.pi
  have hc:0<c:=Real.two_pi_pos
  have hc0:(c:ℂ)≠0:=ofReal_ne_zero.2 hc.ne'
  let A(z:ℂ):ℂ:=((angularDeck*(c:ℂ))/u)*z
  let B(z:ℂ):ℂ:=(v/(angularDeck*(c:ℂ)))*z
  have ha:((angularDeck*(c:ℂ))/u)≠0:=div_ne_zero (mul_ne_zero angularDeck_ne hc0) hu0
  have hb:(v/(angularDeck*(c:ℂ)))≠0:=div_ne_zero hv0 (mul_ne_zero angularDeck_ne hc0)
  obtain ⟨bA,hA⟩:=qc_affine ha 0
  obtain ⟨bB,hB⟩:=qc_affine hb 0
  have hA':NoWanderingDomains.IsQCAnalytic A bA:=by simpa [A] using hA
  have hB':NoWanderingDomains.IsQCAnalytic B bB:=by simpa [B] using hB
  let E:=B∘N∘A
  obtain ⟨bNA,hNA⟩:=qc_comp hNQ hA'
  obtain ⟨bE,hE⟩:=qc_comp hB' hNA
  have hcI:(c:ℂ)*I=angularDeck:=by unfold c angularDeck;push_cast;ring
  have hPer(z:ℂ):E (z+I)=E z+I:=by
    change B (N (A (z+I)))=B (N (A z))+I
    have he:A (z+I)=A z+transverseLog u:=by
      dsimp [A,transverseLog]
      rw [mul_add,show angularDeck*(c:ℂ)/u*I=angularDeck*(c:ℂ)*I/u by ring,
        mul_assoc,hcI]
    rw [he,hTrans]
    dsimp [B,transverseLog]
    rw [mul_add]
    congr 1
    field_simp [hu0,hv0,hc0,angularDeck_ne]
    exact hcI.symm
  have hUV(z:ℂ):E (z-u/(c:ℂ))=E z-v/(c:ℂ):=by
    change B (N (A (z-u/(c:ℂ))))=B (N (A z))-v/(c:ℂ)
    have he:A (z-u/(c:ℂ))=A z-angularDeck:=by
      dsimp [A];field_simp [hu0,hc0]
    rw [he,show N (A z-angularDeck)=N (A z)-angularDeck from by
      have h:=hAng (A z-angularDeck);rw [sub_add_cancel] at h;linear_combination -h]
    dsimp [B]
    field_simp [hc0,angularDeck_ne]
  have hD(z:ℂ):E (z+(-u/(c:ℂ)))=E z+(-v/(c:ℂ)):=by
    rw [neg_div,neg_div,←sub_eq_add_neg,←sub_eq_add_neg,hUV]
  have hUr:(-u/(c:ℂ)).re<0:=by rw [div_ofReal_re,neg_re];exact div_neg_of_neg_of_pos (neg_lt_zero.2 hu) hc
  have hVr:(-v/(c:ℂ)).re<0:=by rw [div_ofReal_re,neg_re];exact div_neg_of_neg_of_pos (neg_lt_zero.2 hv) hc
  obtain ⟨H,bH,hH,_,hH0,hHE,hScale⟩:=actual_double_deck_annular_QC hE hPer hUr hVr hD
  have hAnn(z:ℂ):annularExp (z/(c:ℂ))=exp z:=by
    unfold annularExp
    congr 1
    rw [show (2*(Real.pi:ℂ))=(c:ℂ) by unfold c;push_cast;ring]
    field_simp [hc0]
  have hHExp(z:ℂ):H (exp z)=exp ((v/angularDeck)*N (angularDeck*z/u)):=by
    rw [←hAnn z,hHE]
    unfold annularExp
    change exp ((2*(Real.pi:ℂ))*B (N (A (z/(c:ℂ)))))=_
    rw [show (2*(Real.pi:ℂ))=(c:ℂ) by unfold c;push_cast;ring]
    dsimp [A,B]
    have he:angularDeck*(c:ℂ)/u*(z/(c:ℂ))=angularDeck*z/u:=by field_simp [hc0,hu0]
    rw [he];congr 1;field_simp [hc0,angularDeck_ne]
  refine ⟨H,bH,hH,hH0,hHExp,?_⟩
  intro w
  have he:annularExp (-u/(c:ℂ))=exp (-u):=hAnn (-u)
  have he':annularExp (-v/(c:ℂ))=exp (-v):=hAnn (-v)
  have hs:=hScale (exp u*w)
  rw [he,he',←mul_assoc,←exp_add,neg_add_cancel,exp_zero,one_mul] at hs
  calc
    H (exp u*w)=exp v*(exp (-v)*H (exp u*w)):=by rw [←mul_assoc,←exp_add,add_neg_cancel,exp_zero,one_mul]
    _=exp v*H w:=by rw [←hs]

end GeneralMultibrot.ActualAKLSReverseMultiplierQuotient
