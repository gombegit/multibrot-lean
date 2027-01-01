/- The calibrated genuine physical repelling QC germ descends to
the multiplier quotient with its two original logarithmic decks
interchanged. The chosen standard logarithmic lift is retained
literally for phase trace matching. -/
module
public import GeneralMultibrot.ActualAKLSReverseMultiplierQuotient
public import GeneralMultibrot.ActualAKLSContactQuotientGeometry

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.ActualAKLSHomotheticLogLift
open GeneralMultibrot.ActualAKLSDoubleDeckDescent GeneralMultibrot.ActualAKLSContactQuotientGeometry
open GeneralMultibrot.ActualAKLSReverseMultiplierQuotient GeneralMultibrot.AnnularCollarCover
namespace GeneralMultibrot.ActualAKLSForwardMultiplierQuotient
set_option maxHeartbeats 4500000

def quotientLift (u v:ℂ)(E:ℂ→ℂ)(z:ℂ):ℂ:=(angularDeck/v)*E (u*z/angularDeck)

theorem actual_forward_multiplier_quotient {E:ℂ→ℂ}{bE:NoWanderingDomains.BeltramiCoeff}
    (hE:NoWanderingDomains.IsQCAnalytic E bE)
    {u v:ℂ}(hu:0<u.re)(hv:0<v.re)
    (hAng:∀z,E (z+angularDeck)=E z+angularDeck)(hDyn:∀z,E (z+u)=E z+v):
    ∃H:ℂ→ℂ,∃bH:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H bH∧H 0=0∧
      (∀z,exp (quotientLift u v E z)=H (exp z))∧
      ∀w,H (transverse u*w)=transverse v*H w:=by
  have hu0:u≠0:=fun h=>by rw [h,zero_re] at hu;exact (lt_irrefl _ hu)
  have hv0:v≠0:=fun h=>by rw [h,zero_re] at hv;exact (lt_irrefl _ hv)
  let c:ℝ:=2*Real.pi
  have hc:0<c:=Real.two_pi_pos
  have hc0:(c:ℂ)≠0:=ofReal_ne_zero.2 hc.ne'
  have hcI:(c:ℂ)*I=angularDeck:=by unfold c angularDeck;push_cast;ring
  let A(z:ℂ):ℂ:=(u*(c:ℂ)/angularDeck)*z
  let B(z:ℂ):ℂ:=(angularDeck/(v*(c:ℂ)))*z
  have ha:(u*(c:ℂ)/angularDeck)≠0:=div_ne_zero (mul_ne_zero hu0 hc0) angularDeck_ne
  have hb:(angularDeck/(v*(c:ℂ)))≠0:=div_ne_zero angularDeck_ne (mul_ne_zero hv0 hc0)
  obtain ⟨bA,hA⟩:=qc_affine ha 0
  obtain ⟨bB,hB⟩:=qc_affine hb 0
  have hA':NoWanderingDomains.IsQCAnalytic A bA:=by simpa [A] using hA
  have hB':NoWanderingDomains.IsQCAnalytic B bB:=by simpa [B] using hB
  let J:=B∘E∘A
  obtain ⟨bEA,hEA⟩:=qc_comp hE hA'
  obtain ⟨bJ,hJ⟩:=qc_comp hB' hEA
  have hPer(z:ℂ):J (z+I)=J z+I:=by
    change B (E (A (z+I)))=B (E (A z))+I
    have he:A (z+I)=A z+u:=by dsimp [A];rw [mul_add];congr 1;field_simp [angularDeck_ne];rw [←hcI]
    rw [he,hDyn]
    dsimp [B]
    field_simp [hv0,hc0];rw [←hcI];ring
  let p:=transverseLog u/(c:ℂ)
  let q:=transverseLog v/(c:ℂ)
  have hD(z:ℂ):J (z+p)=J z+q:=by
    change B (E (A (z+p)))=B (E (A z))+q
    have he:A (z+p)=A z+angularDeck:=by
      dsimp [A,p,transverseLog];field_simp [hu0,hc0,angularDeck_ne]
    rw [he,hAng]
    dsimp [B,q,transverseLog]
    field_simp [hc0,hv0]
  have hp:p.re<0:=by
    have h:= (transverse_norm_lt_one hu).2
    change ‖exp (transverseLog u)‖<1 at h
    rw [norm_exp,Real.exp_lt_one_iff] at h
    change (transverseLog u/(c:ℂ)).re<0
    rw [div_ofReal_re];exact div_neg_of_neg_of_pos h hc
  have hq:q.re<0:=by
    have h:= (transverse_norm_lt_one hv).2
    change ‖exp (transverseLog v)‖<1 at h
    rw [norm_exp,Real.exp_lt_one_iff] at h
    change (transverseLog v/(c:ℂ)).re<0
    rw [div_ofReal_re];exact div_neg_of_neg_of_pos h hc
  obtain ⟨H,bH,hH,_,hH0,hEq,hScale⟩:=actual_double_deck_annular_QC hJ hPer hp hq hD
  have hAnn(z:ℂ):annularExp (z/(c:ℂ))=exp z:=by
    unfold annularExp;congr 1
    rw [show (2*(Real.pi:ℂ))=(c:ℂ) by unfold c;push_cast;ring];field_simp [hc0]
  have hHE(z:ℂ):exp (quotientLift u v E z)=H (exp z):=by
    rw [←hAnn z,hEq];unfold annularExp quotientLift
    change exp ((angularDeck/v)*E (u*z/angularDeck))=exp ((2*(Real.pi:ℂ))*B (E (A (z/(c:ℂ)))))
    rw [show (2*(Real.pi:ℂ))=(c:ℂ) by unfold c;push_cast;ring]
    dsimp [A,B]
    have he:u*(c:ℂ)/angularDeck*(z/(c:ℂ))=u*z/angularDeck:=by field_simp [hc0,angularDeck_ne]
    rw [he];congr 1;field_simp [hc0,hv0]
  refine ⟨H,bH,hH,hH0,hHE,?_⟩
  intro w
  have he:annularExp p=transverse u:=hAnn (transverseLog u)
  have he':annularExp q=transverse v:=hAnn (transverseLog v)
  rw [←he,←he']
  exact hScale w

end GeneralMultibrot.ActualAKLSForwardMultiplierQuotient
