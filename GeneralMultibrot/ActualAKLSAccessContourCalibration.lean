/- Remove the harmless additive log and real-time shifts from the
actual analytic periodic contour. The entire parametrized circle is
exactly the quotient of the prescribed real logarithmic access. -/
module
public import GeneralMultibrot.ActualAKLSContactQuotientGeometry

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualAKLSHomotheticLogLift GeneralMultibrot.ActualAKLSAccessQuotient
open GeneralMultibrot.ActualAKLSPhysicalAccessContour GeneralMultibrot.ActualAKLSContactQuotientGeometry
open GeneralMultibrot.ActualAKLSAnalyticAnnularContour GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.AnnularCollarCover
namespace GeneralMultibrot.ActualAKLSAccessContourCalibration
set_option maxHeartbeats 4500000

theorem actual_calibrated_access_contour {h:ℝ}(hh:0<h){P:ℂ→ℂ}
    (hP:DifferentiableOn ℂ P (annularBand h))(hPi:InjOn P (annularBand h))
    (hPn:∀w∈annularBand h,P w≠0)
    {v:ℂ}(hv:v≠0){L:ℝ→ℂ}(hLc:Continuous L)(hSL:∀t,L (t+1)=L t+v)
    {T:ℝ}{c:ℂ}(hCal:∀t:ℝ,t∈Icc (0:ℝ) 1→
      P (annularExp ((t:ℂ)*I))=quotient v (L (T+t)+c)):
    ∃Q:ℂ→ℂ,DifferentiableOn ℂ Q (annularBand h)∧InjOn Q (annularBand h)∧
      (∀w∈annularBand h,Q w≠0)∧
      (∀t:ℝ,Q (annularExp ((t:ℂ)*I))=quotient v (L t))∧
      wind (fun t:ℝ=>Q (annularExp ((t:ℂ)*I))) 0=1:=by
  let a:=quotient v (-c)
  let b:=exp (-angularDeck*(T:ℂ))
  have ha:a≠0:=exp_ne_zero _
  have hb:‖b‖=1:=by
    dsimp [b];rw [norm_exp];unfold angularDeck
    simp [mul_re,mul_im]
  have hb0:b≠0:=norm_ne_zero_iff.1 (hb.trans_ne one_ne_zero)
  let Q:ℂ→ℂ:=fun w=>a*P (b*w)
  have hB:MapsTo (fun w:ℂ=>b*w) (annularBand h) (annularBand h):=by
    intro w hw
    change _<‖b*w‖∧‖b*w‖<_
    rw [norm_mul,hb,one_mul]
    exact hw
  have hD:DifferentiableOn ℂ Q (annularBand h):=
    (hP.comp (show DifferentiableOn ℂ (fun w:ℂ=>b*w) (annularBand h) by fun_prop) hB).const_mul a
  have hI:InjOn Q (annularBand h):=fun w hw z hz he=>
    mul_left_cancel₀ hb0 (hPi (hB hw) (hB hz) (mul_left_cancel₀ ha he))
  have hN(w:ℂ)(hw:w∈annularBand h):Q w≠0:=mul_ne_zero ha (hPn _ (hB hw))
  have hRay(t:ℝ):Q (annularExp ((t:ℂ)*I))=quotient v (L t):=by
    let k:ℤ:=⌊t-T⌋
    let s:ℝ:=t-T-(k:ℝ)
    have hs:s∈Icc (0:ℝ) 1:=by
      constructor
      · exact sub_nonneg.2 (Int.floor_le (t-T))
      · exact (Int.fract_lt_one (t-T)).le
    have hE:t=T+s+(k:ℝ):=by dsimp [s];ring
    have hA(t:ℝ):annularExp ((t:ℂ)*I)=exp (angularDeck*(t:ℂ)):=by unfold annularExp angularDeck;congr 1;ring
    have hk:exp (angularDeck*(k:ℂ))=1:=exp_eq_one_iff.2 ⟨k,by unfold angularDeck;ring⟩
    have hbW:b*annularExp ((t:ℂ)*I)=annularExp ((s:ℂ)*I):=by
      dsimp [b];rw [hA,hA,←exp_add]
      have he:(t:ℂ)=(T:ℂ)+(s:ℂ)+(k:ℂ):=by exact_mod_cast hE
      rw [he,show -angularDeck*(T:ℂ)+angularDeck*((T:ℂ)+(s:ℂ)+(k:ℂ))=
        angularDeck*(s:ℂ)+angularDeck*(k:ℂ) by ring,exp_add,hk,mul_one]
    change a*P (b*annularExp ((t:ℂ)*I))=_
    rw [hbW,hCal s hs]
    dsimp [a]
    rw [←quotient_add,show -c+(L (T+s)+c)=L (T+s) by ring,hE,real_deck_shift hSL,
      quotient_int_add]
    have hV:quotient v v=1:=by unfold quotient;rw [mul_div_cancel_right₀ _ hv,exp_angularDeck]
    rw [hV,one_zpow,mul_one]
  have hW:wind (fun t:ℝ=>Q (annularExp ((t:ℂ)*I))) 0=1:=by
    let J:ℝ→ℂ:=fun t=>angularDeck*L t/v
    have hJ:Continuous J:=(continuous_const.mul hLc).div_const v
    have he:=wind_eq (L:=J) (J:=fun t:ℝ=>Q (annularExp ((t:ℂ)*I))) (q:=0) hJ.continuousOn
      (fun t ht=>by rw [hRay,sub_zero];rfl)
    have hhJ:J 1-J 0=angularDeck:=by
      have h:=hSL 0
      rw [zero_add] at h
      dsimp [J]
      rw [h,mul_add,add_div,mul_div_cancel_right₀ _ hv];ring
    rw [hhJ] at he
    change angularDeck=angularDeck*wind (fun t:ℝ=>Q (annularExp ((t:ℂ)*I))) 0 at he
    exact mul_left_cancel₀ angularDeck_ne (by rw [←he,mul_one])
  exact ⟨Q,hD,hI,hN,hRay,hW⟩

end GeneralMultibrot.ActualAKLSAccessContourCalibration
