/- Genuine periodic analytic collar into a marked AF end. The low
filter picks the actual peripheral sheet; the signed deck integer is
derived, not prescribed. This works for outer as well as inner ends.
The proof is the low-lift portion of ActualSameMarkInclusionLift,
without requiring a global same physical exterior mark. -/
module
public import GeneralMultibrot.ActualSameMarkInclusionLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_periodic_low_strip_lift {Y:Set ℂ}{N:Filter ℂ}
    {P Q:ℂ→ℂ}{h k:ℝ}(hh:0<h)(B:AF Y N Q k)
    (hOnto:∀t>0,∃ O∈N,O∩Y⊆Q '' S (min t k))
    (Pd:DifferentiableOn ℂ P (S h))(Pm:MapsTo P (S h) Y)
    (Pper:∀z∈S h,P (z+1)=P z)
    (hEnd:∀O∈N,∃δ>0,∀z∈S h,z.im<δ→P z∈O):
    ∃ T:ℂ→ℂ,∃e:ℤ,DifferentiableOn ℂ T (S h)∧MapsTo T (S h) (S k)∧
      (∀z∈S h,Q (T z)=P z)∧(∀z∈S h,T (z+1)=T z+e)∧
      ∀η>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<η:=by
  obtain ⟨ε,hε,hInj⟩:=B.inj
  let r:=min ε k/2
  have hr:0<r:=half_pos (lt_min hε B.h_pos)
  have hrε:r<ε:=(half_lt_self (lt_min hε B.h_pos)).trans_le (min_le_left _ _)
  have hrk:r<k:=(half_lt_self (lt_min hε B.h_pos)).trans_le (min_le_right _ _)
  obtain ⟨O,hO,hOlow⟩:=hOnto (r/2) (half_pos hr)
  obtain ⟨δ,hδ,hPnear⟩:=hEnd O hO
  let τ:=min δ h/2
  have hτ:0<τ:=half_pos (lt_min hδ hh)
  have hτδ:τ<δ:=(half_lt_self (lt_min hδ hh)).trans_le (min_le_left _ _)
  have hτh:τ<h:=(half_lt_self (lt_min hδ hh)).trans_le (min_le_right _ _)
  let a:ℂ:=(τ/2:ℝ)*I
  have haτ:a∈S τ:=by simp [a,S,hτ]
  have hτsub:S τ⊆S h:=fun z hz=>⟨hz.1,hz.2.trans hτh⟩
  have ha:a∈S h:=hτsub haτ
  have hF:∀z∈S τ,∃b∈S (min (r/2) k),Q b=P z:=fun z hz=>
    hOlow ⟨hPnear z (hτsub hz) (hz.2.trans hτδ),Pm (hτsub hz)⟩
  obtain ⟨b,hb,hQb⟩:=hF a haτ
  have hb':b∈S k:=⟨hb.1,hb.2.trans_le (min_le_right _ _)⟩
  have hbLow:b.im<r/2:=hb.2.trans_le (min_le_left _ _)
  obtain ⟨T,Td,Tm,Te,Ta⟩:=B.lift (S h) (isOpen_S h) (convex_S h) P Pd Pm a ha b hb' hQb
  have hSmall:∀z∈S τ,(T z).im<r:=by
    intro z hz
    by_contra! hz'
    have hCont:ContinuousOn (fun w=>(T w).im) (S τ):=
      continuous_im.comp_continuousOn (Td.continuousOn.mono hτsub)
    obtain ⟨w,hw,hwr⟩:=(convex_S τ).isPreconnected.intermediate_value haτ hz hCont
      (show r∈Icc (T a).im (T z).im from ⟨by rw [Ta];linarith,hz'⟩)
    change (T w).im=r at hwr
    obtain ⟨v,hv,hvQ⟩:=hF w hw
    obtain ⟨n,hn⟩:=hInj (T w) (Tm (hτsub hw)) v ⟨hv.1,hv.2.trans_le (min_le_right _ _)⟩
      (by rw [hwr];exact hrε)
      (lt_trans (hv.2.trans_le (min_le_left _ _)) (lt_trans (half_lt_self hr) hrε))
      ((Te _ (hτsub hw)).trans hvQ.symm)
    have he:=congrArg Complex.im hn
    simp only [Complex.add_im,Complex.intCast_im,add_zero] at he
    rw [hwr] at he
    linarith [hv.2.trans_le (min_le_left (r/2) k)]
  have hLow:∀η>0,∃δ'>0,∀z∈S h,z.im<δ'→(T z).im<η:=by
    intro η hη
    obtain ⟨O',hO',hO'low⟩:=hOnto (min η (r/2)) (lt_min hη (half_pos hr))
    obtain ⟨δ',hδ',hPnear'⟩:=hEnd O' hO'
    refine ⟨min δ' τ,lt_min hδ' hτ,?_⟩
    intro z hz hzi
    have hzτ:z∈S τ:=⟨hz.1,hzi.trans_le (min_le_right _ _)⟩
    obtain ⟨v,hv,hvQ⟩:=hO'low ⟨hPnear' _ hz (hzi.trans_le (min_le_left _ _)),Pm hz⟩
    have hvk:v∈S k:=⟨hv.1,hv.2.trans_le (min_le_right _ _)⟩
    have hvη:v.im<η:=hv.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hvε:v.im<ε:=hv.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))|>.trans
      ((half_lt_self hr).trans hrε)
    obtain ⟨n,hn⟩:=hInj (T z) (Tm hz) v hvk ((hSmall _ hzτ).trans hrε) hvε ((Te _ hz).trans hvQ.symm)
    have he:=congrArg Complex.im hn
    simp only [Complex.add_im,Complex.intCast_im,add_zero] at he
    rwa [←he]
  have ha1:a+1∈S τ:=by simpa using CanonicalIdeal.add_mem haτ 1
  have hQ:Q (T a)=Q (T (a+1)):=by rw [Te _ ha,Te _ (hτsub ha1),Pper _ ha]
  obtain ⟨e,he⟩:=hInj (T a) (Tm ha) (T (a+1)) (Tm (hτsub ha1))
    ((hSmall _ haτ).trans hrε) ((hSmall _ ha1).trans hrε) hQ
  have hperiod:∀z∈S h,T (z+1)=T z+e:=B.uniq (convex_S h).isPreconnected
    (Td.continuousOn.comp (by fun_prop) (fun z hz=>by simpa using CanonicalIdeal.add_mem hz 1))
    (Td.continuousOn.add continuousOn_const)
    (fun z hz=>Tm (by simpa using CanonicalIdeal.add_mem hz 1))
    (fun z hz=>by rw [B.per (Tm hz) e,Te _ hz,Te _ (by simpa using CanonicalIdeal.add_mem hz 1),Pper _ hz])
    ha he
  exact ⟨T,e,Td,Tm,Te,hperiod,hLow⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
