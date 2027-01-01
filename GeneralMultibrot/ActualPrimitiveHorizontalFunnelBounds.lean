/- The actual horizontal finite return covering bounds. Exact signed
degree is promoted to the positive degree from near-conformality,
and literal analytic inclusion J gives the lower phase bands and
strict positive critical margin. -/
module
public import GeneralMultibrot.ActualPrimitiveHorizontalEnd
public import GeneralMultibrot.ActualPrimitiveNormalizedQCCover
public import GeneralMultibrot.ActualPrimitiveQCLowBandGain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.ActualPrimitiveHorizontalEnd
open GeneralMultibrot.ActualPrimitiveNormalizedQCCover
open GeneralMultibrot.ActualPrimitiveQCLowBandGain
open GeneralMultibrot.ActualPrimitiveCoverLocalQCGerms
open GeneralMultibrot.ActualPrimitivePseudoQR
namespace GeneralMultibrot.ActualPrimitiveHorizontalFunnelBounds
set_option maxHeartbeats 2400000

theorem actual_horizontal_QC_funnel_bounds {d:ℕ}(hd:2≤d){ν:ℝ}(hν:0<ν):
    ∃s γ t δ:ℝ,0<s∧0<γ∧γ<s∧0<t∧t<s/(d:ℝ)∧0<δ∧δ≤1/4∧s<ν/8∧
      ∀{h k b K:ℝ}{m:ℕ},ν≤h→0<b→0<m→m≤d→1≤K→K≤1+δ→
        h/((m:ℝ)*K)≤k→k≤K*h/(m:ℝ)→
      ∀{T R J:ℂ→ℂ}{e:ℤ},(e=(m:ℤ)∨e=-(m:ℤ))→
      DifferentiableOn ℝ T (S k)→DifferentiableOn ℝ R (S h)→
      MapsTo T (S k) (S h)→MapsTo R (S h) (S k)→
      (∀z∈S k,R (T z)=z)→(∀z∈S h,T (R z)=z)→
      (∀z∈S k,T (z+1)=T z+e)→
      (∀ε>0,∃η>0,∀z∈S k,z.im<η→(T z).im<ε)→
      (∀ε>0,∃η>0,∀z∈S h,z.im<η→(R z).im<ε)→
      (∀z∈S k,QR K (fderiv ℝ T z))→(∀z∈S h,QR K (fderiv ℝ R z))→
      (∀z∈S k,HasLocalQC T z)→(∀z∈S h,HasLocalQC R z)→
      DifferentiableOn ℂ J (S k)→MapsTo J (S k) (S b)→
      (∀z∈S k,J (z+1)=J z+1)→
      (∀ε>0,∃η>0,∀z∈S k,z.im<η→(J z).im<ε)→
      e=(m:ℤ)∧2*t≤k∧
      (∀z∈S h,z.im≤s→J (R z)∈S (b/2))∧
      (m=d→b=h→∀z∈S h,z.im≤s→J (R z)∈S (s-γ/2))∧
      (∀z∈S t,(T z).im<s):=by
  obtain ⟨s,γ,t,δ₀,hs,hγ,hγs,ht,htd,hδ₀,hsmall,hGain⟩:=actual_QC_low_band_gain hd hν
  let δ:=min δ₀ (1/4:ℝ)
  refine ⟨s,γ,t,δ,hs,hγ,hγs,ht,htd,lt_min hδ₀ (by norm_num),min_le_right _ _,hsmall,?_⟩
  intro h k b K m hh hb hm hmD hK hKδ hkl hku T R J e he Td Rd Tm Rm hRT hTR Tp Tlow Rlow TQR RQR TLoc RLoc Jd Jm Jp Jlow
  have hK0:0<K:=zero_lt_one.trans_le hK
  have hH:0<h:=hν.trans_le hh
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hmC:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
  have hk:0<k:=(div_pos hH (mul_pos hmR hK0)).trans_le hkl
  have hδK:K≤1+δ₀:=hKδ.trans (add_le_add_right (min_le_left _ _) _)
  have hK125:K≤5/4:=by linarith[min_le_right δ₀ (1/4:ℝ)]
  have hmD':(m:ℝ)≤d:=by exact_mod_cast hmD
  have hD:0<(d:ℝ):=by exact_mod_cast (by omega:0<d)
  have htK:2*t≤k:=by
    have htMul:t*(d:ℝ)<s:=(lt_div_iff₀ hD).1 htd
    have hKM:(m:ℝ)*K≤(d:ℝ)*(5/4):=mul_le_mul hmD' hK125 hK0.le hD.le
    have hHK:h≤((m:ℝ)*K)*k:=(div_le_iff₀ (mul_pos hmR hK0)).1 hkl |>.trans_eq (mul_comm _ _)
    have hLt:2*t*((m:ℝ)*K)≤h:=by
      calc _≤2*t*((d:ℝ)*(5/4)):=mul_le_mul_of_nonneg_left hKM (by positivity)
        _≤h:=by nlinarith
    exact le_of_mul_le_mul_right (show (2*t)*((m:ℝ)*K)≤k*((m:ℝ)*K) by nlinarith) (mul_pos hmR hK0)
  obtain ⟨σ,hσ,hE,AR,AT,hVhU,hUhV⟩:=actual_normalized_QC_cover hk hH hK hm he Td Rd Tm Rm hRT hTR Tp Tlow Rlow TQR RQR TLoc RLoc
  obtain ⟨HJ,hTop⟩:=actual_horizontal_end_to_vertical Jd Jm Jp Jlow
  obtain ⟨hσ1,hLow,hGain',hFwd⟩:=hGain hh hb hm hmD hK hδK hkl hku hσ AR AT hVhU hUhV HJ hTop
  have hPos:e=(m:ℤ):=by rw[hE,hσ1,one_mul]
  have hRot(z:ℂ)(hz:z∈S h):(-I*z)/(m:ℂ)∈verticalStrip (h/(m:ℝ)):=by
    have hRe:((-I*z)/(m:ℂ)).re=z.im/(m:ℝ):=by simp[mul_re,Complex.div_ofReal_re]
    change 0<((-I*z)/(m:ℂ)).re∧((-I*z)/(m:ℂ)).re<h/(m:ℝ)
    rw[hRe]
    exact ⟨div_pos hz.1 hmR,div_lt_div_of_pos_right hz.2 hmR⟩
  have hJRe(z:ℂ):
      (-I*J (I*(-I*R ((m:ℂ)*(I*((-I*z)/(m:ℂ))))))).re=(J (R z)).im:=by
    have hEq:(m:ℂ)*(I*((-I*z)/(m:ℂ)))=z:=by
      rw [← mul_div_assoc, ← mul_assoc I, mul_neg, I_mul_I, neg_neg, one_mul, ← mul_div_assoc, mul_div_cancel_left₀ _ hmC]
    rw[hEq,show I*(-I*R z)=R z by rw[←mul_assoc];simp[I_mul_I]]
    simp[mul_re]
  refine ⟨hPos,htK,?_,?_,?_⟩
  · intro z hz hzs
    have hRe:((-I*z)/(m:ℂ)).re=z.im/(m:ℝ):=by simp[mul_re,Complex.div_ofReal_re]
    have hB:=hLow _ (hRot z hz) (by rw[hRe];exact div_le_div_of_nonneg_right hzs hmR.le)
    rw[hJRe] at hB
    exact hB
  · intro hmd hbh z hz hzs
    have hRe:((-I*z)/(m:ℂ)).re=z.im/(m:ℝ):=by simp[mul_re,Complex.div_ofReal_re]
    have hB:=hGain' hmd hbh _ (hRot z hz) (by rw[hRe];exact div_le_div_of_nonneg_right hzs hmR.le)
    rw[hJRe] at hB
    have hLo:=hLow _ (hRot z hz) (by rw[hRe];exact div_le_div_of_nonneg_right hzs hmR.le)
    rw[hJRe] at hLo
    exact ⟨hLo.1,by linarith⟩
  · intro z hz
    have hzK:z∈S k:=⟨hz.1,hz.2.trans_le (by linarith)⟩
    have hzV:-I*z∈verticalStrip k:=by simpa[S,verticalStrip,mul_re] using hzK
    have hT:=hFwd _ hzV (by simpa[mul_re] using hz.2)
    have hEq:I*(-I*z)=z:=by rw[←mul_assoc];simp[I_mul_I]
    change (-I*T (I*(-I*z))/(m:ℂ)).re<s/(m:ℝ) at hT
    rw[hEq,show (-I*T z/(m:ℂ)).re=(T z).im/(m:ℝ) by simp[mul_re,Complex.div_ofReal_re]] at hT
    exact (div_lt_div_iff_of_pos_right hmR).1 hT

end GeneralMultibrot.ActualPrimitiveHorizontalFunnelBounds
