/- Exact one-step internal q-cycle and actual external word marking
in every degree-d bin of the genuine characteristic sector. -/
module
public import GeneralMultibrot.UnboundedActualSiblingAllBins
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualSiblingAllBinWords
open UnboundedActualSiblingWords UnboundedActualSiblingOneDigit
open UnboundedActualSiblingDigitSystem UnboundedActualSiblingDigitResidue
open UnboundedActualSiblingAllBins UnboundedSiblingAnglesGeneral
open CenterPhaseDynamics ActualDynamicalRayOrder ActualRayStripPullback
set_option maxHeartbeats 3000000

theorem actual_bin_one_digit_cycle {d n:ℕ} {hd:2≤d} {c:ℂ}
    {G:MarkedPhaseFamily d n c} {α β:ℝ} (hn:2≤n) (hαβ:α<β) (hβ1:β<α+1)
    (hc:IsCenter d c n) (D:Digits d n hd c G α β) (hMono:StrictMono D.a)
    (i:ℕ) (hi:i<d-1):
    ∃ A B:ℤ,A=D.a ⟨i,by omega⟩ ∧ B=D.a ⟨i+1,by omega⟩ ∧ A<B ∧
      (B:ℝ)-A<(d:ℝ)^n-1 ∧ (d:ℤ)∣B-A-1 ∧
      ∀ q≥2,∀ j∈Icc (1:ℕ) q,
        gam d n A B q j∈Ioo α β ∧
        Tendsto (fun t=>physicalStrip hd c (t,gam d n A B q j)) (𝓝[>]0)
          (𝓝 (G.H 1 (phaseAngle ((i:ℝ)/((d:ℝ)-1)+(d:ℝ)^(q-j)/((d:ℝ)^q-1))))) := by
  let i₀:Fin d:=⟨i,by omega⟩
  let i₁:Fin d:=⟨i+1,by omega⟩
  let A:=D.a i₀
  let B:=D.a i₁
  have hAB:A<B:=hMono (show i₀ < i₁ from Nat.lt_succ_self _)
  let P:ℝ:=(d:ℝ)^n
  have hdR:(1:ℝ)<d:=by exact_mod_cast (show 1<d by omega)
  have hP:1<P:=one_lt_pow₀ hdR (by omega)
  have hP0:0<P:=zero_lt_one.trans hP
  have hDen:0<P-1:=sub_pos.2 hP
  have hA:=D.closed_angle (by omega:0<n) hαβ i₀
  have hB:=D.closed_angle (by omega:0<n) hαβ i₁
  have hAlo:α≤(A:ℝ)/(P-1):=hA.1
  have hBhi:(B:ℝ)/(P-1)≤β:=hB.2
  have hWidth:(B:ℝ)-A<P-1:=by
    have he:(B:ℝ)/(P-1)<(A:ℝ)/(P-1)+1:=hBhi.trans_lt (hβ1.trans_le (by linarith [hAlo]))
    rw [div_add_one hDen.ne'] at he
    linarith [(div_lt_div_iff_of_pos_right hDen).1 he]
  have hResidue:(d:ℤ)∣B-A-1:=by
    simpa [A,B,i₀,i₁] using Digits.code_residue hn hαβ hc D i₀ i₁
  refine ⟨A,B,rfl,rfl,hAB,hWidth,hResidue,?_⟩
  intro q hq j hj
  let m:=j-1
  let l:=q-j
  let w:=List.replicate m i₀++[i₁]++List.replicate l i₀
  have hj1:1≤j:=hj.1
  have hj2:j≤q:=hj.2
  have hml:m+1+l=q:=by dsimp [m,l];omega
  have hWlen:w.length=q:=by simp only [w,List.length_append,List.length_replicate,List.length_singleton];omega
  have hExtCode:(externalCode n D.a w:ℝ)*(P-1)=(A:ℝ)*(P^q-1)+((B:ℝ)-A)*P^l*(P-1):=by
    simpa only [w,P,A,B,hml,pow_mul] using one_digit_word_code n D.a i₀ i₁ m l
  have hInternalCode:(internalCode w:ℝ)*((d:ℝ)-1)=(i:ℝ)*((d:ℝ)^q-1)+(d:ℝ)^l*((d:ℝ)-1):=by
    have h:=one_digit_word_code 1 (fun j:Fin d=>(j.val:ℤ)) i₀ i₁ m l
    change (externalCode 1 (fun j:Fin d=>(j.val:ℤ)) w:ℝ)*_=_ at h
    rw [←internalCode_eq_externalCode] at h
    push_cast at h
    simp only [pow_one,one_mul,hml,i₀,i₁,Nat.cast_add,Nat.cast_one] at h
    convert h using 1 <;> ring
  have hPq:0<P^q-1:=sub_pos.2 (one_lt_pow₀ hP (by omega))
  have hdq:0<(d:ℝ)^q-1:=sub_pos.2 (one_lt_pow₀ hdR (by omega))
  have hIntern:(internalCode w:ℝ)/((d:ℝ)^q-1)=(i:ℝ)/((d:ℝ)-1)+(d:ℝ)^l/((d:ℝ)^q-1):=by
    field_simp [hdq.ne',(sub_pos.2 hdR).ne']
    nlinarith [hInternalCode]
  let γ:=gam d n A B q j
  have hγEq:(externalCode n D.a w:ℝ)/((d:ℝ)^(n*w.length)-1)=γ:=by
    rw [hWlen,pow_mul]
    unfold γ gam theta
    rw [pow_mul,pow_mul]
    change (externalCode n D.a w:ℝ)/(P^q-1)=A/(P-1)+P^l*(B-A)/(P^q-1)
    field_simp [hDen.ne',hPq.ne']
    nlinarith [hExtCode]
  have hCoeff:0<P^l*(P-1)/(P^q-1):=div_pos (mul_pos (pow_pos hP0 _) hDen) hPq
  have hCoeff1:P^l*(P-1)/(P^q-1)<1:=by
    have hl:l≤q-1:=by dsimp [l];omega
    have hh:P^l≤P^(q-1):=pow_le_pow_right₀ hP.le hl
    have hh1:1<P^(q-1):=one_lt_pow₀ hP (by omega)
    apply (div_lt_one hPq).2
    have he:P^q=P^(q-1)*P:=by rw [←pow_succ,show q-1+1=q by omega]
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_right hh hDen.le]
  have hγI:γ∈Ioo α β:=by
    have hG:γ=(A:ℝ)/(P-1)+P^l*(B-A)/(P^q-1):=by unfold γ gam theta;rw [pow_mul,pow_mul]
    rw [hG]
    have hpos':0<(B:ℝ)-A := sub_pos.2 (by exact_mod_cast hAB)
    have hpos:0<P^l*(B-A)/(P^q-1):=div_pos (mul_pos (pow_pos hP0 _) hpos') hPq
    refine ⟨by linarith [hAlo],?_⟩
    have he:P^l*(B-A)/(P^q-1)=(P^l*(P-1)/(P^q-1))*((B-A)/(P-1)):=by field_simp
    rw [he]
    have hh:=mul_lt_mul_of_pos_right hCoeff1 (div_pos hpos' hDen)
    rw [one_mul,sub_div] at hh
    rw [sub_div]
    linarith [hBhi]
  have hLand:=actual_word_landing hn hc D w (by rw [hWlen];omega) (by rwa [hγEq])
  rw [hγEq,hWlen,hIntern] at hLand
  exact ⟨hγI,hLand⟩

end GeneralMultibrot.UnboundedActualSiblingAllBinWords
