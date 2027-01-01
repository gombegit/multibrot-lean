/- Literal one-neighbor-digit satellite words at the genuine center.
Their physical periodic ray landing is proved, not presumed from
a higher-degree tuning formula. -/
module
public import GeneralMultibrot.UnboundedActualSiblingWords
public import GeneralMultibrot.UnboundedActualSiblingDigitOrientation
public import GeneralMultibrot.UnboundedSiblingAnglesGeneral
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualSiblingOneDigit
open UnboundedActualSiblingWords UnboundedActualSiblingDigitSystem
open UnboundedActualSiblingDigitResidue UnboundedActualSiblingDigitOrientation
open UnboundedSiblingAnglesGeneral
open CenterPhaseDynamics ActualDynamicalRayOrder ActualRayStripPullback
set_option maxHeartbeats 3000000

theorem internal_append {d:ℕ} (u v:List (Fin d)):
    internalCode (u++v)=internalCode u*d^v.length+internalCode v:=by
  induction u with
  | nil=>simp [internalCode]
  | cons j u ih=>
    simp only [List.cons_append,internalCode,List.length_append,ih]
    rw [pow_add]
    ring

theorem external_append {d:ℕ} (n:ℕ) (a:Fin d→ℤ) (u v:List (Fin d)):
    externalCode n a (u++v)=externalCode n a u*(d:ℤ)^(n*v.length)+externalCode n a v:=by
  induction u with
  | nil=>simp [externalCode]
  | cons j u ih=>
    simp only [List.cons_append,externalCode,List.length_append,Nat.mul_add,ih,pow_add]
    ring

theorem internal_zero_replicate {d:ℕ} (i:Fin d) (hi:i.val=0) (m:ℕ):
    internalCode (List.replicate m i)=0:=by
  induction m with
  | zero=>simp [internalCode]
  | succ m ih=>simp [List.replicate_succ,internalCode,hi,ih]

theorem external_replicate_mul {d:ℕ} (n:ℕ) (a:Fin d→ℤ) (i:Fin d) (m:ℕ):
    externalCode n a (List.replicate m i)*((d:ℤ)^n-1)=a i*((d:ℤ)^(n*m)-1):=by
  induction m with
  | zero=>simp [externalCode]
  | succ m ih=>
    simp only [List.replicate_succ,externalCode,List.length_replicate,Nat.mul_succ,pow_add]
    rw [add_mul,ih]
    ring

/-- The actual q distinct ray phases of the first positive cyclic
digit orbit on the critical-value Fatou boundary. No assertion
about their parameter landing is included in this theorem. -/
theorem actual_one_digit_center_cycle {d n:ℕ} {hd:2≤d} {c:ℂ}
    {G:MarkedPhaseFamily d n c} {α β:ℝ} (hn:2≤n) (hαβ:α<β) (hβ1:β<α+1)
    (hc:IsCenter d c n) (D:Digits d n hd c G α β)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,α)) (𝓝[>]0) (𝓝 (G.H 1 1)))
    (hNo:∀ θ∈Ioo α β,¬Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 (G.H 1 1))) :
    ∃ A B:ℤ,theta d n A=α ∧ A<B ∧ (B:ℝ)-A<(d:ℝ)^n-1 ∧
      (d:ℤ)∣B-A-1 ∧
      ∀ q≥2,∀ j∈Icc (1:ℕ) q,
        gam d n A B q j∈Ioo α β ∧
        Tendsto (fun t=>physicalStrip hd c (t,gam d n A B q j)) (𝓝[>]0)
          (𝓝 (G.H 1 (phaseAngle ((d:ℝ)^(q-j)/((d:ℝ)^q-1))))) := by
  let i₀:Fin d:=⟨0,by omega⟩
  let i₁:Fin d:=⟨1,by omega⟩
  let A:=D.a i₀
  let B:=D.a i₁
  have hEnds:=actual_endpoint_digit_orientation hn hαβ hβ1 hc D hA hNo
  have hA0:theta d n A=α:=hEnds.1
  have hdR:(1:ℝ)<d:=by exact_mod_cast (show 1<d by omega)
  let P:ℝ:=(d:ℝ)^n
  have hP:1<P:=one_lt_pow₀ hdR (by omega)
  have hP0:0<P:=zero_lt_one.trans hP
  have hC:=D.closed_angle (by omega:0<n) hαβ i₁
  have hDen:0<P-1:=sub_pos.2 hP
  have hABle:A≤B:=by
    have h: (A:ℝ)/(P-1)≤B/(P-1):=hA0.le.trans hC.1
    exact_mod_cast (div_le_div_iff_of_pos_right hDen).1 h
  have hAB:A<B:=lt_of_le_of_ne hABle (fun h=>by
    have he:=congrArg Fin.val (Digits.code_injective hn hαβ hc D h)
    norm_num [i₀,i₁] at he)
  have hABR:(A:ℝ)<B:=by exact_mod_cast hAB
  have hWidth:(B:ℝ)-A<P-1:=by
    have hAdiv:(A:ℝ)/(P-1)=α:=hA0
    have h : (B:ℝ)/(P-1)<(A:ℝ)/(P-1)+1:=hC.2.trans_lt (by rw [hAdiv];exact hβ1)
    rw [div_add_one hDen.ne'] at h
    linarith [(div_lt_div_iff_of_pos_right hDen).1 h]
  have hResidue:(d:ℤ)∣B-A-1:=by
    simpa [A,B,i₀,i₁] using Digits.code_residue hn hαβ hc D i₀ i₁
  refine ⟨A,B,hA0,hAB,hWidth,hResidue,?_⟩
  intro q hq j hj
  let m:=j-1
  let l:=q-j
  let w:=List.replicate m i₀++[i₁]++List.replicate l i₀
  have hj1:1≤j:=hj.1
  have hj2:j≤q:=hj.2
  have hml:m+1+l=q:=by dsimp [m,l];omega
  have hWlen:w.length=q:=by simp only [w,List.length_append,List.length_replicate,List.length_singleton];omega
  have hI:internalCode w=d^l:=by
    simp only [w,internal_append,List.length_replicate,internal_zero_replicate i₀ rfl,zero_mul,zero_add,internalCode,pow_zero,mul_one,add_zero]
    simp [i₁]
  have hExtCode:(externalCode n D.a w:ℝ)*(P-1)=(A:ℝ)*(P^q-1)+((B:ℝ)-A)*P^l*(P-1):=by
    have ha:=external_replicate_mul n D.a i₀ m
    have hb:=external_replicate_mul n D.a i₀ l
    have haR:(externalCode n D.a (List.replicate m i₀):ℝ)*(P-1)=(A:ℝ)*(P^m-1):=by
      have hh:(externalCode n D.a (List.replicate m i₀):ℝ)*((d:ℝ)^n-1)=(D.a i₀:ℝ)*((d:ℝ)^(n*m)-1):=by exact_mod_cast ha
      rw [pow_mul] at hh
      exact hh
    have hbR:(externalCode n D.a (List.replicate l i₀):ℝ)*(P-1)=(A:ℝ)*(P^l-1):=by
      have hh:(externalCode n D.a (List.replicate l i₀):ℝ)*((d:ℝ)^n-1)=(D.a i₀:ℝ)*((d:ℝ)^(n*l)-1):=by exact_mod_cast hb
      rw [pow_mul] at hh
      exact hh
    simp only [w,external_append,List.length_replicate,externalCode,List.length_nil,Nat.mul_zero,pow_zero,mul_one,add_zero]
    push_cast
    simp only [pow_mul,List.length_singleton,pow_one]
    change (((externalCode n D.a (List.replicate m i₀):ℝ)*P+B)*P^l+
      externalCode n D.a (List.replicate l i₀))*(P-1)=_
    calc
      _=(externalCode n D.a (List.replicate m i₀):ℝ)*(P-1)*P*P^l+B*P^l*(P-1)+(externalCode n D.a (List.replicate l i₀):ℝ)*(P-1):=by ring
      _=_:=by rw [haR,hbR,←hml,pow_add,pow_succ];ring
  let gam₀:=gam d n A B q j
  have hPq:0<P^q-1:=sub_pos.2 (one_lt_pow₀ hP (by omega))
  have hγEq:(externalCode n D.a w:ℝ)/((d:ℝ)^(n*w.length)-1)=gam₀:=by
    rw [hWlen,pow_mul]
    unfold gam₀ gam theta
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
  have hγI:gam₀∈Ioo α β:=by
    have hG:gam₀=α+P^l*(B-A)/(P^q-1):=by unfold gam₀ gam;rw [hA0,pow_mul,pow_mul]
    rw [hG]
    have hpos:0<P^l*(B-A)/(P^q-1):=div_pos (mul_pos (pow_pos hP0 _) (sub_pos.2 hABR)) hPq
    refine ⟨by linarith,?_⟩
    have hBfrac:(B:ℝ)/(P-1)≤β:=hC.2
    have hBdiff:(B-A)/(P-1)≤β-α:=by
      rw [sub_div]
      have hAdiv:(A:ℝ)/(P-1)=α:=hA0
      linarith
    have he : P^l*(B-A)/(P^q-1)=
      (P^l*(P-1)/(P^q-1))*((B-A)/(P-1)):=by field_simp
    rw [he]
    have hpos':0<(B:ℝ)-A := sub_pos.2 hABR
    have hh:=mul_lt_mul_of_pos_right hCoeff1 (div_pos hpos' hDen)
    linarith
  have hLand:=actual_word_landing hn hc D w (by rw [hWlen];omega) (by rwa [hγEq])
  rw [hγEq,hI,hWlen,Nat.cast_pow] at hLand
  exact ⟨hγI,hLand⟩

end GeneralMultibrot.UnboundedActualSiblingOneDigit
