/- A real invariant logarithmic access with an actual holomorphic
collar yields a literal positively oriented analytic Jordan contour
in the multiplier cylinder quotient. Injectivity is obtained by
backshift-normalized physical real-ray injectivity, not assumed in
the quotient. -/
module
public import GeneralMultibrot.ActualAKLSPeriodicAnalyticDescent
public import GeneralMultibrot.ActualAKLSAnalyticAnnularContour

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedPLYLin GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.ActualAKLSHomotheticLogLift GeneralMultibrot.ActualAKLSPeriodicAnalyticDescent
open GeneralMultibrot.ActualAKLSAnalyticAnnularContour
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.ActualLowAnnularJordanCollar
namespace GeneralMultibrot.ActualAKLSAccessQuotient
set_option maxHeartbeats 4500000

lemma accessRect_convex (e:ℝ):Convex ℝ (accessRect e):=by
  have he:accessRect e=Complex.reCLM ⁻¹' Ioo (-e) (1+e)∩
      Complex.imCLM ⁻¹' Ioo (-e) e:=by ext z;simp [accessRect,Set.mem_inter_iff];tauto
  rw [he]
  exact ((convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap)

lemma real_deck_shift {L:ℝ→ℂ}{v:ℂ}(hL:∀t,L (t+1)=L t+v)(n:ℤ)(t:ℝ):
    L (t+(n:ℝ))=L t+(n:ℂ)*v:=by
  have hh(w:ℝ)(k:ℕ):L (w+(k:ℝ))=L w+(k:ℂ)*v:=by
    induction k with
    | zero=>simp
    | succ k ih=>
      rw [show w+((k+1:ℕ):ℝ)=w+(k:ℝ)+1 by push_cast;ring,hL,ih]
      push_cast;ring
  cases n with
  | ofNat k=>exact_mod_cast hh t k
  | negSucc k=>
    have he:=hh (t+(Int.negSucc k:ℝ)) (k+1)
    rw [show t+(Int.negSucc k:ℝ)+((k+1:ℕ):ℝ)=t by push_cast;ring] at he
    push_cast at he ⊢
    linear_combination -he

theorem actual_holomorphic_access_quotient {e:ℝ}(he:0<e)(he1:e<1/2)
    {η:ℂ→ℂ}{L:ℝ→ℂ}{v:ℂ}(hv:v≠0)
    (hη:DifferentiableOn ℂ η (accessRect e))(hη0:∀z∈accessRect e,η z≠0)
    (hηD:∀t:ℝ,t∈Icc (0:ℝ) 1→ deriv η (t:ℂ)≠0)
    (hStep:∀z∈accessRect e,z+1∈accessRect e→η (z+1)=exp v*η z)
    (hL:Continuous L)(hSL:∀t,L (t+1)=L t+v)
    (hLI:Injective (fun t:ℝ=>exp (L t)))
    (hAgree:∀t∈Ioo (-e) (1+e),η (t:ℂ)=exp (L t)):
    ∃h>0,h<e∧∃P:ℂ→ℂ,DifferentiableOn ℂ P (annularBand h)∧InjOn P (annularBand h)∧
      (∀w∈annularBand h,P w≠0)∧
      (∃c:ℂ,∀t:ℝ,t∈Icc (0:ℝ) 1→ P (annularExp ((t:ℂ)*I))=
        exp (angularDeck*(L t+c)/v))∧
      wind (fun t:ℝ=>P (annularExp ((t:ℂ)*I))) 0=1:=by
  let U:=accessRect e
  let I₀:=Ioo (-e) (1+e)
  have hReal(t:ℝ)(ht:t∈I₀):(t:ℂ)∈U:=⟨ht.1,ht.2,by simpa using neg_lt_zero.2 he,by simpa using he⟩
  have h0:(0:ℝ)∈I₀:=⟨by linarith,by linarith⟩
  have h1:(1:ℝ)∈I₀:=⟨by linarith,by linarith⟩
  obtain ⟨ℓ,hℓ,hℓE⟩:=exists_log (accessRect_open e) (accessRect_convex e) ⟨0,by simpa using hReal 0 h0⟩ hη hη0
  let c:=ℓ 0-L 0
  have hLC(t:ℝ)(ht:t∈I₀):ℓ (t:ℂ)=L t+c:=by
    have h:=log_unique (S:=I₀) isPreconnected_Ioo
      (L₁:=fun t:ℝ=>ℓ (t:ℂ)) (L₂:=L)
      (hℓ.continuousOn.comp continuous_ofReal.continuousOn hReal)
      hL.continuousOn (fun t ht=>by rw [hℓE _ (hReal t ht),hAgree t ht]) h0 ht
    change ℓ (t:ℂ)-ℓ 0=L t-L 0 at h
    dsimp [c];linear_combination h
  have hLC₀:ℓ 1=ℓ 0+v:=by
    have h:=hLC 1 h1
    have hh:=hSL 0
    simp only [zero_add] at hh
    change ℓ 1=L 1+c at h
    rw [hh] at h
    dsimp [c] at h
    linear_combination h
  let W:=U∩(fun z:ℂ=>z+1)⁻¹' U
  have hWo:IsOpen W:=(accessRect_open e).inter ((accessRect_open e).preimage (by fun_prop))
  have hWpc:IsPreconnected W:=by
    simpa only [W,U,add_comm] using ((accessRect_convex e).inter
      ((accessRect_convex e).translate_preimage_right (1:ℂ))).isPreconnected
  have hW0:(0:ℂ)∈W:=⟨by simpa using hReal 0 h0,by change (0:ℂ)+1∈U;simpa using hReal 1 h1⟩
  have hWLog(z:ℂ)(hz:z∈W):ℓ (z+1)=ℓ z+v:=by
    have heq:=log_unique hWpc
      (L₁:=fun z:ℂ=>ℓ (z+1)) (L₂:=fun z:ℂ=>ℓ z+v)
      (hℓ.continuousOn.comp (by fun_prop) (fun w hw=>hw.2))
      ((hℓ.continuousOn.mono inter_subset_left).add continuousOn_const)
      (fun w hw=>by rw [hℓE _ hw.2,exp_add,hℓE _ hw.1,hStep _ hw.1 hw.2,mul_comm])
      hW0 hz
    simp only [zero_add] at heq
    rw [hLC₀] at heq
    linear_combination heq
  let F:ℂ→ℂ:=fun z=>exp (angularDeck*ℓ z/v)
  have hFd:DifferentiableOn ℂ F U:=Complex.differentiable_exp.differentiableOn.comp
    ((hℓ.const_mul angularDeck).div_const v) (mapsTo_univ _ _)
  have hPer(z:ℂ)(hz:z∈U)(hz':z+1∈U):F (z+1)=F z:=by
    dsimp [F]
    rw [hWLog z ⟨hz,hz'⟩,mul_add,add_div,mul_div_cancel_right₀ _ hv,exp_add,exp_angularDeck,mul_one]
  have hDer(t:ℝ)(ht:t∈Icc (0:ℝ) 1):deriv F (t:ℂ)≠0:=by
    have htr:t∈I₀:=⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hz:=hReal _ htr
    have hLeq:exp∘ℓ=ᶠ[𝓝 (t:ℂ)]η:=Filter.eventually_of_mem ((accessRect_open e).mem_nhds hz) hℓE
    have hLd:deriv ℓ (t:ℂ)≠0:=by
      have heq:=((hasDerivAt_exp (ℓ (t:ℂ))).comp _ ((hℓ.differentiableAt
        ((accessRect_open e).mem_nhds hz))).hasDerivAt).deriv
      rw [hLeq.deriv_eq] at heq
      intro h
      rw [h,mul_zero] at heq
      exact hηD t ht heq
    have hD' := ((hasDerivAt_exp (angularDeck*ℓ (t:ℂ)/v)).comp (t:ℂ)
      (((hℓ.differentiableAt ((accessRect_open e).mem_nhds hz)).hasDerivAt.const_mul angularDeck).div_const v)).deriv
    change deriv F (t:ℂ)≠0
    rw [show deriv F (t:ℂ)=_ from hD']
    exact mul_ne_zero (exp_ne_zero _) (div_ne_zero (mul_ne_zero angularDeck_ne hLd) hv)
  have hFI(s:ℝ)(hs:s∈Ico (0:ℝ) 1)(t:ℝ)(ht:t∈Ico (0:ℝ) 1)(heq:F (s:ℂ)=F (t:ℂ)):s=t:=by
    obtain ⟨k,hEq⟩:=exp_eq_exp_iff_exists_int.1 heq.symm
    have hs':s∈I₀:=⟨by linarith [hs.1],by linarith [hs.2]⟩
    have ht':t∈I₀:=⟨by linarith [ht.1],by linarith [ht.2]⟩
    have heq':ℓ (t:ℂ)=ℓ (s:ℂ)+(k:ℂ)*v:=by
      change angularDeck*ℓ (t:ℂ)/v=angularDeck*ℓ (s:ℂ)/v+(k:ℂ)*angularDeck at hEq
      apply mul_left_cancel₀ angularDeck_ne
      field_simp [hv] at hEq
      linear_combination hEq
    rw [hLC s hs',hLC t ht'] at heq'
    have hvEq:L t=L s+(k:ℂ)*v:=by linear_combination heq'
    rw [←real_deck_shift hSL] at hvEq
    have hT:t=s+(k:ℝ):=hLI (congrArg exp hvEq)
    have hk₁:(k:ℝ)<1:=by linarith [hs.1,ht.2]
    have hk₂:(-1:ℝ)<k:=by linarith [ht.1,hs.2]
    have hk₁':k<1:=by exact_mod_cast hk₁
    have hk₂':(-1:ℤ)<k:=by exact_mod_cast hk₂
    have hk0:k=0:=by omega
    simpa [hk0] using hT.symm
  have hW:wind (fun t:ℝ=>F (t:ℂ)) 0=1:=by
    let M:ℝ→ℂ:=fun t=>angularDeck*ℓ (t:ℂ)/v
    have hM:ContinuousOn M (Icc (0:ℝ) 1):=((hℓ.continuousOn.comp continuous_ofReal.continuousOn
      (fun t ht=>hReal _ ⟨by linarith [ht.1],by linarith [ht.2]⟩)).const_mul angularDeck).div_const v
    have hW:=wind_eq (J:=fun t:ℝ=>F (t:ℂ)) (q:=0) hM (fun t _=>by simp [M,F])
    have hE:M 1-M 0=angularDeck:=by
      dsimp [M];simp only [ofReal_one,ofReal_zero,hLC₀,mul_add,add_div,mul_div_cancel_right₀ _ hv]
      ring
    rw [hE] at hW
    change angularDeck=angularDeck*wind (fun t:ℝ=>F (t:ℂ)) 0 at hW
    exact mul_left_cancel₀ angularDeck_ne (by rw [←hW,mul_one])
  obtain ⟨h,hp,hh,P,hPd,hPi,hPn,hP,hPw⟩:=actual_periodic_analytic_descent he he1 hFd hPer
    (fun z _=>exp_ne_zero _) hDer hFI hW
  refine ⟨h,hp,hh,P,hPd,hPi,hPn,⟨c,?_⟩,hPw⟩
  intro t ht
  rw [hP t ht]
  dsimp [F]
  rw [hLC t ⟨by linarith [ht.1],by linarith [ht.2]⟩]

end GeneralMultibrot.ActualAKLSAccessQuotient
