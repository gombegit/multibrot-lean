/- Lift a genuine repelling homogeneous QC conjugacy to the logarithmic
plane. The angular deck is derived by compactly supported localization
and actual winding homotopy, and the dynamical deck is calibrated by
a true common invariant access. The exponential lift retains its exact
maximal distortion, not merely abstract topological covering data. -/
module
public import GeneralMultibrot.ActualAKLSFragmentBundle
public import GeneralMultibrot.ActualAKLSHomotheticQCExtension
public import GeneralMultibrot.ActualAKLSPowerQCLift
public import GeneralMultibrot.ActualAKLSQCLocalDistortion
public import GeneralMultibrot.ActualAKLSLocalContactWindingBundle
public import GeneralMultibrot.ParamRaySide

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ComplexConjugate
open GeneralMultibrot
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.ActualAKLSLocalQCGlobal GeneralMultibrot.ActualAKLSPowerQCLift
open GeneralMultibrot.ActualAKLSQCLocalDistortion GeneralMultibrot.ActualAKLSCompactQCFragment
open GeneralMultibrot.CanonicalWinding
namespace GeneralMultibrot.ActualAKLSHomotheticLogLift
set_option maxHeartbeats 5000000

def angularDeck:ℂ:=2*(Real.pi:ℂ)*I

lemma angularDeck_ne:angularDeck≠0:=by
  unfold angularDeck
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero

lemma exp_angularDeck:exp angularDeck=1:=exp_eq_one_iff.2 ⟨1,by simp [angularDeck,mul_assoc]⟩

theorem actual_positive_angular_wind {H:ℂ→ℂ}{b:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H b)(h0:H 0=0):
    wind (fun t:ℝ=>H (exp ((t:ℂ)*angularDeck))) 0=1:=by
  obtain ⟨G,bG,hG,⟨V,hVo,hKV,hGH⟩,R,hOut⟩:=actual_compact_QC_fragment hH
    (isCompact_closedBall (0:ℂ) 1) (⟨0,mem_closedBall_self zero_le_one⟩)
  have hG0:G 0=0:=(hGH (hKV (mem_closedBall_self zero_le_one))).trans h0
  let r:ℝ:=max R 1+1
  have hr:1≤r:=by dsimp [r];linarith [le_max_right R 1]
  have hRr:R≤r:=by dsimp [r];linarith [le_max_left R 1]
  have hExp(t:ℝ):‖exp ((t:ℂ)*angularDeck)‖=1:=by
    rw [norm_exp];simp [angularDeck,mul_re,mul_im]
  let A:ℝ→ℂ:=fun t=>H (exp ((t:ℂ)*angularDeck))
  let B:ℝ→ℂ:=fun t=>(r:ℂ)*exp ((t:ℂ)*angularDeck)
  let F:ℂ→ℂ:=fun z=>G ((((1-z.re)+r*z.re:ℝ):ℂ)*exp ((z.im:ℂ)*angularDeck))
  have hHom:FreeHtpy ({0}:Set ℂ)ᶜ A B:=by
    refine ⟨F,?_,?_,?_,?_,?_⟩
    · exact (hG.1.1.continuous.comp (by fun_prop : Continuous (fun z:ℂ=>
        (((1-z.re)+r*z.re:ℝ):ℂ)*exp ((z.im:ℂ)*angularDeck)))).continuousOn
    · intro z hz
      have hs:0<(1-z.re)+r*z.re:=by
        have ha:z.re∈Icc (0:ℝ) 1:=hz.1
        nlinarith [mul_nonneg ha.1 (sub_nonneg.2 hr)]
      exact fun he=>mul_ne_zero (by exact_mod_cast hs.ne') (exp_ne_zero _)
        (hG.1.1.injective (he.trans hG0.symm))
    · intro t ht
      have hu:exp ((t:ℂ)*angularDeck)∈closedBall (0:ℂ) 1:=
        mem_closedBall_zero_iff.2 (hExp t).le
      simpa [F,A] using hGH (hKV hu)
    · intro t ht
      have he:‖(r:ℂ)*exp ((t:ℂ)*angularDeck)‖=r:=by
        rw [norm_mul,norm_real,Real.norm_of_nonneg (zero_le_one.trans hr),hExp,mul_one]
      simpa [F,B] using hOut _ (he.symm ▸ hRr)
    · intro s hs
      have he:exp angularDeck=1:=exp_angularDeck
      simp [F,add_mul,exp_add,he]
  have hW:=hHom.wind_eq (show (0:ℂ)∉({0}:Set ℂ)ᶜ by simp)
  have hL:Continuous (fun t:ℝ=>log (r:ℂ)+(t:ℂ)*angularDeck):=by fun_prop
  have hExpL(t:ℝ):exp (log (r:ℂ)+(t:ℂ)*angularDeck)=B t-0:=by
    rw [exp_add,exp_log (by exact_mod_cast (zero_lt_one.trans_le hr).ne')];simp [B]
  have hB:=wind_eq hL.continuousOn (fun t _=>hExpL t)
  have hB':angularDeck=angularDeck*wind B 0:=by
    simpa [angularDeck] using hB
  have hBW:wind B 0=1:=mul_left_cancel₀ angularDeck_ne (by simpa using hB'.symm)
  exact hW.trans hBW

lemma continuous_log_increment {E:ℂ→ℂ}(he:Continuous E){u v:ℂ}
    (hExp:∀z,exp (E (z+u))=exp (E z+v)):
    ∀z,E (z+u)-E z=E u-E 0:=by
  intro z
  have h:=log_unique (S:=(univ:Set ℂ)) isPreconnected_univ
    (L₁:=fun z=>E (z+u)) (L₂:=fun z=>E z+v)
    (he.comp (by fun_prop)).continuousOn (he.add continuous_const).continuousOn
    (fun z _=>hExp z) (x:=0) (y:=z) (mem_univ _) (mem_univ _)
  simp only [zero_add] at h
  linear_combination h

lemma int_deck_shift {E:ℂ→ℂ}{u v:ℂ}(h:∀z,E (z+u)=E z+v)(n:ℤ)(z:ℂ):
    E (z+(n:ℂ)*u)=E z+(n:ℂ)*v:=by
  have hN(w:ℂ)(k:ℕ):E (w+(k:ℂ)*u)=E w+(k:ℂ)*v:=by
    induction k with
    | zero=>simp
    | succ k ih=>
      rw [show w+((k+1:ℕ):ℂ)*u=(w+(k:ℂ)*u)+u by push_cast;ring,h,ih]
      push_cast;ring
  cases n with
  | ofNat k=>exact_mod_cast hN z k
  | negSucc k=>
    have he:=hN (z+(Int.negSucc k:ℂ)*u) (k+1)
    rw [show z+(Int.negSucc k:ℂ)*u+((k+1:ℕ):ℂ)*u=z by push_cast;ring] at he
    push_cast at he ⊢
    linear_combination -he

theorem actual_homothetic_log_topology {H:ℂ→ℂ}{b:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H b)(h0:H 0=0)
    {u v:ℂ}(hEq:∀z,H (exp u*z)=exp v*H z)
    {L M:ℝ→ℂ}(hL:Continuous L)(hM:Continuous M)
    (hLu:∀t,L (t+1)=L t+u)(hMv:∀t,M (t+1)=M t+v)
    {T:ℝ}(hCal:∀t≤T,exp (M t)=H (exp (L t))):
    ∃E:ℂ→ℂ,IsHomeomorph E∧(∀z,exp (E z)=H (exp z))∧
      (∀z,E (z+angularDeck)=E z+angularDeck)∧∀z,E (z+u)=E z+v:=by
  have hHn(z:ℂ)(hz:z≠0):H z≠0:=fun h=>hz (hH.1.1.injective (h.trans h0.symm))
  obtain ⟨E,hEc,hEE⟩:=GeneralMultibrot.ParamRays.Side.exists_lift
    (hH.1.1.continuous.comp Complex.continuous_exp) (fun z=>hHn _ (exp_ne_zero z)) (0:ℂ)
  change ∀z:ℂ,exp (E z)=H (exp z) at hEE
  have hInc:=continuous_log_increment hEc (u:=angularDeck) (v:=0) (fun z=>by
    rw [hEE,exp_add,exp_angularDeck,mul_one,add_zero,hEE])
  have haW:=wind_eq (L:=fun t:ℝ=>E ((t:ℂ)*angularDeck))
    (J:=fun t:ℝ=>H (exp ((t:ℂ)*angularDeck))) (q:=0)
    (hEc.comp (by fun_prop)).continuousOn (fun t _=>by rw [hEE,sub_zero])
  have ha:E angularDeck-E 0=angularDeck:=by
    rw [actual_positive_angular_wind hH h0] at haW
    simpa only [ofReal_one,ofReal_zero,one_mul,zero_mul,
      mul_one,angularDeck] using haW
  have hA:∀z,E (z+angularDeck)=E z+angularDeck:=fun z=>by
    have h:=hInc z
    rw [ha] at h
    linear_combination h
  have hDu:=continuous_log_increment hEc (u:=u) (v:=v) (fun z=>by
    rw [hEE,exp_add,mul_comm (exp z),hEq,exp_add,hEE,mul_comm])
  have hC:=log_unique (S:=Iic T) isPreconnected_Iic
    (L₁ := E ∘ L) (L₂ := M) (hEc.comp hL).continuousOn hM.continuousOn
    (fun t ht=>by change exp (E (L t))=exp (M t);rw [hEE,hCal t ht])
    (x:=T-1) (y:=T) (by simp) (by simp)
  have hΔ:E (L (T-1)+u)-E (L (T-1))=v:=by
    have h₁:=hLu (T-1)
    have h₂:=hMv (T-1)
    rw [sub_add_cancel] at h₁ h₂
    change E (L T)-E (L (T-1))=M T-M (T-1) at hC
    rw [h₁,h₂] at hC
    linear_combination hC
  have hD:∀z,E (z+u)=E z+v:=by
    intro z
    have h:=hDu z
    rw [←hDu (L (T-1)),hΔ] at h
    linear_combination h
  have hEi:Injective E:=by
    intro z w he
    have hExp:exp w=exp z:=hH.1.1.injective (by rw [←hEE,←hEE,he])
    obtain ⟨m,hm⟩:=exp_eq_exp_iff_exists_int.1 hExp
    have hm':w=z+(m:ℂ)*angularDeck:=by simpa [angularDeck,mul_assoc] using hm
    rw [hm',int_deck_shift hA] at he
    have h0m:(m:ℂ)=0:=(mul_eq_zero.1 (show (m:ℂ)*angularDeck=0 by linear_combination -he)).resolve_right angularDeck_ne
    have hm0:m=0:=by exact_mod_cast h0m
    simp [hm',hm0]
  have hEs:Surjective E:=by
    intro y
    obtain ⟨x,hx⟩:=hH.1.1.surjective (exp y)
    have hx0:x≠0:=fun h=>exp_ne_zero y (hx.symm.trans (h ▸ h0))
    have he:exp y=exp (E (log x)):=by rw [hEE,exp_log hx0,hx]
    obtain ⟨m,hm⟩:=exp_eq_exp_iff_exists_int.1 he
    refine ⟨log x+(m:ℂ)*angularDeck,?_⟩
    rw [int_deck_shift hA]
    simpa [angularDeck,mul_assoc] using hm.symm
  exact ⟨E,⟨hEc,(fun U hU=>hU.image_of_continuousOn_of_injOn (E:=ℂ) (F:=ℂ)
      hEc.continuousOn hEi.injOn rfl),hEi,hEs⟩,hEE,hA,hD⟩

theorem actual_ae_pull_exp {P:ℂ→Prop}(hP:∀ᵐ z:ℂ,P z):
    ∀ᵐ z:ℂ,P (exp z):=by
  rw [ae_iff]
  let S:={z:ℂ|¬P (exp z)}
  apply measure_null_of_locally_null S
  intro z hz
  obtain ⟨F,bF,hF,hE⟩:=qc_extend_holomorphic_germ
    (show ContDiff ℂ 1 exp from Complex.contDiff_exp) (by rw [Complex.deriv_exp];exact exp_ne_zero z)
  obtain ⟨O,hOE,hOo,hzO⟩:=_root_.mem_nhds_iff.mp hE
  refine ⟨S∩O,inter_mem_nhdsWithin S (hOo.mem_nhds hzO),?_⟩
  have hGood:=actual_qc_ae_pull hF hP
  refine measure_mono_null ?_ (ae_iff.mp hGood)
  intro w hw h
  exact hw.1 (hOE hw.2 ▸ h)

theorem actual_exp_QC_lift {H E:ℂ→ℂ}{b:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H b)(hE:IsHomeomorph E)
    (hEq:∀z,exp (E z)=H (exp z)):
    ∃bE:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic E bE∧bE.K≤b.K:=by
  have hExpD:ContDiff ℂ 1 exp:=Complex.contDiff_exp
  have hN(z:ℂ):deriv exp z≠0:=by rw [Complex.deriv_exp];exact exp_ne_zero z
  have hCE:exp∘E=H∘exp:=funext hEq
  have hLocal:∀z:ℂ,∃g:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic g bG∧g=ᶠ[𝓝 z]E:=by
    intro z
    obtain ⟨A,bA,hA,hAe⟩:=qc_extend_holomorphic_germ hExpD (hN z)
    obtain ⟨B,bB,hB,hBe⟩:=qc_extend_holomorphic_germ hExpD (hN (E z))
    let Bh:=hB.1.1.homeomorph B
    obtain ⟨bi,hi⟩:=hB.inverse_isQCAnalytic
    have hi':NoWanderingDomains.IsQCAnalytic Bh.symm bi:=hi
    obtain ⟨bHA,hHA⟩:=qc_comp hH hA
    obtain ⟨bG,hG⟩:=qc_comp hi' hHA
    let G:=Bh.symm∘H∘A
    refine ⟨G,bG,hG,?_⟩
    have hNear:B∘E=ᶠ[𝓝 z]exp∘E:=hBe.comp_tendsto hE.continuous.continuousAt
    filter_upwards [hAe,hNear] with w hw₁ hw₂
    apply Bh.injective
    change Bh (Bh.symm (H (A w)))=Bh (E w)
    rw [Bh.apply_symm_apply,hw₁]
    change H (exp w)=B (E w)
    exact (hEq w).symm.trans hw₂.symm
  have hEae:=local_comparisons_ae_differentiable hLocal
  have hHAe:=actual_ae_pull_exp (local_qc_ae_ratio hH b.one_le_K le_rfl)
  have hAE:∀ᵐ z:ℂ,DifferentiableAt ℝ E z∧dz E z≠0∧
      ‖dzbar E z/dz E z‖≤(b.K-1)/(b.K+1):=by
    filter_upwards [hEae,hHAe] with z hz hHz
    have hHol₁:DifferentiableAt ℂ exp z:=(hasDerivAt_exp z).differentiableAt
    have hHol₂:DifferentiableAt ℂ exp (E z):=(hasDerivAt_exp (E z)).differentiableAt
    obtain ⟨e₁,e₂⟩:=wirtinger_comp (F:=exp) (G:=E) (hHol₂.restrictScalars ℝ) hz
    obtain ⟨e₃,e₄⟩:=wirtinger_comp (F:=H) (G:=exp) hHz.1 (hHol₁.restrictScalars ℝ)
    rw [dz_eq_deriv_of_differentiableAt_complex hHol₂,dzbar_eq_zero_of_differentiableAt_complex hHol₂,
      zero_mul,add_zero] at e₁ e₂
    simp only [dz_eq_deriv_of_differentiableAt_complex hHol₁,dzbar_eq_zero_of_differentiableAt_complex hHol₁,
      map_zero,mul_zero,zero_add,add_zero] at e₃ e₄
    change dz (exp∘E) z=_ at e₁
    change dzbar (exp∘E) z=_ at e₂
    rw [hCE] at e₁ e₂
    have he1:deriv exp (E z)*dz E z=dz H (exp z)*deriv exp z:=e₁.symm.trans e₃
    have he2:deriv exp (E z)*dzbar E z=dzbar H (exp z)*conj (deriv exp z):=e₂.symm.trans e₄
    have hDz:dz E z≠0:=by
      intro h
      rw [h,mul_zero] at he1
      exact mul_ne_zero hHz.2.1 (hN z) he1.symm
    refine ⟨hz,hDz,?_⟩
    have hEqNorm₁:=congrArg norm he1
    have hEqNorm₂:=congrArg norm he2
    rw [norm_mul,norm_mul] at hEqNorm₁
    rw [norm_mul,norm_mul,norm_conj] at hEqNorm₂
    have hHbound:‖dzbar H (exp z)‖≤((b.K-1)/(b.K+1))*‖dz H (exp z)‖:=by
      have hh:=hHz.2.2
      rw [norm_div] at hh
      exact (div_le_iff₀ (norm_pos_iff.2 hHz.2.1)).1 hh
    rw [norm_div,div_le_iff₀ (norm_pos_iff.2 hDz)]
    apply le_of_mul_le_mul_left _ (norm_pos_iff.2 (hN (E z)))
    calc
      _=‖dzbar H (exp z)‖*‖deriv exp z‖:=hEqNorm₂
      _≤(((b.K-1)/(b.K+1))*‖dz H (exp z)‖)*‖deriv exp z‖:=
        mul_le_mul_of_nonneg_right hHbound (norm_nonneg _)
      _=‖deriv exp (E z)‖*(((b.K-1)/(b.K+1))*‖dz E z‖):=by
        calc
          _=((b.K-1)/(b.K+1))*(‖dz H (exp z)‖*‖deriv exp z‖):=by ring
          _=((b.K-1)/(b.K+1))*(‖deriv exp (E z)‖*‖dz E z‖):=by rw [hEqNorm₁]
          _=_:=by ring
  exact actual_qc_of_local_comparisons_ae_ratio hE b.one_le_K hAE hLocal

theorem actual_homothetic_double_deck_QC {H:ℂ→ℂ}{b:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H b)(h0:H 0=0)
    {u v:ℂ}(hEq:∀z,H (exp u*z)=exp v*H z)
    {L M:ℝ→ℂ}(hL:Continuous L)(hM:Continuous M)
    (hLu:∀t,L (t+1)=L t+u)(hMv:∀t,M (t+1)=M t+v)
    {T:ℝ}(hCal:∀t≤T,exp (M t)=H (exp (L t))):
    ∃E:ℂ→ℂ,∃bE:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic E bE∧bE.K≤b.K∧
      (∀z,exp (E z)=H (exp z))∧(∀z,E (z+angularDeck)=E z+angularDeck)∧
      ∀z,E (z+u)=E z+v:=by
  obtain ⟨E,hE,hEE,hA,hD⟩:=actual_homothetic_log_topology hH h0 hEq hL hM hLu hMv hCal
  obtain ⟨bE,hQC,hK⟩:=actual_exp_QC_lift hH hE hEE
  exact ⟨E,bE,hQC,hK,hEE,hA,hD⟩

end GeneralMultibrot.ActualAKLSHomotheticLogLift
