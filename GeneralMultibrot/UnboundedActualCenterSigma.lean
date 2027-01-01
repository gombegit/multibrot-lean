/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Adapted from pinned MLC/Delay.lean proof of Lemma 6.1(a), Apache-2.0.
Actual degree-d inverse branches and marked center charts provide
the uniform nearest positive critical orbit point estimate.
-/
module
public import GeneralMultibrot.UnboundedCenterVRadius
public import GeneralMultibrot.UnboundedKoebeGrowth
public import GeneralMultibrot.UnboundedChartDistortion
public import GeneralMultibrot.UnboundedActualRadiusPhaseShift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.CenterInternalFixedMarks GeneralMultibrot.UnboundedCenterVRadius
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.UnboundedActualRadiusPhaseShift
namespace GeneralMultibrot.UnboundedActualCenterSigma
set_option maxHeartbeats 2500000

lemma growth_R {g:ℂ → ℂ} {R:ℝ} (hR:0 < R) (hg:DifferentiableOn ℂ g (ball 0 R))
    (hi:InjOn g (ball 0 R)) {z:ℂ} {q:ℝ} (hq:q < 1) (hz:‖z‖ ≤ q*R):
    ‖g z-g 0‖ ≤ ‖deriv g 0‖*(q*R)/(1-q)^2:=by
  let F:ℂ → ℂ:=fun u=>g ((R:ℂ)*u)
  have hR' : (R:ℂ)≠0 := by exact_mod_cast hR.ne'
  have hm:MapsTo (fun u:ℂ=>(R:ℂ)*u) (ball 0 1) (ball 0 R):=by
    intro u hu;rw [mem_ball_zero_iff,norm_mul,norm_real,Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.1 hu)
  have hFd:DifferentiableOn ℂ F (ball 0 1):=hg.comp (by fun_prop) hm
  have hFi:InjOn F (ball 0 1):=fun u hu v hv he=>mul_left_cancel₀ hR' (hi (hm hu) (hm hv) he)
  have hw:‖z/(R:ℂ)‖ ≤ q:=by rwa [norm_div,norm_real,Real.norm_of_nonneg hR.le,div_le_iff₀ hR]
  have hder:deriv F 0=deriv g 0*(R:ℂ):=by
    have hg':HasDerivAt g (deriv g 0) ((fun x:ℂ=>(R:ℂ)*x) 0):=by
      simpa using (hg.differentiableAt (ball_mem_nhds (0:ℂ) hR)).hasDerivAt
    have hh:HasDerivAt (fun x:ℂ=>(R:ℂ)*x) (R:ℂ) 0:=by simpa using ((hasDerivAt_id (0:ℂ)).const_mul (R:ℂ))
    simpa [F,Function.comp_def] using (hg'.comp 0 hh).deriv
  have hG:=GeneralMultibrot.UnboundedKoebeGrowth.growth hFd hFi (hw.trans_lt hq)
  rw [hder,norm_mul,norm_real,Real.norm_of_nonneg hR.le] at hG
  have hFz:F (z/(R:ℂ))=g z:=by dsimp [F];congr 1;field_simp
  have hF0:F 0=g 0:=by simp [F]
  rw [hFz,hF0] at hG
  apply hG.trans
  have hq0:0 ≤ q:=(norm_nonneg _).trans hw
  have hA:‖deriv g 0‖*R*‖z/(R:ℂ)‖ ≤ ‖deriv g 0‖*(q*R):=by
    calc
      _ ≤ ‖deriv g 0‖*R*q:=mul_le_mul_of_nonneg_left hw (by positivity)
      _=_:=by ring
  have hD:(1-q)^2 ≤ (1-‖z/(R:ℂ)‖)^2:=by gcongr <;> linarith
  exact (div_le_div_of_nonneg_right hA (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hD)

lemma same_lift {d j:ℕ} {c:ℂ} {a b:ℂ → ℂ} {t:ℝ} (ht:0 < t)
    (ha:DifferentiableOn ℂ a (ball 0 t)) (hb:DifferentiableOn ℂ b (ball 0 t))
    (h0:a 0=b 0) (hd:deriv ((criticalIter d c)^[j]) (a 0)≠0)
    (h:∀ z∈ball (0:ℂ) t,(criticalIter d c)^[j] (a z)=(criticalIter d c)^[j] (b z)):
    EqOn a b (ball 0 t):=by
  have h00:(0:ℂ)∈ball (0:ℂ) t:=mem_ball_self ht
  have hs:=((iterate_holo d c j).analyticAt (a 0)).hasStrictDerivAt
  have hinv:=(hs.hasStrictFDerivAt_equiv hd).eventually_left_inverse
  have ha0:Tendsto a (𝓝 0) (𝓝 (a 0)):=(ha.differentiableAt (isOpen_ball.mem_nhds h00)).continuousAt
  have hb0:Tendsto b (𝓝 0) (𝓝 (a 0)):=by rw [h0];exact (hb.differentiableAt (isOpen_ball.mem_nhds h00)).continuousAt
  refine (ha.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq (hb.analyticOnNhd isOpen_ball)
    (convex_ball _ _).isPreconnected h00 ?_
  filter_upwards [ha0.eventually hinv,hb0.eventually hinv,isOpen_ball.mem_nhds h00] with z h1 h2 hz
  rw [←h1,←h2,h z hz]

/-- Actual near-center orbit separation at a satellite contact. All
inverse branches are the genuine iterate inverses on disks avoiding
the first n−1 orbit points. -/
theorem actual_center_contact_near_mark {d n:ℕ} (hd:2 ≤ d) {c:ℂ} (hc:IsCenter d c n)
    (G:MarkedPhaseFamily d n c)
    (ht:∃ i : ℕ, 0 < i ∧ i < n ∧ (closure (fatouComponent d c 0)∩
      closure (fatouComponent d c (orbitPoint d c 0 i))).Nonempty):
    ∃ i : ℕ, 0 < i ∧ i < n ∧ ‖orbitPoint d c 0 i‖ < 128*‖deriv (G.H 0) 0‖:=by
  classical
  let f:=criticalIter d c
  let H:=G.H
  let r:=‖deriv (H 0) 0‖
  let R:=128*r
  have hn:0 < n:=hc.1
  have h00:(0:ℂ)∈ball (0:ℂ) 1:=mem_ball_self one_pos
  have hChart:∀ j < n,DifferentiableOn ℂ (H j) (ball 0 1) ∧ BijOn (H j) (ball 0 1) (fatouComponent d c (orbitPoint d c 0 j)) ∧ H j 0=orbitPoint d c 0 j:=by
    intro j hj
    obtain ⟨C,hC⟩:=G.chart j hj.le
    exact ⟨by simpa only [H,hC] using C.holo,by simpa only [H,hC,orbitPoint] using C.bijInner,by simpa only [H,hC,orbitPoint] using C.base⟩
  have h0: H 0 0=0:=(hChart 0 hn).2.2
  have hr:0 < r:=norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball
    (hChart 0 hn).1 (hChart 0 hn).2.1.injOn h00)
  have hR:0 < R:=by dsimp [R];positivity
  have h0R:(0:ℂ)∈ball (0:ℂ) R:=mem_ball_self hR
  by_contra! hσ
  have hBound:∀ i,0 < i → i < n → R ≤ ‖orbitPoint d c 0 i‖:=by simpa [R,r,H] using hσ
  have hbr:∀ j < n,∃ g:ℂ → ℂ,DifferentiableOn ℂ g (ball 0 R) ∧ (∀ z∈ball (0:ℂ) R,f^[j] (g z)=z) ∧ g 0=orbitPoint d c 0 (n-j):=by
    intro j hj
    apply inverse_on_ball hd c j hR
    · change f^[j] (f^[n-j] 0)=0
      rw [←iterate_add_apply,show j+(n-j)=n by omega]
      exact hc.periodic.2
    · intro z hz
      rw [mem_compl_iff,not_mem_criticalValueSet_iff]
      intro i hi hij he
      have hN:‖z‖ < R:=mem_ball_zero_iff.1 hz
      have hRle:=hBound i hi (by omega)
      change z=orbitPoint d c 0 i at he
      rw [←he] at hRle
      linarith
  have hbf:∀ j (g:ℂ → ℂ),DifferentiableOn ℂ g (ball 0 R) → (∀ z∈ball (0:ℂ) R,f^[j] (g z)=z) → InjOn g (ball 0 R) ∧ deriv (f^[j]) (g 0)*deriv g 0=1:=by
    intro j g hg hgE
    refine ⟨fun u hu v hv he=>by rw [←hgE u hu,he,hgE v hv],?_⟩
    have h1:=((iterate_holo d c j) (g 0)).hasDerivAt.comp 0 (hg.differentiableAt (isOpen_ball.mem_nhds h0R)).hasDerivAt
    exact h1.unique ((hasDerivAt_id (0:ℂ)).congr_of_eventuallyEq ((isOpen_ball.eventually_mem h0R).mono hgE))
  have hA:=center_lead_phase_radius hd hc G
  have hstep:∀ t:ℝ,0 < t → t ≤ 1 → (∀ z:ℂ,‖z‖ < t^d → ‖H 0 z‖ ≤ 4*r) → ∀ z:ℂ,‖z‖ < t → ‖H 0 z‖ ≤ 3*r:=by
    intro t ht0 ht1 hP z hz
    obtain ⟨g,hg,hge,hg0⟩:=hbr (n-1) (by omega)
    obtain ⟨hginj,hgd⟩:=hbf _ g hg hge
    have hg0':g 0=c:=by rw [hg0,show n-(n-1)=1 by omega];simp [orbitPoint_succ,criticalIter,zero_pow (by omega:d≠0)]
    have hsub:ball (0:ℂ) t⊆ball 0 1:=ball_subset_ball ht1
    have hpow:∀ w∈ball (0:ℂ) t,‖w^d‖ < t^d:=by
      intro w hw
      rw [norm_pow]
      exact pow_lt_pow_left₀ (mem_ball_zero_iff.1 hw) (norm_nonneg _) (by omega)
    have hpow1:∀ w∈ball (0:ℂ) t,w^d∈ball (0:ℂ) 1:=fun w hw=>
      mem_ball_zero_iff.2 ((hpow w hw).trans_le (pow_le_one₀ ht0.le ht1))
    have hBR:∀ w∈ball (0:ℂ) t,H 0 (w^d)∈ball (0:ℂ) R:=fun w hw=>
      mem_ball_zero_iff.2 (by dsimp [R];linarith [hP _ (hpow w hw)])
    have hf0:f 0=c:=by simp [f,criticalIter,zero_pow (by omega:d≠0)]
    have hRet:EqOn (fun w=>f (H 0 w)) (fun w=>g (H 0 (w^d))) (ball 0 t):=
      same_lift (d:=d) (c:=c) (j:=n-1) ht0
        ((differentiable_criticalIter d c).comp_differentiableOn ((hChart 0 hn).1.mono hsub))
        (hg.comp (((hChart 0 hn).1).comp (by fun_prop) hpow1) hBR)
        (by simp [h0,hg0',hf0,zero_pow (by omega:d≠0)])
        (by
          have hDne:deriv (f^[n-1]) (g 0)≠0:=left_ne_zero_of_mul (hgd ▸ one_ne_zero)
          rw [hg0'] at hDne
          rw [h0,hf0]
          exact hDne)
        (fun w hw=>by
          rw [hge _ (hBR w hw),←iterate_succ_apply,show (n-1).succ=n by omega]
          exact actual_marked_phase_return hn G 0 hn w (ball_subset_closedBall (hsub hw)))
    have hG:=growth_R hR hg hginj (z:=H 0 (z^d)) (q:=1/32) (by norm_num)
      (by dsimp [R];linarith [hP _ (hpow z (mem_ball_zero_iff.2 hz))])
    have hId:f (H 0 z)=g (H 0 (z^d)):=hRet (mem_ball_zero_iff.2 hz)
    rw [←hId,hg0'] at hG
    change ‖(H 0 z)^d+c-c‖ ≤ _ at hG
    rw [add_sub_cancel_right,norm_pow] at hG
    have hdg:‖deriv g 0‖=r^(d-1):=by
      have hh:=congrArg norm hgd
      rw [norm_mul,norm_one,hg0',deriv_iterate_eq_cycleMultiplier] at hh
      have haN:=congrArg norm hA
      simp only [norm_mul,norm_pow,norm_one] at haN
      have hne:‖cycleMultiplier d c c (n-1)‖≠0:=fun e=>by rw [e,zero_mul] at haN;norm_num at haN
      exact mul_left_cancel₀ hne (hh.trans haN.symm)
    rw [hdg] at hG
    have hConst:(1/32:ℝ)*R/(1-1/32)^2 ≤ 9*r:=by dsimp [R];norm_num;linarith
    have hPower:‖H 0 z‖^d ≤ (3*r)^d:=by
      calc
        _ ≤ r^(d-1)*(9*r):=hG.trans (by rw [mul_div_assoc];exact mul_le_mul_of_nonneg_left hConst (by positivity))
        _=9*r^d:=by rw [←mul_assoc,mul_comm (r^(d-1)) 9,mul_assoc,←pow_succ,show d-1+1=d by omega]
        _ ≤ 3^d*r^d:=mul_le_mul_of_nonneg_right (by rw [show (9:ℝ)=3^2 by norm_num];exact pow_le_pow_right₀ (show 1≤(3:ℝ) by norm_num) hd) (by positivity)
        _=_:=by rw [mul_pow]
    exact le_of_pow_le_pow_left₀ (by omega:d≠0) (by positivity) hPower
  have hall:∀ m:ℕ,∀ t:ℝ,0 < t → t < 1 → t^(d^m) ≤ 1/2 → ∀ z:ℂ,‖z‖ < t → ‖H 0 z‖ ≤ 4*r:=by
    intro m
    induction m with
    | zero=>
      intro t ht h1 ht2 z hz
      rw [pow_zero,pow_one] at ht2
      have hh:=GeneralMultibrot.UnboundedKoebeGrowth.growth (hChart 0 hn).1 (hChart 0 hn).2.1.injOn (hz.trans h1)
      rw [h0,sub_zero] at hh
      exact hh.trans (by
        change r*‖z‖/(1-‖z‖)^2 ≤ 4*r
        rw [div_le_iff₀ (sq_pos_of_pos (show 0<1-‖z‖ by linarith))]
        nlinarith [mul_nonneg hr.le (show 0 ≤ 4*(1-‖z‖)^2-‖z‖ by nlinarith [norm_nonneg z])])
    | succ m ih=>
      intro t ht h1 ht2 z hz
      have hh:=hstep t ht h1.le (fun w hw=>ih (t^d) (by positivity) (pow_lt_one₀ ht.le h1 (by omega:d≠0))
        (by rw [←pow_mul,←pow_succ'];exact ht2) w hw) z hz
      linarith
  have hAll:∀ z:ℂ,‖z‖ < 1 → ‖H 0 z‖ ≤ 4*r:=by
    intro z hz
    obtain ⟨t,ht,ht1⟩:=exists_between (max_lt hz one_half_lt_one)
    have ht0:0 < t:=by linarith [le_max_right ‖z‖ (1/2:ℝ)]
    have hdR:1 < d:=by omega
    obtain ⟨m,hm⟩:=(((tendsto_pow_atTop_nhds_zero_of_lt_one ht0.le ht1).comp
      (tendsto_pow_atTop_atTop_of_one_lt hdR)).eventually_le_const one_half_pos).exists
    exact hall m t ht0 ht1 hm z ((le_max_left _ _).trans_lt ht)
  have hD0:∀z:ℂ,‖z‖ < 1 → ‖H 0 z‖ ≤ 3*r:=by
    intro z hz
    exact hstep 1 one_pos le_rfl (by simp only [one_pow];exact hAll) z hz
  have hcl0:closure (fatouComponent d c 0)⊆closedBall 0 (3*r):=by
    apply closure_minimal _ isClosed_closedBall
    rw [show (fatouComponent d c 0)=H 0 '' ball 0 1 by
      have hh:=Set.BijOn.image_eq (hChart 0 hn).2.1;simpa [orbitPoint] using hh.symm]
    rintro _ ⟨z,hz,rfl⟩
    exact mem_closedBall_zero_iff.2 (hD0 _ (mem_ball_zero_iff.1 hz))
  obtain ⟨i,hi,hin,y,hy0,hyi⟩:=ht
  obtain ⟨g,hg,hge,hg0⟩:=hbr (n-i) (by omega)
  obtain ⟨hginj,hgd⟩:=hbf _ g hg hge
  rw [show n-(n-i)=i by omega] at hg0
  have hwi:=hBound i hi hin
  have hq:R*‖deriv g 0‖/4 ≤ ‖orbitPoint d c 0 i‖:=by
    by_contra! h
    obtain ⟨z,hz,hz0⟩:=KoebeQuarter.quarter' hR hg hginj
      (show (0:ℂ)∈ball (g 0) (R*‖deriv g 0‖/4) by rw [mem_ball_iff_norm,hg0,zero_sub,norm_neg];exact h)
    have hh:=hge z hz
    rw [hz0] at hh
    have h:=hBound (n-i) (by omega) (by omega)
    change R ≤ ‖f^[n-i] 0‖ at h
    rw [hh] at h
    exact not_lt_of_ge h (mem_ball_zero_iff.1 hz)
  have hBR:MapsTo (H 0) (ball 0 1) (ball 0 R):=fun z hz=>
    mem_ball_zero_iff.2 (by dsimp [R];linarith [hD0 _ (mem_ball_zero_iff.1 hz)])
  have hBg:=same_lift (d:=d) (c:=c) (j:=n-i) (a:=H i) (b:=fun z=>g (H 0 z)) one_pos
    (hChart i hin).1 (hg.comp (hChart 0 hn).1 hBR)
    (by rw [h0,hg0,(hChart i hin).2.2])
    (by rw [(hChart i hin).2.2,←hg0];exact left_ne_zero_of_mul (hgd ▸ one_ne_zero))
    (fun z hz=>by rw [actual_noncritical_phase_to_critical G hi hin z hz,hge _ (hBR hz)])
  have hcli:closure (fatouComponent d c (orbitPoint d c 0 i))⊆{z:ℂ|100*r ≤ ‖z‖}:=by
    apply closure_minimal _ (isClosed_le continuous_const continuous_norm)
    rw [←Set.BijOn.image_eq (hChart i hin).2.1]
    rintro _ ⟨z,hz,rfl⟩
    have hId:H i z=g (H 0 z):=hBg hz
    rw [hId,mem_setOf_eq]
    have hgrow:=growth_R hR hg hginj (z:=H 0 z) (q:=1/32) (by norm_num)
      (by dsimp [R];linarith [hD0 _ (mem_ball_zero_iff.1 hz)])
    have htri:=norm_sub_norm_le (g 0) (g (H 0 z))
    rw [hg0] at htri hgrow
    rw [norm_sub_rev] at htri
    have hScale:‖deriv g 0‖*(1/32*R)/(1-1/32)^2 ≤ (1/6)*‖orbitPoint d c 0 i‖:=by
      have he:(1/32:ℝ)/(1-1/32)^2 ≤ 1/24:=by norm_num
      calc
        _=(R*‖deriv g 0‖)*(1/32/(1-1/32)^2):=by ring
        _ ≤ (R*‖deriv g 0‖)*(1/24):=mul_le_mul_of_nonneg_left he (by positivity)
        _ ≤ _:=(by linarith [hq])
    have hwi':128*r ≤ ‖orbitPoint d c 0 i‖:=hwi
    linarith
  have hY₀:=mem_closedBall_zero_iff.1 (hcl0 hy0)
  have hYᵢ:100*r≤‖y‖:=hcli hyi
  linarith

end GeneralMultibrot.UnboundedActualCenterSigma
