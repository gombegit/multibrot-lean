/- A true periodic dynamical ray based lift, its exact return shift,
and quantitative OneRay from a finite band of geometric seed estimates.
The seed bound itself is not assumed as an all-depth assertion. -/
module
public import GeneralMultibrot.ActualAllPortraitDepth
public import GeneralMultibrot.UnboundedBasedTurns

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedPLYLoopMetric (lift_continuous_convex)
open GeneralMultibrot.UnboundedPunctureCharts (lift_eq)
open GeneralMultibrot.UnboundedArcDerivativeSum GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedBasedTurns
open GeneralMultibrot.ActualMovingDepthFamily GeneralMultibrot.ActualBasedRayTransfer
open GeneralMultibrot.ActualAllPortraitDepth
namespace GeneralMultibrot.ActualBasedOneRay
set_option maxHeartbeats 2000000

lemma depth_height_tendsto {d:ℕ} (hd:2≤d):
    Tendsto (fun t:ℝ=>(d:ℝ)^(-t)) atTop (𝓝 0):=by
  have hD:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  simp only [Real.rpow_def_of_pos (lt_trans zero_lt_one hD)]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.const_mul_atBot (Real.log_pos hD))

/-- Full continuous lift of the actual ray from its specified true
landing point to the based disk. Its limit is exactly the based 0. -/
theorem actual_one_ray_lift {d n:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c n)
    {P:ℂ→ℂ} (hP:Univ (centerMarks d c)ᶜ P) (θ:ℝ)
    (hland:Tendsto (dynamicalDepthPoint d hd c θ) atTop (𝓝 (P 0))):
    ∃ L:ℝ→ℂ,Continuous L ∧ Tendsto L atTop (𝓝 0) ∧
      ∀ t:ℝ,L t∈ball (0:ℂ) 1 ∧ P (L t)=dynamicalDepthPoint d hd c θ t:=by
  have hD:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hD0:0<(d:ℝ):=lt_trans zero_lt_one hD
  let r:ℝ→ℂ:=fun s=>if 0<s then dynamicalDepthPoint d hd c θ (-Real.logb (d:ℝ) s) else P 0
  have hr0:r 0=P 0:=by simp [r]
  have hrI:ContinuousOn r (Ioi 0):=by
    have h1:ContinuousOn (fun s:ℝ=>-Real.logb (d:ℝ) s) (Ioi 0):=
      fun s hs=>((Real.continuousAt_logb (show s≠0 from (mem_Ioi.mp hs).ne')).neg).continuousWithinAt
    exact (((depthPoint_continuous hd hc.mem_multibrotSet θ).continuousOn).comp h1
      (fun _ _=>mem_univ _)).congr (fun s hs=>if_pos hs)
  have hrlim:Tendsto r (𝓝[>]0) (𝓝 (P 0)):=by
    have hL:=hland.comp (tendsto_neg_atBot_atTop.comp (Real.tendsto_logb_nhdsGT_zero hD))
    refine hL.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (if_pos hs).symm
  have hr:ContinuousOn r (Ici 0):=by
    intro s hs
    rcases eq_or_lt_of_le hs with h|h
    · subst s;change Tendsto r (𝓝[Ici 0]0) (𝓝 (r 0))
      rw [show Ici (0:ℝ)=Ioi 0∪{0} by ext x;simp,nhdsWithin_union,tendsto_sup,hr0,nhdsWithin_singleton]
      exact ⟨hrlim,by simpa only [hr0] using (tendsto_pure_nhds r (0:ℝ))⟩
    · exact ((hrI s h).continuousAt (Ioi_mem_nhds h)).continuousWithinAt
  have hrM:∀ s∈Ici (0:ℝ),r s∉centerMarks d c:=by
    intro s hs
    rcases eq_or_lt_of_le hs with h|h
    · subst s;rw [hr0];exact hP.maps (mem_ball_self one_pos)
    · have hpos:greenPotential d c 0<(d:ℝ)^(-(-Real.logb (d:ℝ) s)):=by
        rw [greenPotential_zero_of_mem hd hc.mem_multibrotSet];positivity
      simp only [r,if_pos h]
      rintro ⟨i,hi⟩
      have hmark:greenPotential d c (orbitPoint d c 0 i)=0:=by
        change greenPotential d c ((criticalIter d c)^[i] 0)=0
        rw [greenPotential_iterate d hd,greenPotential_zero_of_mem hd hc.mem_multibrotSet,mul_zero]
      change orbitPoint d c 0 i=dynamicalDepthPoint d hd c θ (-Real.logb (d:ℝ) s) at hi
      rw [hi,depthPoint_green hd hpos] at hmark
      exact (Real.rpow_pos_of_pos hD0 _).ne' hmark
  have hrc:ContinuousOn (fun y:ℂ=>r y.re) H:=hr.comp continuous_re.continuousOn (fun _ hy=>hy)
  have hrm:MapsTo (fun y:ℂ=>r y.re) H (centerMarks d c)ᶜ:=fun _ hy=>hrM _ hy
  obtain ⟨A,hA,hAm,hAe,hA0⟩:=lift_continuous_convex hP (centerMarks_finite hc).isClosed.isOpen_compl
    Hconvex hrc hrm wire_zero (by simp:‖(0:ℂ)‖<1) (by simpa using hr0.symm)
  let L:ℝ→ℂ:=fun t=>A (((d:ℝ)^(-t):ℝ):ℂ)
  have hT:Continuous (fun t:ℝ=>(((d:ℝ)^(-t):ℝ):ℂ)):=
    continuous_ofReal.comp ((Real.continuous_const_rpow hD0.ne').comp continuous_neg)
  have hTH:∀ t:ℝ,(((d:ℝ)^(-t):ℝ):ℂ)∈H:=fun t=>by
    change 0≤(((d:ℝ)^(-t):ℝ):ℂ).re
    simp only [ofReal_re];positivity
  have hLc:Continuous L:=continuousOn_univ.mp (hA.comp hT.continuousOn (fun t _=>hTH t))
  have hL0:Tendsto L atTop (𝓝 0):=by
    have hht:Tendsto (fun t:ℝ=>(((d:ℝ)^(-t):ℝ):ℂ)) atTop (𝓝[H] (0:ℂ)):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall hTH⟩
      have h:= (continuous_ofReal.tendsto (0:ℝ)).comp (depth_height_tendsto hd)
      convert h using 1 <;> simp [Function.comp_def]
    have hA0':Tendsto A (𝓝[H] (0:ℂ)) (𝓝 0):=by
      have h:=hA 0 wire_zero
      change Tendsto A (𝓝[H] (0:ℂ)) (𝓝 (A 0)) at h
      rwa [hA0] at h
    exact hA0'.comp hht
  refine ⟨L,hLc,hL0,fun t=>⟨mem_ball1.mpr (hAm _ (hTH t)),?_⟩⟩
  change P (A (((d:ℝ)^(-t):ℝ):ℂ))=dynamicalDepthPoint d hd c θ t
  rw [hAe _ (hTH t),ofReal_re]
  simp only [r,if_pos (Real.rpow_pos_of_pos hD0 _),
    Real.logb_rpow hD0 (ne_of_gt hD),neg_neg]

/-- Every actual based inverse return of a periodic ray produces the
true unique depth-shifted lift. This removes monodromy as an assumption. -/
theorem actual_one_ray_period_shift {d n p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    {P R:ℂ→ℂ} (hP:Univ (centerMarks d c)ᶜ P)
    (hR:DifferentiableOn ℂ R (ball 0 1)) (hRm:MapsTo R (ball 0 1) (ball 0 1))
    (hR0:R 0=0) (hRe:∀ u∈ball (0:ℂ) 1,orbitPoint d c (P (R u)) n=P u)
    (θ:ℝ) (hangle:∃ j:ℤ,(d:ℝ)^n*θ=θ+j)
    {L:ℝ→ℂ} (hLc:Continuous L) (hL0:Tendsto L atTop (𝓝 0))
    (hL:∀ t:ℝ,L t∈ball (0:ℂ) 1∧P (L t)=dynamicalDepthPoint d hd c θ t):
    ∀ t:ℝ,L (t+n)=R (L t):=by
  let f:ℂ→ℂ:=fun w=>(criticalIter d c)^[n] (P w)
  have hf:DifferentiableOn ℂ f (ball 0 1):=
    (GeneralMultibrot.LittleCycleDynamics.iterate_holo d c n).differentiableOn.comp hP.diff (fun z _=>mem_univ (P z))
  have he:∀ t:ℝ,f (R (L t))=f (L (t+n)):=by
    intro t
    change orbitPoint d c (P (R (L t))) n=orbitPoint d c (P (L (t+n))) n
    rw [hRe _ (hL t).1,(hL t).2,(hL _).2]
    have hpos:greenPotential d c 0<(d:ℝ)^(-(t+(n:ℝ))) :=by
      rw [greenPotential_zero_of_mem hd hc.mem_multibrotSet];positivity
    change dynamicalDepthPoint d hd c θ t=(criticalIter d c)^[n] (dynamicalDepthPoint d hd c θ (t+(n:ℝ)))
    rw [depthPoint_iterate hd hpos n,add_sub_cancel_right,depthPoint_angle_int hd c t θ _ hangle]
  have hFD:∀ u∈ball (0:ℂ) 1,f u∉centerMarks d c→deriv f u≠0:=by
    intro u hu hAvoid
    have h1:HasDerivAt f (deriv ((criticalIter d c)^[n]) (P u)*deriv P u) u:=
      ((GeneralMultibrot.LittleCycleDynamics.iterate_holo d c n).differentiableAt.hasDerivAt).comp u
        ((hP.diff.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt)
    rw [h1.deriv]
    refine mul_ne_zero (GeneralMultibrot.LittleCycleDynamics.iterate_deriv_ne_zero hd c n ?_) (hP.deriv_ne _ hu)
    rintro ⟨i,hi,h⟩;exact hAvoid ⟨i,h⟩
  have hloc:∀ u∈ball (0:ℂ) 1,f u∉centerMarks d c→∃ V,IsOpen V∧u∈V∧InjOn f V:=by
    intro u hu hAvoid
    have hs:=(hf.analyticAt (isOpen_ball.mem_nhds hu)).hasStrictDerivAt
    obtain ⟨V,hV,hVo,huV⟩:=_root_.eventually_nhds_iff.mp (hs.hasStrictFDerivAt_equiv (hFD u hu hAvoid)).eventually_left_inverse
    exact ⟨V,hVo,huV,fun x hx y hy h=>by rw [←hV x hx,←hV y hy,h]⟩
  have hlocal:∀ t∈(univ:Set ℝ),∃ V,IsOpen V∧R (L t)∈V∧InjOn f V:=by
    intro t ht
    apply hloc _ (hRm (hL t).1)
    change orbitPoint d c (P (R (L t))) n∉_
    rw [hRe _ (hL t).1];exact hP.maps (hL t).1
  have hbase:f 0=P 0:=by
    change orbitPoint d c (P 0) n=P 0
    simpa [hR0] using hRe 0 (mem_ball_self one_pos)
  obtain ⟨V,hVo,hV,hVi⟩:=hloc 0 (mem_ball_self one_pos) (hbase ▸ hP.maps (mem_ball_self one_pos))
  have h1:ContinuousOn (fun t=>R (L t)) (univ:Set ℝ):=
    hR.continuousOn.comp hLc.continuousOn (fun t _=>(hL t).1)
  have h2:ContinuousOn (fun t=>L (t+(n:ℝ))) (univ:Set ℝ):=by fun_prop
  have hLim:Tendsto R (𝓝 0) (𝓝 0):=by
    simpa [hR0] using (hR.continuousOn.continuousAt (ball_mem_nhds (0:ℂ) one_pos)).tendsto
  have h1lim:=hLim.comp hL0
  have h2lim:=hL0.comp (tendsto_atTop_add_const_right _ (n:ℝ) tendsto_id)
  obtain ⟨t,ht,ht'⟩:=((h1lim.eventually (hVo.mem_nhds hV)).and
    (h2lim.eventually (hVo.mem_nhds hV))).exists
  have hEq:=hVi ht ht' (he t)
  intro t
  exact (lift_eq (q:=f) isPreconnected_univ h1 h2 hlocal (fun t _=>he t)
    (mem_univ _) hEq t (mem_univ t)).symm

/-- Integer return shifts of the actual based lift. -/
lemma actual_shift_iter {L:ℝ→ℂ} {R:ℂ→ℂ} {n:ℕ}
    (hshift:∀ t:ℝ,L (t+n)=R (L t)) (t:ℝ) (j:ℕ):
    L (t+(j:ℝ)*n)=R^[j] (L t):=by
  induction j with
  | zero=>simp
  | succ j ih=>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,hshift,ih,Function.iterate_succ_apply']

/-- Source Prop 11.3(b), effective depth improvement from the actual
finite seed band. The constants are uniform in k, n and p; only the
one-return-wide actual geometric seed and disk controls are hypotheses. -/
theorem one_ray_from_seed {C₅ c₇ q B a:ℝ} (hc0:0<c₇) (hc1:c₇≤1)
    (hq0:0<q) (hq1:q<1) (hB:0≤B) (ha:1≤a):
    ∃ K:ℝ,0≤K∧∀ (k:ℝ) (n:ℕ) (P₀:ℝ) (L:ℝ→ℂ) (R:ℂ→ℂ),
      0<n→1≤P₀→2*a<k→Map C₅ c₇ k R→
      (∀ u:ℂ,‖u‖<1→1-1/k≤‖u‖→Pick.E (R u)≤q*Pick.E u)→
      (∀ t:ℝ,‖L t‖<1)→(∀ t:ℝ,L (t+n)=R (L t))→
      (∀ t∈Ico (2*n*(Real.log (10*P₀))^2) (2*n*(Real.log (10*P₀))^2+n),
        dd 0 (L t)≤Real.log k+B*Real.sqrt (Real.log (10*P₀)))→
      ∀ t:ℝ,(n:ℝ)*K*(1+(Real.log (2*P₀))^2)≤t→‖L t‖<1-a/k:=by
  obtain ⟨D,hD,hturn⟩:=turns (C₅:=C₅) hc0 hc1 hq0 hq1
  let K:=18+D*(3*B+1)+D*(2*a)+1
  refine ⟨K,by dsimp [K];positivity,?_⟩
  intro k n P₀ L R hn hP hk hM hOuter hLt hshift hSeed t ht
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hk0:=hM.k_pos
  have hP0:0<P₀:=by linarith
  have hlog:0≤Real.log (2*P₀):=Real.log_nonneg (by linarith)
  have hlog10:0≤Real.log (10*P₀):=Real.log_nonneg (by linarith)
  have hlog5:Real.log 5<2:=by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have hlogs:Real.log (10*P₀)=Real.log (2*P₀)+Real.log 5:=by
    rw [←Real.log_mul (by positivity) (by norm_num)];congr 1;ring
  set U:=1+(Real.log (2*P₀))^2
  set T:=Real.log (10*P₀)
  have hU:1≤U:=by dsimp [U];nlinarith
  have hT2:T^2≤9*U:=by
    change T^2≤9*(1+(Real.log (2*P₀))^2)
    rw [hlogs]
    have h1:0≤Real.log 5:=Real.log_nonneg (by norm_num)
    have h2:(Real.log 5)^2≤4:=by nlinarith
    nlinarith [sq_nonneg (Real.log (2*P₀)-Real.log 5),sq_nonneg (Real.log (2*P₀))]
  have hTs:Real.sqrt T≤3*U:=by
    have h1:0≤Real.sqrt T:=Real.sqrt_nonneg _
    have h2:Real.sqrt T^2=T:=Real.sq_sqrt hlog10
    have h3:T≤3*U:=by
      change T≤3*(1+(Real.log (2*P₀))^2)
      rw [hlogs]
      nlinarith [sq_nonneg (Real.log (2*P₀)-1)]
    by_contra! h
    have h4:Real.sqrt T^2>(3*U)^2:=by gcongr
    nlinarith [mul_nonneg (sub_nonneg.mpr hU) (show 0≤U by linarith)]
  have hK0:2*T^2+D*(B*Real.sqrt T+1)+D*(2*a)+1≤K*U:=by
    dsimp [K]
    have h1:D*(B*Real.sqrt T+1)≤D*(3*B+1)*U:=by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hTs hB]) (by linarith)
    have h2:(D*(2*a)+1)≤(D*(2*a)+1)*U:=le_mul_of_one_le_right (by positivity) hU
    nlinarith
  have ht0:2*T^2+D*(B*Real.sqrt T+1)+D*(2*a)+1≤t/n:=by
    apply hK0.trans
    rw [le_div_iff₀ hnR]
    nlinarith
  let j:=⌊t/n-2*T^2⌋₊
  have hj0:0≤t/n-2*T^2:=by
    have :0≤D*(B*Real.sqrt T+1)+D*(2*a):=by positivity
    linarith
  have hj1: (j:ℝ)≤t/n-2*T^2:=Nat.floor_le hj0
  have hj2:t/n-2*T^2<j+1:=Nat.lt_floor_add_one _
  let s:=t-(j:ℝ)*n
  have hs:s∈Ico (2*n*T^2) (2*n*T^2+n):=by
    constructor
    · dsimp [s];rw [le_sub_iff_add_le];rw [le_sub_iff_add_le] at hj1
      rw [le_div_iff₀ hnR] at hj1;nlinarith
    · dsimp [s];rw [sub_lt_iff_lt_add];rw [sub_lt_iff_lt_add] at hj2
      rw [div_lt_iff₀ hnR] at hj2;nlinarith
  have hSeed':dd 0 (L s)≤Real.log k+B*Real.sqrt T:=hSeed s hs
  have hJ:D*(B*Real.sqrt T+1)+D*(2*a)≤j:=by linarith
  have hTurn:=hturn k R hM hOuter (L s) (B*Real.sqrt T) (hLt s) (by positivity) hSeed' (2*a) (by positivity) j hJ
  have e:t=s+(j:ℝ)*n:=by dsimp [s];ring
  rw [e,actual_shift_iter hshift] 
  refine hTurn.trans_le ?_
  have hExp:=one_sub_exp (x:=a/k) (by positivity) (by rw [div_le_iff₀ hk0];linarith)
  have he:-(2*a/k)=-(2*(a/k)):=by ring
  rw [he] at *
  have hu0:0≤1-1/k:=by rw [sub_nonneg,div_le_one hk0];linarith [hM.two_le]
  have hu1:1-1/k≤1:=sub_le_self _ (by positivity)
  have hya:0≤1-a/k:=by rw [sub_nonneg,div_le_one hk0];linarith
  exact (mul_le_mul_of_nonneg_left hExp hu0).trans (mul_le_of_le_one_left hya hu1)

end GeneralMultibrot.ActualBasedOneRay
