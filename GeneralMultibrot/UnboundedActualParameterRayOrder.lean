/- Actual orientation of external rays landing on one physical center
phase. The concatenated internal and exterior arcs are ordered by
their continuous logarithms about the physical center. -/
module
public import GeneralMultibrot.UnboundedActualPhaseRayOrder
public import GeneralMultibrot.ActualParameterSectorApproach
public import GeneralMultibrot.ActualParameterRaySectors
public import GeneralMultibrot.UnboundedShortenActualMarkConjugacy
public import GeneralMultibrot.UnboundedCenterSectorIncidenceCore
public import GeneralMultibrot.CenterDynamicalLC
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ArcOrder GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.UnboundedShorten
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterSectorApproach
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.PrimitiveHullInversion
namespace GeneralMultibrot.UnboundedActualParameterRayOrder
set_option maxHeartbeats 2000000

def parameterLandingAngles {d:ℕ} (E:ExteriorData d) (c:ℂ):Set ℝ:={θ | Tendsto (fun t=>parameterStrip E (t,θ)) (𝓝[>]0) (𝓝 c)}

def phasePath {d:ℕ} (E:ExteriorData d) (B:ℂ→ℂ) (α θ s:ℝ):ℂ:=
  if s≤0 then B ((Real.exp s:ℂ)*phaseAngle α) else parameterStrip E (s,θ)

lemma phasePath_cont {d:ℕ} (E:ExteriorData d) {B:ℂ→ℂ}
    (hB:ContinuousOn B (closedBall 0 1)) {α θ:ℝ}
    (hθ:θ∈parameterLandingAngles E (B (phaseAngle α))):Continuous (phasePath E B α θ):=by
  let f:ℝ→ℂ:=fun s=>B ((Real.exp (min s 0):ℂ)*phaseAngle α)
  have hfm:∀ s,(Real.exp (min s 0):ℂ)*phaseAngle α∈closedBall (0:ℂ) 1:=by
    intro s
    rw [mem_closedBall_zero_iff,norm_mul,norm_phaseAngle,mul_one,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    exact min_le_right _ _
  have hf:Continuous f:=continuousOn_univ.mp (hB.comp (by fun_prop) (fun s _=>hfm s))
  have hθ':Tendsto (fun t=>parameterStrip E (t,θ)) (𝓝[>]0) (𝓝 (B (phaseAngle α))):=by
    exact hθ
  let g:=completedParameterRay E θ (B (phaseAngle α))
  have hg:Continuous g:=completedParameterRay_continuous E hθ'
  have he:phasePath E B α θ=fun s=>if s≤0 then f s else g s:=by
    funext s
    by_cases h:s≤0
    · simp [phasePath,h,f,min_eq_left h]
    · simp [phasePath,h,g,completedParameterRay,extendLanding,lt_of_not_ge h]
  rw [he]
  apply Continuous.if_le hf hg continuous_id continuous_const
  intro s hs
  change s=0 at hs
  simp [hs,f,g,completedParameterRay,extendLanding]

lemma phasePath_bot {d:ℕ} (E:ExteriorData d) {B:ℂ→ℂ}
    (hB:ContinuousOn B (closedBall 0 1)) (α θ:ℝ):
    Tendsto (phasePath E B α θ) atBot (𝓝 (B 0)):=by
  have ht:Tendsto (fun s:ℝ=>(Real.exp s:ℂ)*phaseAngle α) atBot (𝓝 (0:ℂ)):=by
    have he:=continuous_ofReal.continuousAt.tendsto.comp Real.tendsto_exp_atBot
    simpa only [Function.comp_def,ofReal_zero,zero_mul] using he.mul_const (phaseAngle α)
  have hm:∀ᶠ s:ℝ in atBot,(Real.exp s:ℂ)*phaseAngle α∈closedBall (0:ℂ) 1:=by
    filter_upwards [eventually_le_atBot 0] with s hs
    rw [mem_closedBall_zero_iff,norm_mul,norm_phaseAngle,mul_one,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    exact hs
  have h:= (hB 0 (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ht,hm⟩)
  exact h.congr' (by filter_upwards [eventually_le_atBot 0] with s hs; simp [phasePath,hs])

lemma phasePath_ratio_bot {d:ℕ} (E:ExteriorData d) {B:ℂ→ℂ}
    (hB:DifferentiableAt ℂ B 0) (α θ:ℝ):
    Tendsto (fun s:ℝ=>(phasePath E B α θ s-B 0)/exp ((s:ℂ)+(2*π*α:ℝ)*I)) atBot
      (𝓝 (deriv B 0)):=by
  have ht:Tendsto (fun s:ℝ=>(Real.exp s:ℂ)*phaseAngle α) atBot (𝓝[≠](0:ℂ)):=by
    have he:=continuous_ofReal.continuousAt.tendsto.comp Real.tendsto_exp_atBot
    have htt:Tendsto (fun s:ℝ=>(Real.exp s:ℂ)*phaseAngle α) atBot (𝓝 (0:ℂ)):=by
      simpa only [Function.comp_def,ofReal_zero,zero_mul] using he.mul_const (phaseAngle α)
    refine tendsto_nhdsWithin_iff.2 ⟨htt,Eventually.of_forall (fun s=>?_ )⟩
    exact mem_compl_singleton_iff.2 (mul_ne_zero (by exact_mod_cast (Real.exp_pos s).ne') (exp_ne_zero _))
  have hh:=hB.hasDerivAt.tendsto_slope.comp ht
  exact hh.congr' (by
    filter_upwards [eventually_le_atBot 0] with s hs
    simp [slope_def_field,phasePath,hs,phaseAngle,exp_add,←ofReal_exp])

lemma strip_ratio_top {d:ℕ} (hd:2≤d) (E:ExteriorData d) (hE:∀c,E.chart c=parameterPhi d hd c) (θ:ℝ) (z:ℂ):
    Tendsto (fun s:ℝ=>(parameterStrip E (s,θ)-z)/exp ((s:ℂ)+(2*π*θ:ℝ)*I)) atTop (𝓝 1):=by
  have hInf:Tendsto (fun s:ℝ=>parameterStrip E (s,θ)) atTop (Bornology.cobounded ℂ):=by
    rw [←tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop.2 fun R=>?_ 
    filter_upwards [eventually_gt_atTop ((d:ℝ)*Real.log (1+max R 0)),eventually_gt_atTop (0:ℝ)] with s hs hs0
    by_contra! hbad
    let c:=parameterStrip E (s,θ)
    have he:=greenPotential_error d hd c 0
    have hG:greenPotential d c 0≤Real.log (1+‖c‖):=by
      have hh:|-(greenPotential d c 0)|≤Real.log (1+‖c‖):=by simpa [logPlus] using he
      rw [abs_neg,abs_of_nonneg (greenPotential_nonneg d hd c 0)] at hh
      exact hh
    have hLog:Real.log (1+‖c‖)≤Real.log (1+max R 0):=Real.log_le_log (by positivity) (by dsimp [c];linarith [le_max_left R 0])
    have hh:=mul_le_mul_of_nonneg_left (hG.trans hLog) (by positivity:(0:ℝ)≤d)
    rw [←show scaledPotential d c=(d:ℝ)*greenPotential d c 0 from rfl,parameterStrip_potential E hs0] at hh
    exact not_lt_of_ge hh hs
  have hRat:= (tendsto_parameterPhi_at_infty d hd).comp hInf
  have hRatio:Tendsto (fun s:ℝ=>parameterStrip E (s,θ)/exp ((s:ℂ)+(2*π*θ:ℝ)*I)) atTop (𝓝 1):=by
    have hI:= hRat.inv₀ one_ne_zero
    rw [inv_one] at hI
    apply hI.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    have he:=parameterStrip_phi E (q:=(s,θ)) hs
    rw [hE] at he
    have he':stripExp (s,θ)=exp ((s:ℂ)+(2*π*θ:ℝ)*I):=by unfold stripExp;congr 1;apply Complex.ext <;> simp [stripComplex]
    simp only [Function.comp_def,he,he',inv_div]
  let W:ℝ→ℂ:=fun s=>exp ((s:ℂ)+(2*π*θ:ℝ)*I)
  have hW:Tendsto W atTop (Bornology.cobounded ℂ):=by
    rw [←tendsto_norm_atTop_iff_cobounded]
    have he:(fun s=>‖W s‖)=Real.exp:=by
      funext s
      simp [W,norm_exp,add_re,ofReal_re,mul_re,mul_im,ofReal_im]
    rw [he]
    exact Real.tendsto_exp_atTop
  have hz: Tendsto (fun s:ℝ=>z/(W s)) atTop (𝓝 0):=by
    simpa [Function.comp_def,div_eq_mul_inv] using (tendsto_inv₀_cobounded.comp hW).const_mul z
  convert hRatio.sub hz using 1
  · ext s
    simp [W,sub_div]
  · norm_num

lemma log_tendsto_bot {L:ℝ→ℂ} (hc:Continuous L) {ζ:ℂ} (hζ:ζ≠0)
    (h:Tendsto (fun s=>exp (L s)) atBot (𝓝 ζ)):
    ∃ b:ℂ,exp b=ζ∧Tendsto L atBot (𝓝 b):=by
  obtain ⟨a,ha,hL⟩:=log_tendsto (hc.comp continuous_neg) hζ (h.comp tendsto_neg_atTop_atBot)
  exact ⟨a,ha,(hL.comp tendsto_neg_atBot_atTop).congr (fun s=>by simp)⟩

lemma initial_below {g h:ℝ→ℂ} (hg:Arc g) (hh:Arc h) {x y:ℝ}
    (hX:Tendsto (fun s=>(g s).im) atBot (𝓝 x)) (hY:Tendsto (fun s=>(h s).im) atBot (𝓝 y)) (hxy:x<y):Below g h:=by
  obtain ⟨a,ha⟩:=eventually_atBot.1 ((hX.eventually_lt_const (show x<(x+y)/2 by linarith)).and
    (hY.eventually_const_lt (show (x+y)/2<y by linarith)))
  obtain ⟨s,hs,t,ht,hgs,hht,he⟩:=exists_good2 hg hh a
  exact ⟨s,t,hgs,hht,he,lt_trans (ha _ hs).1 (ha _ ht).2⟩

/-- A genuine logarithm of a phase path has initial angle fixed by
the actual derivative of the internal chart. Its terminal angle is
the genuine external angle modulo an integer turn. -/
theorem phasePath_log_angles {d:ℕ} (hd:2≤d) (E:ExteriorData d) (hE:∀c,E.chart c=parameterPhi d hd c) {B:ℂ→ℂ}
    (hB:ContinuousOn B (closedBall 0 1)) (hD:DifferentiableAt ℂ B 0) (hDne:deriv B 0≠0)
    {α θ:ℝ} (hθ:θ∈parameterLandingAngles E (B (phaseAngle α)))
    (hne:∀s,phasePath E B α θ s≠B 0) :
    ∃ L:ℝ→ℂ,IsLog (B 0) (phasePath E B α θ) L∧
      Tendsto (fun s=>(L s).im) atBot (𝓝 ((deriv B 0).arg+2*π*α))∧
      Tendsto (fun s=>(L s).re) atTop atTop∧
      ∃ m:ℤ,Tendsto (fun s=>(L s).im) atTop (𝓝 (2*π*(θ+m))):=by
  obtain ⟨L₀,hL₀⟩:=exists_isLog (phasePath_cont E hB hθ) hne (phasePath_bot E hB α θ)
  let M:ℝ→ℂ:=fun s=>L₀ s-((s:ℂ)+(2*π*α:ℝ)*I)
  have hMc:Continuous M:=hL₀.arc.cont.sub (by fun_prop)
  have hM:Tendsto (fun s=>exp (M s)) atBot (𝓝 (deriv B 0)):=
    (phasePath_ratio_bot E hD α θ).congr (fun s=>by dsimp [M];rw [exp_sub,hL₀.eq])
  obtain ⟨a,ha,hA⟩:=log_tendsto_bot hMc hDne hM
  obtain ⟨r,hr⟩:=exp_eq_exp_iff_exists_int.1 (ha.trans (exp_log hDne).symm)
  let L:=fun s=>L₀ s+(2*π*(-r:ℤ):ℝ)*I
  have hLog:IsLog (B 0) (phasePath E B α θ) L:=hL₀.add (-r)
  have hBot:Tendsto (fun s=>(L s).im) atBot (𝓝 ((deriv B 0).arg+2*π*α)):=by
    have hi: a.im=(deriv B 0).arg+2*π*r:=by
      have hh:=congrArg Complex.im hr
      simp [log_im,mul_re,mul_im] at hh
      linarith
    have hh:=((continuous_im.tendsto a).comp hA).add_const (2*π*α-2*π*r)
    rw [hi,show (deriv B 0).arg+2*π*(r:ℝ)+(2*π*α-2*π*r)=(deriv B 0).arg+2*π*α by ring] at hh
    apply hh.congr
    intro s
    dsimp [M,L]
    simp [Complex.mul_im,Complex.mul_re]
    ring
  let N:ℝ→ℂ:=fun s=>L s-((s:ℂ)+(2*π*θ:ℝ)*I)
  have hNc:Continuous N:=hLog.arc.cont.sub (by fun_prop)
  have hN:Tendsto (fun s=>exp (N s)) atTop (𝓝 1):=
    (strip_ratio_top hd E hE θ (B 0)).congr' (by
      filter_upwards [eventually_gt_atTop 0] with s hs
      dsimp [N]
      rw [exp_sub,hLog.eq,phasePath,if_neg hs.not_ge])
  obtain ⟨b,hb,hTop⟩:=log_tendsto hNc one_ne_zero hN
  obtain ⟨m,hm⟩:=Complex.exp_eq_one_iff.1 hb
  have hReal:Tendsto (fun s=>(L s).re) atTop atTop:=by
    have hh: Tendsto (fun s=>(N s).re) atTop (𝓝 b.re):=(continuous_re.tendsto b).comp hTop
    apply (hh.add_atTop tendsto_id).congr
    intro s; simp [N,Complex.mul_re,Complex.mul_im]
  refine ⟨L,hLog,hBot,hReal,m,?_⟩
  have hh:=((continuous_im.tendsto b).comp hTop).add_const (2*π*θ)
  have hbIm:b.im=2*π*m:=by rw [hm];simp [mul_im,mul_re];ring
  rw [hbIm,show 2*π*(m:ℝ)+2*π*θ=2*π*(θ+m) by ring] at hh
  apply hh.congr
  intro s;simp [N,Complex.mul_im,Complex.mul_re]

/-- Actual logarithm order transfers every positive internal angle
interval to the corresponding exterior angular interval, before
choosing any periodic approximating sequence. -/
theorem actual_parameter_phase_ray_order {d:ℕ} (hd:2≤d) (E:ExteriorData d) (hE:∀c,E.chart c=parameterPhi d hd c)
    {U:Set ℂ} {v:ℂ} (B:ClosedPhaseChart U v) (hUK:closure U⊆multibrotSet d)
    {a b:ℝ} (hab:a<b) (hb1:b<a+1) (ha:a∈parameterLandingAngles E (B.H 1))
    {φ φ' θ θ':ℝ} (hφ:0<φ) (hφφ':φ<φ') (hφ':φ'<1)
    (hθI:θ∈Ioo a b) (hθ'I:θ'∈Ioo a b)
    (hθ:θ∈parameterLandingAngles E (B.H (phaseAngle φ)))
    (hθ':θ'∈parameterLandingAngles E (B.H (phaseAngle φ'))):θ<θ':=by
  have hB0:(0:ℂ)∈closedBall 0 1:=by simp
  have hVK:B.H 0∈multibrotSet d:=hUK (B.bijClosed.mapsTo hB0)
  have hRadius:∀ α s:ℝ,s≤0→(Real.exp s:ℂ)*phaseAngle α∈closedBall (0:ℂ) 1:=by
    intro α s hs
    rw [mem_closedBall_zero_iff,norm_mul,norm_phaseAngle,mul_one,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    exact hs
  have hNo:∀ α θ s:ℝ,phasePath E B.H α θ s≠B.H 0:=by
    intro α θ s he
    rcases le_or_gt s 0 with hs|hs
    · rw [phasePath,if_pos hs] at he
      exact mul_ne_zero (by exact_mod_cast (Real.exp_pos s).ne') (exp_ne_zero _) (B.bijClosed.injOn (hRadius _ _ hs) hB0 he)
    · rw [phasePath,if_neg hs.not_ge] at he
      have hh:=scaledPotential_zero_of_mem hd (he.symm ▸ hVK)
      rw [parameterStrip_potential E (q:=(s,_)) hs] at hh
      linarith
  have hPhaseDiffer : ∀ α α':ℝ,α<α'→α'<α+1→phaseAngle α≠phaseAngle α':=by
    intro α α' hα hα' he
    obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 he
    have hk1:(-1:ℝ)<k:=by linarith
    have hk2:(k:ℝ)<0:=by linarith
    exact (show ¬ ((-1:ℤ)<k∧k<0) by omega) ⟨by exact_mod_cast hk1,by exact_mod_cast hk2⟩
  have hPathDis:∀ α α' θ θ':ℝ,phaseAngle α≠phaseAngle α'→phaseAngle θ≠phaseAngle θ'→
      ∀ s t:ℝ,phasePath E B.H α θ s≠phasePath E B.H α' θ' t:=by
    intro α α' θ θ' hα hθ s t he
    rcases le_or_gt s 0 with hs|hs <;> rcases le_or_gt t 0 with ht|ht
    · rw [phasePath,if_pos hs,phasePath,if_pos ht] at he
      have hh:=B.bijClosed.injOn (hRadius _ _ hs) (hRadius _ _ ht) he
      have hN:=congrArg norm hh
      simp only [norm_mul,norm_phaseAngle,mul_one,norm_real,Real.norm_of_nonneg (Real.exp_pos s).le,Real.norm_of_nonneg (Real.exp_pos t).le] at hN
      obtain rfl:=Real.exp_injective hN
      exact hα (mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos s).ne') hh)
    · rw [phasePath,if_pos hs,phasePath,if_neg ht.not_ge] at he
      have hh:=scaledPotential_zero_of_mem hd (hUK (B.bijClosed.mapsTo (hRadius α s hs)))
      rw [he,parameterStrip_potential E (q:=(t,_)) ht] at hh
      linarith
    · rw [phasePath,if_neg hs.not_ge,phasePath,if_pos ht] at he
      have hh:=scaledPotential_zero_of_mem hd (hUK (B.bijClosed.mapsTo (hRadius α' t ht)))
      rw [←he,parameterStrip_potential E (q:=(s,_)) hs] at hh
      linarith
    · rw [phasePath,if_neg hs.not_ge,phasePath,if_neg ht.not_ge] at he
      obtain ⟨_,k,hk⟩:=(parameterStrip_fibers E hs ht).1 he
      exact hθ (phaseAngle_eq_iff.2 ⟨-k,by push_cast;change θ'=θ+(k:ℝ) at hk;linarith⟩)
  have hDer:DifferentiableAt ℂ B.H 0:=B.holo.differentiableAt (ball_mem_nhds _ one_pos)
  have hDerne:deriv B.H 0≠0:=ProperExterior.deriv_ne_zero_of_injOn isOpen_ball B.holo B.bijInner.injOn (mem_ball_self one_pos)
  have ha0:a∈parameterLandingAngles E (B.H (phaseAngle 0)):=by simpa [phaseAngle] using ha
  obtain ⟨L,hL,hLi,hLr,m,hLt⟩:=phasePath_log_angles hd E hE B.cont hDer hDerne ha0 (hNo 0 a)
  obtain ⟨P,hP,hPi,hPr,u,hPt⟩:=phasePath_log_angles hd E hE B.cont hDer hDerne hθ (hNo φ θ)
  obtain ⟨Q,hQ,hQi,hQr,w,hQt⟩:=phasePath_log_angles hd E hE B.cont hDer hDerne hθ' (hNo φ' θ')
  have hPhase0:phaseAngle 0≠phaseAngle φ:=hPhaseDiffer 0 φ hφ (by linarith)
  have hPhase0':phaseAngle 0≠phaseAngle φ':=hPhaseDiffer 0 φ' (hφ.trans hφφ') (by linarith)
  have hPhasePQ:phaseAngle φ≠phaseAngle φ':=hPhaseDiffer φ φ' hφφ' (by linarith)
  have hAnglePQ:phaseAngle θ≠phaseAngle θ':=by
    intro he
    have hLand':θ∈parameterLandingAngles E (B.H (phaseAngle φ')):=by
      change Tendsto (fun t=>parameterStrip E (t,θ)) (𝓝[>]0) (𝓝 (B.H (phaseAngle φ')))
      have hEq:∀ t:ℝ,parameterStrip E (t,θ)=parameterStrip E (t,θ'):=by
        obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 he
        intro t;rw [hj,parameterStrip_turn]
      exact hθ'.congr (fun t=>(hEq t).symm)
    exact hPhasePQ (B.bijClosed.injOn (mem_closedBall_zero_iff.2 (by rw [norm_phaseAngle])) (mem_closedBall_zero_iff.2 (by rw [norm_phaseAngle])) (tendsto_nhds_unique hθ hLand'))
  have hDis {g h:ℝ→ℂ} {α α' θ θ':ℝ}
      (hg:IsLog (B.H 0) (phasePath E B.H α θ) g)
      (hh:IsLog (B.H 0) (phasePath E B.H α' θ') h)
      (hα:phaseAngle α≠phaseAngle α') (hθ:phaseAngle θ≠phaseAngle θ'):Dis g h:=by
    intro s t he
    have he':=congrArg exp he
    rw [hg.eq,hh.eq,sub_left_inj] at he'
    exact hPathDis _ _ _ _ hα hθ _ _ he'
  have hCompare {g h:ℝ→ℂ} (hg:Arc g) (hh:Arc h) (hdis:Dis g h)
      {x y X Y:ℝ} (hX:Tendsto (fun s=>(g s).im) atBot (𝓝 x))
      (hY:Tendsto (fun s=>(h s).im) atBot (𝓝 y)) (hxy:x<y)
      (hgT:Tendsto (fun s=>(g s).re) atTop atTop) (hhT:Tendsto (fun s=>(h s).re) atTop atTop)
      (hG:Tendsto (fun s=>(g s).im) atTop (𝓝 X))
      (hH:Tendsto (fun s=>(h s).im) atTop (𝓝 Y)):X≤Y:=by
    apply (initial_below hg hh hX hY hxy).le_end hg hh hdis _ hG hH
    intro s
    filter_upwards [hgT.eventually_gt_atTop (g s).re,hgT.eventually_gt_atTop (h s).re,
      hhT.eventually_gt_atTop (g s).re,hhT.eventually_gt_atTop (h s).re] with t h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  have hNormalize {β ϑ:ℝ} {K:ℝ→ℂ} {l:ℤ}
      (hβ:0<β) (hβ':β<1) (hϑ:ϑ∈Ioo a b)
      (hK:IsLog (B.H 0) (phasePath E B.H β ϑ) K)
      (hKi:Tendsto (fun s=>(K s).im) atBot (𝓝 ((deriv B.H 0).arg+2*π*β)))
      (hKr:Tendsto (fun s=>(K s).re) atTop atTop)
      (hKt:Tendsto (fun s=>(K s).im) atTop (𝓝 (2*π*(ϑ+l)))):l=m:=by
    have hp:=hPhaseDiffer 0 β hβ (by linarith)
    have ht:=hPhaseDiffer a ϑ hϑ.1 (hϑ.2.trans hb1)
    have h1:=hCompare hL.arc hK.arc (hDis hL hK hp ht) hLi hKi (by nlinarith [Real.pi_pos]) hLr hKr hLt hKt
    let L':ℝ→ℂ:=fun s=>L s+(2*π*(1:ℤ):ℝ)*I
    have hL':IsLog (B.H 0) (phasePath E B.H 0 a) L':=hL.add 1
    have hL'i:Tendsto (fun s=>(L' s).im) atBot (𝓝 ((deriv B.H 0).arg+2*π*0+2*π)):=
      (hLi.add_const (2*π)).congr (fun s=>by simp [L'])
    have hL'r:Tendsto (fun s=>(L' s).re) atTop atTop:=hLr.congr (fun s=>by simp [L'])
    have hL't:Tendsto (fun s=>(L' s).im) atTop (𝓝 (2*π*(a+(m:ℝ))+2*π)):=
      (hLt.add_const (2*π)).congr (fun s=>by simp [L'])
    have h2:=hCompare hK.arc hL'.arc (hDis hK hL' hp.symm ht.symm) hKi hL'i
      (by nlinarith [Real.pi_pos,mul_pos Real.pi_pos (show 0<1-β by linarith)]) hKr hL'r hKt hL't
    have hπ:0<2*π:=by positivity
    have h3:a+(m:ℝ)≤ϑ+l:=le_of_mul_le_mul_left h1 hπ
    have h4:ϑ+(l:ℝ)≤a+m+1:=le_of_mul_le_mul_left (by nlinarith [h2]) hπ
    have h5:(m:ℝ)-1<l:=by linarith [hϑ.2,hb1]
    have h6:(l:ℝ)<m+1:=by linarith [hϑ.1]
    have h5':m-1<l:=by exact_mod_cast h5
    have h6':l<m+1:=by exact_mod_cast h6
    omega
  have hu:=hNormalize hφ (hφφ'.trans hφ') hθI hP hPi hPr hPt
  have hw:=hNormalize (hφ.trans hφφ') hφ' hθ'I hQ hQi hQr hQt
  subst u
  subst w
  have he:=hCompare hP.arc hQ.arc (hDis hP hQ hPhasePQ hAnglePQ) hPi hQi
    (by nlinarith [Real.pi_pos,mul_pos Real.pi_pos (sub_pos.2 hφφ')]) hPr hQr hPt hQt
  have hLe:θ≤θ':=by
    have hh:=le_of_mul_le_mul_left he (show 0<2*π by positivity)
    linarith
  exact lt_of_le_of_ne hLe (fun e=>hAnglePQ (congrArg phaseAngle e))

end GeneralMultibrot.UnboundedActualParameterRayOrder
