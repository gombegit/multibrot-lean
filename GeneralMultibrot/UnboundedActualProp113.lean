/- Genuine Proposition 11.3 after the actual SideSeed: the external
root-side ray is shifted by true full returns in its normalized
physical based cover. Uniform outer and inner contraction are
the verified actual satellite Frame estimates. -/
module
public import GeneralMultibrot.UnboundedActualFrameReturnControls
public import GeneralMultibrot.UnboundedActualChainSideSeed
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualRayPairEnd GeneralMultibrot.UnboundedActualCapSideSeed
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedActualFrameUndo GeneralMultibrot.UnboundedActualFrameReturnPhysical
open GeneralMultibrot.UnboundedActualFrameReturnControls GeneralMultibrot.UnboundedBasedTurns
open GeneralMultibrot.UnboundedPunctureCharts (lift_eq)
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualMovingDepthFamily GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
namespace GeneralMultibrot.UnboundedActualProp113
set_option maxHeartbeats 3300000
variable [Deg:CuspDegree]

lemma selected_zero_log {y:ℂ} (hy:y.re=0) (hI:|y.im|≤π) (he:exp (-y)=1):y=0:=by
  obtain ⟨m,hm⟩:=Complex.exp_eq_one_iff.1 he
  have hIm:=congrArg im hm
  simp [mul_im,mul_re] at hIm
  have ha:2*π*|(m:ℝ)|≤π:=by
    have hh:|(-y).im|=|((m:ℂ)*(2*(π:ℂ)*I)).im|:=congrArg (fun z:ℂ=>|z.im|) hm
    simp [mul_im,mul_re,abs_mul,abs_of_nonneg Real.pi_pos.le] at hh
    linarith
  have hm0:m=0:=by
    by_contra hn
    have hM:1≤|(m:ℝ)|:=by exact_mod_cast Int.one_le_abs hn
    nlinarith [mul_le_mul_of_nonneg_left hM (show 0≤2*π by positivity),Real.pi_pos]
  rw [hm0,Int.cast_zero,zero_mul,neg_eq_zero] at hm
  exact hm

lemma full_phase_iter {d n:ℕ} {θ:ℝ} (h:(phaseAngle θ)^(d^n)=phaseAngle θ) (m:ℕ):
    phaseAngle ((d:ℝ)^(m*n)*θ)=phaseAngle θ:=by
  have hh:(phaseAngle θ)^(d^(m*n))=phaseAngle θ:=by
    induction m with
    | zero=>simp
    | succ m ih=>rw [Nat.succ_mul,pow_add,pow_mul,ih,h]
  rw [show (d:ℝ)^(m*n)=((d^(m*n):ℕ):ℝ) by push_cast;rfl,phaseAngle_pow]
  exact hh

/-- The physical normalized lift of a vertex-side ray is exactly
transported by the actual based full return. -/
theorem actual_root_end_shift {C:ℝ} (F:Frame C) {c:ℂ} (hc:IsCenter Deg.d c F.n)
    (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple)
    (hS:(F.S:Set ℂ)=centerMarks Deg.d c)
    (hT:∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))
    (hTau:∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)
    (i:ℤ) {θ:ℝ} (hP:(phaseAngle θ)^(Deg.d^F.n)=phaseAngle θ)
    {V:ℝ→ℂ} (hV:End Deg.d Deg.hd c (F.P i) (T i).A 0 θ V):
    ∀ (m:ℕ) (s:ℝ),V (s+(m*F.n:ℕ))=(F.I i F.n)^[m] (V s):=by
  intro m
  have hQ:=frame_cover F G T hS hT i
  have hPhase:=full_phase_iter (Deg:=Deg) hP m
  have hV':End Deg.d Deg.hd c (F.P i) (T i).A 0 ((Deg.d:ℝ)^(m*F.n)*θ) V:=by
    refine ⟨hV.cont,hV.lim,fun s=>⟨(hV.lift s).1,?_⟩⟩
    rw [(hV.lift s).2]
    change physicalStrip Deg.hd c ((Deg.d:ℝ)^(-s), θ)=physicalStrip Deg.hd c ((Deg.d:ℝ)^(-s),(Deg.d:ℝ)^(m*F.n)*θ)
    rw [physicalStrip_eq_angle_ray,physicalStrip_eq_angle_ray,hPhase]
  obtain ⟨D,hDd,hDm,hDe,hDi,hDA,hShift⟩:=actual_pair_end_return Deg.hd hc G (idx_lt F.n_pos i) hQ
    (hT i).A_cont (hT i).A_maps (hT i).A_eq (F.I_diff i F.n) (F.I_maps i F.n)
    (actual_frame_full_return F G T hT hTau i) (actual_frame_full_arm_complex F hc G T hS hT hTau i)
    m 0 (by norm_num) hV hV'
  have hD0:D 0=0:=by
    have hh:=hDA 0 wire_zero
    simpa [(hT i).A_zero,angleLog] using hh
  have hDId:∀u∈ball (0:ℂ) 1,D u=u:=lift_eq (q:=F.P i) isPreconnected_ball hDd.continuousOn continuousOn_id
    (fun z hz=>hQ.inj_near (mem_ball1.1 (hDm hz))) (fun z hz=>hDe z (mem_ball1.1 hz)) (mem_ball_self one_pos) hD0
  intro s
  rw [hShift,hDId _ (hV.lift s).1]

/-- The actual Prop11.3 three bounds. Constants depend only on the
genuine Frame control and SideSeed coefficient X, not on cycle
period, denominator, or chosen root ray. -/
theorem actual_prop113 {C X:ℝ} (hC:1≤C) (hX:0≤X):
    ∃ C₁₇:ℝ,1≤C₁₇∧∀(F:Frame C) (c:ℂ) (hc:IsCenter Deg.d c F.n)
      (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple),
      ((F.S:Set ℂ)=centerMarks Deg.d c)→
      (∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))→
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
      ∀(i:ℤ) (L a b:ℝ),1≤L→
      SideSeed Deg.d F.n Deg.hd c G (idx F.n i) (F.P i) (T i).A a b (2*(F.n:ℝ)*L^2) (X*Real.sqrt L)→
      ∀θ:ℝ,θ=a∨θ=b→θ∈landingAngles Deg.d Deg.hd c (G.H (idx F.n i) 1)→
      (phaseAngle θ)^(Deg.d^F.n)=phaseAngle θ→
      ∀V:ℝ→ℂ,End Deg.d Deg.hd c (F.P i) (T i).A 0 θ V→
      ∀s:ℝ,
        ((F.n:ℝ)*(2*L^2+C₁₇*Real.sqrt L)≤s→‖V s‖<1-1/(F.k:ℝ))∧
        (∀x:ℝ,1≤x→x<(F.k:ℝ)/2→(F.n:ℝ)*(2*L^2+C₁₇*Real.sqrt L+C₁₇*x)≤s→‖V s‖<1-x/F.k)∧
        ∀x:ℝ,0<x→x≤1/4→(F.n:ℝ)*(2*L^2+C₁₇*Real.sqrt L+C₁₇*F.k*Real.log (2/x))≤s→‖V s‖≤x:=by
  obtain ⟨M,hM,hArm⟩:=actual_frame_arm_radial_bound (Deg:=Deg) hC
  obtain ⟨C₅,c₇,q,hC₅,hc₇,hc₇',hq,hq',hControls⟩:=actual_frame_return_controls (Deg:=Deg) hC
  obtain ⟨K₄,hK₄,hTurn⟩:=turns (C₅:=C₅) hc₇ hc₇' hq hq'
  let C₁₇:=K₄*(X+M+2)+1
  have hC17:1≤C₁₇:=by dsimp [C₁₇];nlinarith
  have hC17':2*K₄+1≤C₁₇:=by dsimp [C₁₇];nlinarith
  refine ⟨C₁₇,hC17,?_⟩
  intro F c hc G T hS hT hTau i L a b hL hSeed θ hθ hθLand hθPer V hV s
  have hn:0<(F.n:ℝ):=by exact_mod_cast F.n_pos
  have hk:(2:ℝ)≤F.k:=by exact_mod_cast F.two_le
  have hk0:0<(F.k:ℝ):=by linarith
  have hS1:1≤Real.sqrt L:=by rw [Real.le_sqrt (by norm_num) (by linarith)];linarith
  have hSeedNear:∀t:ℝ,2*(F.n:ℝ)*L^2≤t→∃v∈Icc (0:ℝ) (Real.log 2),dd (V t) ((T i).A v)≤X*Real.sqrt L:=by
    obtain ⟨y,hy,hyI,hyE,hY⟩:=hSeed 0 1 θ (by simp) hθLand (by
      rcases hθ with rfl|rfl <;> simp)
    have h0:y=0:=selected_zero_log (Deg:=Deg) hy hyI hyE
    subst y
    intro t ht
    apply hY V hV.cont ?_ hV.lift t ht
    have hh:=hV.lim
    simpa [angleLog] using hh
  have hSeedDist:∀t:ℝ,2*(F.n:ℝ)*L^2≤t→dd 0 (V t)≤Real.log F.k+(X+M)*Real.sqrt L:=by
    intro t ht
    obtain ⟨v,hv,hdv⟩:=hSeedNear t ht
    have hAv:‖(T i).A v‖<1:=(hT i).A_maps _ (by change 0≤(v:ℂ).re;rw [ofReal_re];exact hv.1)
    have hVn:‖V t‖<1:=mem_ball1.1 (hV.lift t).1
    have hh:=dd_tri (a:=0) (b:=(T i).A v) (c:=V t) (by simp) hAv hVn
    rw [dd_comm ((T i).A v) (V t)] at hh
    have hA:=hArm F c hc G T hS hT hTau i v hv
    nlinarith [mul_le_mul_of_nonneg_left hS1 hM.le]
  obtain ⟨hMap,hOuter⟩:=hControls F i
  have main:∀y:ℝ,0≤y→(F.n:ℝ)*(2*L^2+C₁₇*Real.sqrt L+K₄*y)≤s→
      ‖V s‖<(1-1/(F.k:ℝ))*Real.exp (-(y/F.k)):=by
    intro y hy hs
    have hz:0≤(s-2*(F.n:ℝ)*L^2)/(F.n:ℝ):=by
      refine div_nonneg ?_ hn.le
      have h0:0≤(F.n:ℝ)*(C₁₇*Real.sqrt L+K₄*y):=by positivity
      nlinarith
    let m:=⌊(s-2*(F.n:ℝ)*L^2)/(F.n:ℝ)⌋₊
    have hm₁:(m:ℝ)*F.n≤s-2*(F.n:ℝ)*L^2:=(le_div_iff₀ hn).1 (Nat.floor_le hz)
    have hm₂:(s-2*(F.n:ℝ)*L^2)/(F.n:ℝ)<m+1:=Nat.lt_floor_add_one _
    have hm₃:C₁₇*Real.sqrt L+K₄*y≤(s-2*(F.n:ℝ)*L^2)/(F.n:ℝ):=by rw [le_div_iff₀ hn];nlinarith
    let t:=s-(m*F.n:ℕ)
    have ht:2*(F.n:ℝ)*L^2≤t:=by
      change 2*(F.n:ℝ)*L^2≤s-((m*F.n:ℕ):ℝ)
      calc
        _=s-(s-2*(F.n:ℝ)*L^2):=by ring
        _≤s-(m:ℝ)*(F.n:ℝ):=sub_le_sub_left hm₁ s
        _=_:= congrArg (fun u:ℝ=>s-u) (Nat.cast_mul m F.n).symm
    have hNow:=hSeedDist t ht
    have hVn:‖V t‖<1:=mem_ball1.1 (hV.lift t).1
    have hTurn:=hTurn (F.k:ℝ) (F.I i F.n) hMap hOuter (V t) ((X+M)*Real.sqrt L) hVn (by positivity) hNow y hy m
    have he:=actual_root_end_shift F hc G T hS hT hTau i hθPer hV m t
    dsimp [t] at he
    rw [sub_add_cancel] at he
    rw [he]
    apply hTurn
    have h8:K₄*((X+M)*Real.sqrt L+1)+1≤C₁₇*Real.sqrt L:=by
      dsimp [C₁₇];nlinarith [mul_le_mul_of_nonneg_left hS1 (show 0≤(2:ℝ)*K₄+1 by linarith)]
    linarith
  refine ⟨fun hs=>?_,fun x hx hxk hs=>?_,fun x hx hx4 hs=>?_⟩
  · simpa using main 0 le_rfl (by simpa using hs)
  · have hh:=main (2*x) (by linarith) (le_trans (mul_le_mul_of_nonneg_left (by nlinarith) hn.le) hs)
    have h1:x/(F.k:ℝ)≤1/2:=by rw [div_le_iff₀ hk0];linarith
    have h2:=one_sub_exp (show 0≤x/(F.k:ℝ) by positivity) h1
    rw [←mul_div_assoc] at h2
    have h3:Real.exp (-(2*x/(F.k:ℝ)))≤1-x/F.k:=h2
    have h4:0≤Real.exp (-(2*x/(F.k:ℝ))):=(Real.exp_pos _).le
    exact hh.trans_le ((mul_le_of_le_one_left h4 (by linarith [one_div_nonneg.2 hk0.le])).trans h3)
  · have hlog:0≤Real.log (2/x):=Real.log_nonneg (by rw [le_div_iff₀ hx];linarith)
    have hh:=main ((F.k:ℝ)*Real.log (2/x)) (by positivity) (le_trans (mul_le_mul_of_nonneg_left (by
      have hh:0≤(F.k:ℝ)*Real.log (2/x):=by positivity
      nlinarith) hn.le) hs)
    rw [mul_div_cancel_left₀ _ hk0.ne',Real.exp_neg,Real.exp_log (by positivity),inv_div] at hh
    have h1:(1-1/(F.k:ℝ))*(x/2)≤x:=by
      exact (mul_le_of_le_one_left (by positivity : 0≤x/2) (by linarith [one_div_nonneg.2 hk0.le])).trans (by linarith)
    exact hh.le.trans h1

end GeneralMultibrot.UnboundedActualProp113
