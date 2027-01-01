/- True full-return maps of a satellite Frame, with exact complex
lifted-arm law, holomorphic estimates and actual radial-arm bound. -/
module
public import GeneralMultibrot.UnboundedActualFrameReturnPhysical
public import GeneralMultibrot.UnboundedActualProp95b
public import GeneralMultibrot.UnboundedCenterStolzOrbit
public import GeneralMultibrot.UnboundedBasedTurns
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedActualArmHalfplane GeneralMultibrot.UnboundedActualPairPath
open GeneralMultibrot.UnboundedActualFrameUndo GeneralMultibrot.UnboundedActualAdmissiblePull
open GeneralMultibrot.UnboundedActualFrameReturnPhysical GeneralMultibrot.UnboundedActualProp95b
open GeneralMultibrot.UnboundedPunctureCharts (lift_eq)
open GeneralMultibrot.UnboundedCenterGeometry GeneralMultibrot.UnboundedCenterGeometry.Data
open GeneralMultibrot.UnboundedCenterPick GeneralMultibrot.UnboundedArcDerivativeSum
open GeneralMultibrot.UnboundedFiniteOrbitArea (DynamicsDegree)
namespace GeneralMultibrot.UnboundedActualFrameReturnControls
set_option maxHeartbeats 2300000
variable [Deg:CuspDegree]

/-- The normalized actual inverse return supplied by the Frame agrees
with the full physical complex arm, not just the radial trace. -/
theorem actual_frame_full_arm_complex {C:ℝ} (F:Frame C) {c:ℂ} (hc:IsCenter Deg.d c F.n)
    (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple)
    (hS:(F.S:Set ℂ)=centerMarks Deg.d c)
    (hT:∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))
    (hTau:∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i):
    ∀i,∀y∈H,F.I i F.n ((T i).A y)=(T i).A (y/(Deg.d:ℂ)):=by
  intro i
  have hQ:=frame_cover F G T hS hT i
  let f:ℂ→ℂ:=fun z=>(criticalIter Deg.d c)^[F.n] (F.P i z)
  let R:=F.I i F.n
  let A:ℂ→ℂ:=(T i).A
  have hd0:0<Deg.d:=by have :=Deg.hd;omega
  have hD:(Deg.d:ℂ)≠0:=Nat.cast_ne_zero.2 hd0.ne'
  have hm:MapsTo (fun y:ℂ=>y/(Deg.d:ℂ)) H H:=fun y hy=>by
    change 0≤(y/(Deg.d:ℂ)).re
    rw [div_natCast_re];exact div_nonneg hy (by positivity)
  have hR:=actual_frame_full_return F G T hT hTau i
  have he:∀y∈H,f (R (A y))=f (A (y/(Deg.d:ℂ))):=by
    intro y hy
    dsimp [f,R,A]
    rw [hR _ (mem_ball1.2 ((hT i).A_maps _ hy)),(hT i).A_eq _ hy,(hT i).A_eq _ (hm hy)]
    have hh:=actual_phase_power_return Deg.hd hc G (idx_lt F.n_pos i) 1 (exp_H_ne_zero_le (hm hy)).2
    simp only [one_mul,pow_one] at hh
    rw [hh]
    congr 1
    rw [←Complex.exp_nat_mul]
    congr 1
    field_simp
  have hAvoid:∀y∈H,f (R (A y))∉centerMarks Deg.d c:=fun y hy=>by
    dsimp [f,R,A];rw [hR _ (mem_ball1.2 ((hT i).A_maps _ hy))]
    exact hQ.maps (mem_ball1.2 ((hT i).A_maps _ hy))
  exact lift_eq (q:=f) Hconvex.isPreconnected
    ((F.I_diff i F.n).continuousOn.comp (hT i).A_cont (fun y hy=>mem_ball1.2 ((hT i).A_maps _ hy)))
    ((hT i).A_cont.comp (by fun_prop) hm)
    (fun y hy=>local_cover_return_inj Deg.hd hQ (F.I_maps i F.n (mem_ball1.2 ((hT i).A_maps _ hy))) (hAvoid y hy))
    he wire_zero (by change F.I i F.n ((T i).A 0)=(T i).A (0/(Deg.d:ℂ));rw [(hT i).A_zero,F.I_zero,zero_div,(hT i).A_zero])

/-- Uniform actual full-return Schwarz contraction controls, including
the outer stronger E-ratio. -/
theorem actual_frame_return_controls {C:ℝ} (hC:1≤C):
    ∃ C₅ c₇ q:ℝ,1≤C₅∧0<c₇∧c₇≤1∧0<q∧q<1∧
    ∀ F:Frame C,∀i:ℤ,Map C₅ c₇ F.k (F.I i F.n)∧
      (∀u:ℂ,‖u‖<1→1-1/(F.k:ℝ)≤‖u‖→Pick.E (F.I i F.n u)≤q*Pick.E u):=by
  obtain ⟨C',hCC',hData⟩:=data_of_frame hC
  obtain ⟨C₅,c₇,hC₅,hc₇,hc₇',hMap⟩:=GeneralMultibrot.UnboundedCenterGeometry.Data.map (hC.trans hCC')
  obtain ⟨q,hq,hq',hOuter⟩:=lemma_6_7a (hC.trans hCC') (a:=1) le_rfl
  refine ⟨C₅,c₇,q,hC₅,hc₇,hc₇',hq,hq',?_⟩
  intro F i
  obtain ⟨D,A,hk,hnm,_,_,hI,_,_,_,_,_⟩:=hData F
  have hR:D.R i=F.I i F.n:=by simp [Data.R,Data.n,Frame.n,hI,hk,hnm]
  have hK:2*(1:ℝ)≤D.k:=by have := D.two_le;norm_num;exact_mod_cast D.two_le
  constructor
  · simpa [hk,hR] using hMap D i
  · intro u hu hInner
    have hh:=hOuter D i hK u hu (by simpa [hk] using hInner)
    simpa [hR,Pick.E,UnboundedCenterPick.E] using hh

lemma d_adic_represent {d:ℕ} (hd:2≤d) {L s:ℝ} (hL:0<L) (hs:0<s) (hsL:s≤L):
    ∃m:ℕ,∃t∈Icc (L/(d:ℝ)) L,s=t/(d:ℝ)^m:=by
  have hdR:(1:ℝ)<d:=by exact_mod_cast (show 1<d by omega)
  have hd0:0<(d:ℝ):=by linarith
  obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt (L/s) hdR
  have hEx:∃m:ℕ,L/(d:ℝ)≤s*(d:ℝ)^m:=by
    refine ⟨N,?_⟩
    rw [div_lt_iff₀ hs] at hN
    have h:=div_le_self hL.le hdR.le
    nlinarith
  let m:=Nat.find hEx
  have hm:=Nat.find_spec hEx
  let t:=s*(d:ℝ)^m
  have htL:t≤L:=by
    rcases Nat.eq_zero_or_pos m with h|h
    · simpa [t,h]
    · obtain ⟨l,hl⟩:=Nat.exists_eq_succ_of_ne_zero h.ne'
      have hp:l<m:=by omega
      have hp':¬ L/(d:ℝ)≤s*(d:ℝ)^l:=Nat.find_min hEx hp
      have h1:s*(d:ℝ)^l<L/(d:ℝ):=lt_of_not_ge hp'
      dsimp [t];rw [hl,pow_succ,←mul_assoc]
      exact (lt_div_iff₀ hd0).1 h1 |>.le
  exact ⟨m,t,⟨hm,htL⟩,by dsimp [t];rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hd0.ne')]⟩

/-- Every point of the actual initial radial arm is at distance
at most log k+constant, not only its half-radius endpoint. -/
theorem actual_frame_arm_radial_bound {C:ℝ} (hC:1≤C):
    ∃ B:ℝ,0<B∧∀(F:Frame C) (c:ℂ) (hc:IsCenter Deg.d c F.n)
      (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple),
      ((F.S:Set ℂ)=centerMarks Deg.d c)→
      (∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))→
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
      ∀i,∀s∈Icc (0:ℝ) (Real.log 2),dd 0 ((T i).A s)≤Real.log F.k+B:=by
  letI:DynamicsDegree:=⟨Deg.d,Deg.hd⟩
  obtain ⟨M,hM,hMid⟩:=actual_frame_midpoint_distance (Deg:=Deg) hC
  have hdR:(2:ℝ)≤Deg.d:=by exact_mod_cast Deg.hd
  have hd0:0<(Deg.d:ℝ):=by linarith
  have hld:0≤Real.log (Deg.d:ℝ):=Real.log_nonneg (by linarith)
  refine ⟨M+Real.log Deg.d,by linarith,?_⟩
  intro F c hc G T hS hT hTau i s hs
  let A:ℂ→ℂ:=(T i).A
  let R:=F.I i F.n
  have hRA:=actual_frame_full_arm_complex F hc G T hS hT hTau i
  have hRe:=actual_frame_full_return F G T hT hTau i
  have hAd:=actual_based_arm_hol G (idx_lt F.n_pos i).le (frame_cover F G T hS hT i) (hT i).A_cont (hT i).A_maps (hT i).A_eq
  by_cases hs0:s=0
  · rw [hs0,ofReal_zero,(hT i).A_zero,dd_self]
    have hk:1≤(F.k:ℝ):=by exact_mod_cast (show 1≤F.k by have := F.two_le;omega)
    linarith [Real.log_nonneg hk]
  have hsp:0<s:=lt_of_le_of_ne hs.1 (Ne.symm hs0)
  obtain ⟨m,t,ht,hst⟩:=d_adic_represent (Deg:=Deg) Deg.hd (Real.log_pos one_lt_two) hsp hs.2
  have ht0:0<t:=(div_pos (Real.log_pos one_lt_two) hd0).trans_le ht.1
  have hTh:(t:ℂ)∈H:=by change 0≤(t:ℂ).re;rw [ofReal_re];exact ht0.le
  have hAm:‖A t‖<1:=(hT i).A_maps _ hTh
  have hAr:‖A (Real.log 2)‖<1:=(hT i).A_maps _ (by change 0≤((Real.log 2:ℝ):ℂ).re;rw [ofReal_re];exact Real.log_nonneg one_le_two)
  have hVertical:=dd_arm_vertical hAd (hT i).A_maps 0 (Real.log_pos one_lt_two) ht0
  rw [show angleLog 0=0 by simp [angleLog],add_zero,add_zero,abs_of_nonneg (sub_nonneg.2 (Real.log_le_log ht0 ht.2))] at hVertical
  have hV:Real.log (Real.log 2)-Real.log t≤Real.log Deg.d:=by
    have hh:=Real.log_le_log (div_pos (Real.log_pos one_lt_two) hd0) ht.1
    rw [Real.log_div (Real.log_pos one_lt_two).ne' hd0.ne'] at hh
    linarith
  have hMt:=hMid F c G T hT hTau i
  have hh:=dd_tri (a:=0) (b:=A (Real.log 2)) (c:=A t) (by simp) hAr hAm
  have hM':dd 0 (A t)≤Real.log F.k+M+Real.log Deg.d:=by dsimp [A] at *;linarith
  have h0:R^[m] 0=0:=iterate_fixed (F.I_zero i F.n) m
  have hRD:DifferentiableOn ℂ R^[m] (ball 0 1):=(F.I_diff i F.n).iterate (F.I_maps i F.n) _
  have hRM:MapsTo R^[m] (ball (0:ℂ) 1) (ball 0 1):=(F.I_maps i F.n).iterate _
  have hRet:=dd_map hRD hRM (a:=0) (b:=A t) (by simp) hAm
  rw [h0,(actual_return_iterate Deg.hd (F.I_maps i F.n) (hT i).A_maps hRe hRA m).2 _ hTh] at hRet
  have he:(t:ℂ)/((Deg.d^m:ℕ):ℂ)=(s:ℂ):=by rw [hst];push_cast;rfl
  rw [he] at hRet
  linarith

end GeneralMultibrot.UnboundedActualFrameReturnControls
