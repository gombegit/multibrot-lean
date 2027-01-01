/-
Physical finite-center Frame construction from the genuine contact
mark, its actual phase ray rotation and a single degree-uniform
inverse-multiplier estimate. Everything else is built from actual
periodic covers, coherent phase charts and exact cusp geometry.
-/
module
public import GeneralMultibrot.UnboundedActualCenterArmOrderFrame
public import GeneralMultibrot.UnboundedActualCenterFrame
public import GeneralMultibrot.UnboundedActualBasedCovers
public import GeneralMultibrot.UnboundedActualBasedFamily
public import GeneralMultibrot.UnboundedActualBasedFamilyArms

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedCenterIntegerIndex
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree Univ)
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualMarkedContactFamily
open GeneralMultibrot.UnboundedActualCenterCuspFamily GeneralMultibrot.UnboundedActualCenterArmOrderFrame
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedActualBasedCovers GeneralMultibrot.UnboundedActualBasedFamily
open GeneralMultibrot.UnboundedActualBasedFamilyArms
open GeneralMultibrot.UnboundedActualCenterAreaStep GeneralMultibrot.ArcOrder
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.CenterContactDynamics
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualRayReturnOrder
namespace GeneralMultibrot.UnboundedActualCenterFrameAssembly
set_option maxHeartbeats 2600000

/-- Construct every field of the physical finite-center Frame from
actual center contact marks, actual orientation, and the true center
inverse multiplier bound. No other analytic or topological field is
assumed. -/
theorem actual_center_frame_from_mark_der {d m k ν:ℕ} (hd:2≤d) (hm:0<m) (hk:2≤k)
    {ν':ℤ} (hInv:(k:ℤ)∣(ν:ℤ)*ν'-1) {ξ:ℂ} (hξ:IsPrimitiveRoot ξ k)
    {c q:ℂ} (hc:IsCenter d c (k*m)) (hq:ExactPeriodicPoint d c q m)
    (hContacts:∀j,orbitPoint d c q j∈phaseContacts d c (k*m) j)
    (hθ:∀j:ℕ,∃ θ:ℤ→ℝ,StrictMono θ∧(∀r,θ (r+k)=θ r+1)∧
      (∀r,∃ b:ℤ,(d:ℝ)^m*θ r=θ (r+ν)+b)∧
      (∀r,θ r∈landingAngles d hd c (orbitPoint d c q j)))
    {C:ℝ} (hC:1≤C)
    (hDer:‖(cycleMultiplier d c q m)⁻¹-ξ‖≤C/(k:ℝ)^2)
    (hDerK:1/(C*k)≤1-‖(cycleMultiplier d c q m)⁻¹‖^k):
    letI: CuspDegree:=⟨d,hd⟩
    ∃ F:Frame C,F.k=k∧F.nm=m∧F.ν=(ν:ℤ)∧F.ν'=ν' ∧
      (∀i:ℤ,F.w i=orbitPoint d c 0 (idx (k*m) i))∧
      ((F.S:Set ℂ)=centerMarks d c)∧
      (∀i:ℤ,F.P i 0∈phaseContacts d c (k*m) (idx (k*m) i))∧
      ∃ (G:MarkedPhaseFamily d (k*m) c) (T:ℤ→CuspTuple),
        (∀i,GoodCusp d (k*m) c G (idx (k*m) i) (F.P i) (T i))∧
        (∀i,F.F i=G.H (idx (k*m) i))∧
        (∀i,(T i).η=F.η i ∧ (T i).y=F.y i ∧ (T i).τ=F.τ i):=by
  classical
  letI : CuspDegree:=⟨d,hd⟩
  let n:=k*m
  have hn:0<n:=hc.1
  have hn2:2≤n:=by dsimp [n];nlinarith
  have hmnD:m∣n:=⟨k,by simp [n,mul_comm]⟩
  have hq0:q∈phaseContacts d c n 0:=by simpa using hContacts 0
  obtain ⟨G,hG⟩:=actual_contact_marked_phase_family hd hc hq0
  let w:ℤ→ℂ:=fun i=>orbitPoint d c 0 (idx n i)
  let v:ℤ→ℂ:=fun i=>G.H (idx n i) 1
  have hv:∀i,v i=orbitPoint d c q (idx m i):=by
    intro i
    unfold v
    rw [hG _ (idx_lt hn i),orbitPoint_mod_period hq.periodic,idx_mod_of_dvd hm hn hmnD]
  have hvPer:∀i,v (i+m)=v i:=by intro i;rw [hv,hv,idx_period hm]
  have hvAvoid:∀i,v i∉centerMarks d c:=fun i=>actual_phase_chart_avoids_marks_except_center hd hc G
    (idx_lt hn i) 1 (by simp) one_ne_zero
  obtain ⟨P,hP,hP0,hPper⟩:=actual_periodic_based_covers hd hn2 hm hc hvAvoid hvPer
  have hPidx:∀i,P (idx n i:ℤ)=P i:=by
    intro i
    apply periodic_int_congr hPper
    rw [idx_cast hn,←dvd_neg,neg_sub]
    exact (Int.natCast_dvd_natCast.2 hmnD).trans ((show (n:ℤ)∣i-i%(n:ℤ) from Int.dvd_self_sub_emod))
  have hPstep:∀i:ℤ,criticalIter d c (P i 0)=P (i+1) 0:=by
    intro i
    rw [hP0,hP0,hv,hv]
    have he:=idx_add_nat hm i 1
    push_cast at he
    rw [he,←orbitPoint_mod_period hq.periodic (idx m i+1),orbitPoint_succ];rfl
  obtain ⟨I,hId,hIm,hIper,hI0,hIe,hIid,hIcomp,hIder⟩:=actual_based_inverse_family hd c hm hP hPper hPstep
  obtain ⟨T,hT,hTper⟩:=actual_periodic_center_cusps hd hn2 hc G hP hP0 hPidx
  let A:ℤ→ℂ→ℂ:=fun i=>(T i).A
  have hA:=actual_based_family_arm_shift hd hc G hP hP0
    (A:=A) (fun i=>(hT i).A_cont) (fun i u hu=>(hT i).A_maps u hu)
    (fun i u hu=>(hT i).A_eq u hu) (fun i=>(hT i).A_zero)
    hId hIm hI0 hIe
  have hθ':∀i:ℤ,∃ θ:ℤ→ℝ,StrictMono θ∧(∀r,θ (r+k)=θ r+1)∧
      (∀r,∃ b:ℤ,(d:ℝ)^m*θ r=θ (r+ν)+b)∧(∀r,θ r∈landingAngles d hd c (G.H (idx n i) 1)):=by
    intro i
    rw [show G.H (idx n i) 1=orbitPoint d c q (idx m i) from hv i]
    exact hθ (idx m i)
  obtain ⟨t,hTe,hTm,hTp⟩:=actual_center_cusp_frame_order hd hm hk hInv hc hq hContacts G hG hP hP0 hPper hT hθ'
  let S:= (Finset.range n).image (fun j:ℕ=>orbitPoint d c 0 j)
  have hS:(S:Set ℂ)=centerMarks d c:=by
    rw [centerMarks_eq hc]
    ext z
    simp [S,n]
  have hS_card:S.card=n:=by
    rw [Finset.card_image_of_injOn,Finset.card_range]
    intro a ha b hb he
    have h1:a<Function.minimalPeriod (criticalIter d c) 0:=by rw [hc.2];exact Finset.mem_range.1 ha
    have h2:b<Function.minimalPeriod (criticalIter d c) 0:=by rw [hc.2];exact Finset.mem_range.1 hb
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod h1 h2).1 he
  have hwMem:∀i,w i∈(S:Set ℂ):=by intro i;rw [hS];exact ⟨idx n i,rfl⟩
  have hwNe:∀i j:ℤ,¬ (n:ℤ)∣j-i→w j≠w i:=by
    intro i j hne he
    have h1:idx n j<Function.minimalPeriod (criticalIter d c) 0:=by rw [hc.2];exact idx_lt hn _
    have h2:idx n i<Function.minimalPeriod (criticalIter d c) 0:=by rw [hc.2];exact idx_lt hn _
    exact idx_ne hn hne ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod h1 h2).1 he)
  let Fchart:ℤ→ℂ→ℂ:=fun i=>G.H (idx n i)
  have hFdiff:∀i,DifferentiableOn ℂ (Fchart i) (ball 0 1):=by
    intro i
    obtain ⟨Q,hQ⟩:=G.chart _ (idx_lt hn i).le
    change DifferentiableOn ℂ (G.H (idx n i)) (ball 0 1)
    rw [hQ]
    exact Q.holo
  have hFinj:∀i,InjOn (Fchart i) (ball 0 1):=by
    intro i
    obtain ⟨Q,hQ⟩:=G.chart _ (idx_lt hn i).le
    change InjOn (G.H (idx n i)) (ball 0 1)
    rw [hQ]
    exact Q.bijInner.injOn
  have hFzero:∀i,Fchart i 0=w i:=by
    intro i
    obtain ⟨Q,hQ⟩:=G.chart _ (idx_lt hn i).le
    change G.H (idx n i) 0=_
    rw [hQ,Q.base];rfl
  have hFne:∀i j,∀z∈ball (0:ℂ) 1,z≠0→Fchart i z≠w j:=by
    intro i j z hz hz0 he
    exact actual_phase_chart_avoids_marks_except_center hd hc G (idx_lt hn i) z (ball_subset_closedBall hz) hz0
      (by change G.H (idx n i) z=w j at he;rw [he];exact hS ▸ hwMem j)
  have hFinIdx:∀i<n,idx n (i:ℤ)=i:=by
    intro i hi
    have he:(idx n (i:ℤ):ℤ)=(i:ℤ):=by rw [idx_cast hn];exact Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le i) (by exact_mod_cast hi)
    exact_mod_cast he
  have hFdis:∀i<n,∀j<n,i≠j→Disjoint (Fchart (i:ℤ) '' ball 0 1) (Fchart (j:ℤ) '' ball 0 1):=by
    intro i hi j hj hne
    obtain ⟨Q,hQ⟩:=G.chart i hi.le
    obtain ⟨Q',hQ'⟩:=G.chart j hj.le
    change Disjoint (G.H (idx n (i:ℤ)) '' ball 0 1) (G.H (idx n (j:ℤ)) '' ball 0 1)
    rw [hFinIdx i hi,hFinIdx j hj,hQ,hQ',Q.bijInner.image_eq,Q'.bijInner.image_eq]
    refine Set.disjoint_left.2 fun x hx hx'=>?_
    exact center_actual_phase_distinct hd hc hi hj hne
      ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm)
  have hArmShift:∀i a,a≤n→∀s:ℝ,0<s→
      I i a (pt (T i).η (T i).y (T i).τ (ePhase d n i a*s:ℝ))=
      pt (T (i-a)).η (T (i-a)).y (T (i-a)).τ s:=by
    intro i a ha s hs
    let e:=ePhase d n i a
    have he:0<e:=ePhase_pos hd i a
    have hReal:0<(e:ℝ)*s:=by positivity
    have hu:((2*Real.pi*((e:ℝ)*s):ℝ):ℂ)∈H:=by
      change 0≤2*Real.pi*((e:ℝ)*s);positivity
    rw [←(hT i).A_real _ hReal,←(hT (i-a)).A_real _ hs]
    have hh:=hA i a ha ((2*Real.pi*((e:ℝ)*s):ℝ):ℂ) hu
    change I i a ((T i).A ((2*Real.pi*((e:ℝ)*s):ℝ):ℂ))=
      (T (i-a)).A (((2*Real.pi*((e:ℝ)*s):ℝ):ℂ)/(e:ℂ)) at hh
    rw [hh]
    congr 1
    push_cast
    field_simp [Nat.cast_ne_zero.2 he.ne']
  have hLam:∀i,deriv (I i m) 0=(cycleMultiplier d c q m)⁻¹:=by
    intro i
    have hder:=hIder i
    rw [hP0,hv,cycleMultiplier_periodic_shift hq.periodic] at hder
    have hne:cycleMultiplier d c q m≠0:=fun h=>by rw [h,mul_zero] at hder;norm_num at hder
    apply mul_right_cancel₀ hne
    rw [hder,inv_mul_cancel₀ hne]
  let F:Frame C:={
    k:=k,nm:=m,ν:=ν,ν':=ν',ζ:=ξ,S:=S,w:=w,P:=P,F:=Fchart,
    pe:=fun i=>(T i).pe,η:=fun i=>(T i).η,ξ:=fun i=>(T i).ξ,
    y:=fun i=>(T i).y,τ:=fun i=>(T i).τ,I:=I,e:=ePhase d n,t:=t,
    two_le:=hk,nm_pos:=hm,prim:=hξ,inv:=hInv,card_S:=hS_card,
    S_conn:= (S.countable_toSet.isConnected_compl_of_one_lt_rank (by rw [rank_real_complex];norm_num)).isPreconnected,w_mem:=hwMem,w_ne:=hwNe,
    P_univ:=fun i=>hS.symm ▸ hP i,P_per:=hPper,
    pe_chart:=fun i=>hS.symm ▸ (hT i).pe_chart,
    η_norm:=fun i=>(hT i).η_norm,ξ_norm:=fun i=>(hT i).ξ_norm,y_pos:=fun i=>(hT i).y_pos,
    η_per:=fun i=>congrArg CuspTuple.η (hTper i),
    y_per:=fun i=>congrArg CuspTuple.y (hTper i),
    τ_per:=fun i=>congrArg CuspTuple.τ (hTper i),
    cusp_identity:=fun i=>(hT i).cusp_identity,
    τ_diff:=fun i=>(hT i).τ_diff,τ_im:=fun i=>(hT i).τ_im,
    whole_arm:=fun i=>(hT i).whole_arm,
    F_diff:=hFdiff,F_inj:=hFinj,F_zero:=hFzero,F_ne:=hFne,F_dis:=hFdis,
    I_diff:=hId,I_maps:=hIm,I_per:=hIper,I_zero:=hI0,I_id:=hIid,I_comp:=hIcomp,
    e_pos:=ePhase_pos hd,e_mul:=fun i a ha=>ePhase_mul hn i ha,e_n:=ePhase_full hn,
    arm_shift:=hArmShift,der:=fun i=>by rw [hLam];exact hDer,
    der_k:=fun i=>by rw [hLam];exact hDerK,t_eq:=hTe,t_mono:=hTm,t_per:=hTp}
  refine ⟨F,rfl,rfl,rfl,rfl,(fun i=>rfl),hS,?_,G,T,hT,(fun i=>rfl),(fun i=>⟨rfl,rfl,rfl⟩)⟩
  intro i
  change P i 0∈phaseContacts d c n (idx n i)
  rw [hP0]
  change G.H (idx n i) 1∈phaseContacts d c n (idx n i)
  rw [hG _ (idx_lt hn _)]
  exact hContacts _

end GeneralMultibrot.UnboundedActualCenterFrameAssembly
