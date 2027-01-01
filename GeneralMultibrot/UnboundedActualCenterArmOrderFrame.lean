/-
Complete physical arm ordering of the actual finite-center frame.
Every arm is the genuine simultaneous phase-chart radial access;
its lift is the chosen actual based cusp tuple. The real ordered
angles are supplied by the proved center characteristic rotation.
-/
module
public import GeneralMultibrot.UnboundedActualCenterCuspFamily
public import GeneralMultibrot.UnboundedActualCenterFan
public import GeneralMultibrot.UnboundedActualArmOrder

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterInternalFixedMarks
open GeneralMultibrot.CenterContactClassification GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.UnboundedActualPartialArmShift
open GeneralMultibrot.UnboundedActualCenterCuspFamily GeneralMultibrot.UnboundedActualCenterAreaStep
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedActualCuspEndpoint
open GeneralMultibrot.UnboundedActualCenterFan GeneralMultibrot.UnboundedActualArmOrder GeneralMultibrot.ArcOrder
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
namespace GeneralMultibrot.UnboundedActualCenterArmOrderFrame
set_option maxHeartbeats 2500000

lemma idx_mod_of_dvd {m n:ℕ} (hm:0<m) (hn:0<n) (hdiv:m∣n) (i:ℤ):
    idx n i%m=idx m i:=by
  have h:((idx n i%m:ℕ):ℤ)=(idx m i:ℤ):=by
    rw [Int.natCast_mod,idx_cast hn,idx_cast hm,Int.emod_emod_of_dvd i (Int.natCast_dvd_natCast.2 hdiv)]
  exact_mod_cast h

lemma idx_shift_mul {m:ℕ} (hm:0<m) (i r:ℤ):idx m (i+r*m)=idx m i:=by
  have h:((idx m (i+r*m):ℕ):ℤ)=(idx m i:ℤ):=by
    rw [idx_cast hm,idx_cast hm,Int.add_emod,Int.mul_emod,Int.emod_self,mul_zero,Int.zero_emod,add_zero,Int.emod_emod]
  exact_mod_cast h

/-- The physical and based arm family has the exact required cyclic
order at every old vertex, in the actual integer-index convention. -/
theorem actual_center_cusp_frame_order {d m k ν:ℕ} (hd:2≤d) (hm:0<m) (hk:2≤k)
    {ν':ℤ} (hInv:(k:ℤ)∣(ν:ℤ)*ν'-1)
    {c q:ℂ} (hc:IsCenter d c (k*m)) (hq:ExactPeriodicPoint d c q m)
    (hContacts:∀j,orbitPoint d c q j∈phaseContacts d c (k*m) j)
    (G:MarkedPhaseFamily d (k*m) c)
    (hG:∀j<k*m,G.H j 1=orbitPoint d c q j)
    {P:ℤ→ℂ→ℂ} (hP:∀i,Univ (centerMarks d c)ᶜ (P i))
    (hP0:∀i,P i 0=G.H (idx (k*m) i) 1)
    (hPper:∀i,P (i+m)=P i)
    {T:ℤ→CuspTuple} (hT:∀i,GoodCusp d (k*m) c G (idx (k*m) i) (P i) (T i))
    (hθ:∀ i:ℤ,∃ θ:ℤ→ℝ,StrictMono θ ∧ (∀r,θ (r+k)=θ r+1) ∧
      (∀r,∃ b:ℤ,(d:ℝ)^m*θ r=θ (r+ν)+b) ∧
      (∀r,θ r∈landingAngles d hd c (G.H (idx (k*m) i) 1))):
    ∃ t:ℤ→ℤ→ℝ,(∀i r,(T (i+r*(ν'*m))).η=exp ((t i r:ℂ)*I)) ∧
      (∀i,StrictMono (t i))∧(∀i r,t i (r+k)=t i r+2*Real.pi):=by
  classical
  let n:=k*m
  have hn:0<n:=Nat.mul_pos (by omega) hm
  have hmn:m≤n:=by dsimp [n];nlinarith
  have hmnD:m∣n:=⟨k,by simp [n,mul_comm]⟩
  have hV:∀i:ℤ,G.H (idx n i) 1=orbitPoint d c q (idx m i):=by
    intro i
    rw [hG _ (idx_lt hn i),orbitPoint_mod_period hq.periodic,idx_mod_of_dvd hm hn hmnD]
  have hOneV:∀i j:ℤ,G.H (idx n (i+j*(m:ℤ))) 1=G.H (idx n i) 1:=by
    intro i j
    rw [hV,hV,idx_shift_mul hm]
  have hPsh:∀i j:ℤ,P (i+j*m)=P i:=fun i j=>periodic_int_congr hPper ⟨j,by ring⟩
  have hKne:∀i r:ℤ,idx n (i+r*(ν'*m))≠idx n (i+(r+1)*(ν'*m)):=by
    intro i r
    apply Ne.symm
    apply idx_ne hn
    rw [show i+(r+1)*(ν'*m)-(i+r*(ν'*m))=ν'*(m:ℤ) by ring]
    intro h
    have hmne:(m:ℤ)≠0:=Nat.cast_ne_zero.2 hm.ne'
    have hD:(k:ℤ)∣ν':=by
      apply Int.dvd_of_mul_dvd_mul_right hmne
      simpa [n,Nat.cast_mul] using h
    have h1:(k:ℤ)∣1:=by simpa using dvd_sub (hD.mul_left (ν:ℤ)) hInv
    have hh:=Int.le_of_dvd one_pos h1
    omega
  let u:ℝ→ℂ:=fun s=>exp (-(Real.exp s:ℂ))
  have hu:Continuous u:=by unfold u;fun_prop
  have huN:∀s:ℝ,‖u s‖<1:=by
    intro s
    unfold u
    rw [norm_exp,neg_re,ofReal_re,Real.exp_lt_one_iff]
    exact neg_lt_zero.2 (Real.exp_pos s)
  have huL:Tendsto u atBot (𝓝 1):=by
    have h: Tendsto (fun s:ℝ=>-(Real.exp s:ℂ)) atBot (𝓝 (-(0:ℂ))):=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp Real.tendsto_exp_atBot).neg
    have he:=Complex.continuous_exp.continuousAt.tendsto.comp h
    rw [neg_zero,Complex.exp_zero] at he
    exact he
  have huPow:∀ e:ℕ,0<e→∀s,u (s+Real.log (e:ℝ))=(u s)^e:=by
    intro e he s
    unfold u
    rw [Real.exp_add,Real.exp_log (by exact_mod_cast he:0<(e:ℝ)),←exp_nat_mul]
    congr 1
    push_cast
    ring
  have hOne:∀i:ℤ,∃ t:ℤ→ℝ,StrictMono t∧(∀r,t (r+k)=t r+2*Real.pi)∧
      ∀r,(T (i+r*(ν'*m))).η=exp ((t r:ℂ)*I):=by
    intro i
    let v:=G.H (idx n i) 1
    let a:ℤ→ℝ→ℂ:=fun j s=>G.H (idx n (i+j*m)) (u s)
    have hv:ExactPeriodicPoint d c v m:=by rw [show v=orbitPoint d c q (idx m i) from hV i];exact exact_periodic_shift hq _
    have hvr:1<‖cycleMultiplier d c v m‖:=by
      have hqJ:=actual_phase_contact_frontier hd hc (hContacts (idx n i))
      have hvJ:v∈frontier (filledJuliaSet d c):=by rwa [show v=orbitPoint d c q (idx n i) from hG _ (idx_lt hn i)]
      exact center_periodic_julia_repelling hd hc hvJ hv
    have hμ:cycleMultiplier d c v m≠0:=norm_pos_iff.1 (zero_lt_one.trans hvr)
    have hac:∀j,Continuous (a j):=by
      intro j
      obtain ⟨C,hC⟩:=G.chart _ (idx_lt hn (i+j*m)).le
      have hh:ContinuousOn (G.H (idx n (i+j*m))) (closedBall 0 1):=hC.symm ▸ C.cont
      exact continuousOn_univ.1 (hh.comp hu.continuousOn fun s _=>mem_closedBall_zero_iff.2 (huN s).le)
    have haI:∀j s,a j s∈interior (filledJuliaSet d c):=by
      intro j s
      obtain ⟨C,hC⟩:=G.chart _ (idx_lt hn (i+j*m)).le
      have hmF:a j s∈phaseFatou d c (idx n (i+j*m)):=by
        change G.H (idx n (i+j*m)) (u s)∈_
        rw [hC]
        exact C.bijInner.mapsTo (mem_ball_zero_iff.2 (huN s))
      exact connectedComponentIn_subset _ _ hmF
    have hane:∀j s,a j s≠v:=by
      intro j s he
      have hvJ:v∈frontier (filledJuliaSet d c):=by
        rw [show v=orbitPoint d c q (idx n i) from hG _ (idx_lt hn i)]
        exact actual_phase_contact_frontier hd hc (hContacts (idx n i))
      exact Set.disjoint_left.mp disjoint_interior_frontier (he ▸ haI j s) hvJ
    have hal:∀j,Tendsto (a j) atBot (𝓝 v):=by
      intro j
      obtain ⟨C,hC⟩:=G.chart _ (idx_lt hn (i+j*m)).le
      have hcont:ContinuousOn (G.H (idx n (i+j*m))) (closedBall 0 1):=hC.symm ▸ C.cont
      have hT:Tendsto u atBot (𝓝[closedBall (0:ℂ) 1] 1):=
        tendsto_nhdsWithin_iff.2 ⟨huL,Eventually.of_forall fun s=>mem_closedBall_zero_iff.2 (huN s).le⟩
      have hR: Tendsto (a j) atBot (𝓝 (G.H (idx n (i+j*m)) 1)):=
        (hcont 1 (by simp)).tendsto.comp hT
      rwa [hOneV i j] at hR
    have hap:∀j,a (j+k)=a j:=by
      intro j
      funext s
      unfold a
      rw [show i+(j+(k:ℤ))*m=i+j*m+(n:ℕ) by simp [n];push_cast;ring,idx_period hn]
    have had:∀j,∃ e:ℝ,∀s,orbitPoint d c (a j s) m=a (j+1) (s+e):=by
      intro j
      let e:=partialExponent d n (idx n (i+j*m)) m
      have he:0<e:=by dsimp [e,partialExponent];split_ifs <;> omega
      refine ⟨Real.log (e:ℝ),fun s=>?_⟩
      change (criticalIter d c)^[m] (G.H (idx n (i+j*m)) (u s))=_
      rw [actual_partial_phase_power hd hn G (idx_lt hn _) hmn _ (mem_closedBall_zero_iff.2 (huN s).le)]
      change G.H ((idx n (i+j*m)+m)%n) ((u s)^e)=G.H (idx n (i+(j+1)*m)) (u (s+Real.log e))
      rw [←idx_add_nat hn,show i+j*(m:ℤ)+m=i+(j+1)*m by ring,huPow e he]
    obtain ⟨θ,hθM,hθP,hθR,hθL⟩:=hθ i
    obtain ⟨R,hFan,_⟩:=actual_center_log_fan hd (by omega:0<k) hc.mem_multibrotSet hv.periodic.2 hμ
      hθM hθP hθL hθR hac (fun j s=>interior_subset (haI j s)) hane hal hap had
    let jdx:=fun r:ℤ=>i+r*(ν'*m)
    let l:ℤ→ℝ→ℂ:=fun r s=>(T (jdx r)).A ((Real.exp s:ℝ):ℂ)
    have hsH:∀s:ℝ,((Real.exp s:ℝ):ℂ)∈H:=by intro s;change 0≤Real.exp s;positivity
    have hlC:∀r,Continuous (l r):=fun r=>continuousOn_univ.1 ((hT (jdx r)).A_cont.comp
      (by fun_prop) (fun s _=>hsH s))
    have hlm:∀r s,‖l r s‖<1:=fun r s=>(hT (jdx r)).A_maps _ (hsH s)
    have hlQ:∀r s,P i (l r s)=a (r*ν') s:=by
      intro r s
      have hpEq:P (jdx r)=P i:=by dsimp [jdx];rw [show i+r*(ν'*m)=i+(r*ν')*m by ring,hPsh]
      rw [←hpEq]
      change P (jdx r) ((T (jdx r)).A ((Real.exp s:ℝ):ℂ))=_
      rw [(hT (jdx r)).A_eq _ (hsH s)]
      unfold a jdx u
      congr 2
      ring
    have hl0:∀r,Tendsto (l r) atBot (𝓝 0):=by
      intro r
      have hTo:Tendsto (fun s:ℝ=>((Real.exp s:ℝ):ℂ)) atBot (𝓝 ((0:ℝ):ℂ)):=
        Complex.continuous_ofReal.continuousAt.tendsto.comp Real.tendsto_exp_atBot
      rw [ofReal_zero] at hTo
      have hT0:Tendsto (fun s:ℝ=>((Real.exp s:ℝ):ℂ)) atBot (𝓝[H] (0:ℂ)):=tendsto_nhdsWithin_iff.2
        ⟨hTo,Eventually.of_forall hsH⟩
      have hh:=((hT (jdx r)).A_cont 0 (by simp [H])).tendsto.comp hT0
      rwa [(hT (jdx r)).A_zero] at hh
    have hlη:∀r,Tendsto (l r) atTop (𝓝 (T (jdx r)).η):=by
      intro r
      have hh: Tendsto (fun s:ℝ=>Real.exp s/(2*Real.pi)) atTop atTop :=
        Real.tendsto_exp_atTop.atTop_div_const (by positivity)
      have hEnd:= (actual_cusp_arm_end_limit (η:=(T (jdx r)).η) (hT (jdx r)).y_pos (hT (jdx r)).τ_im).comp hh
      apply hEnd.congr
      intro s
      change pt (T (jdx r)).η (T (jdx r)).y (T (jdx r)).τ (Real.exp s/(2*Real.pi))=_
      rw [←(hT (jdx r)).A_real _ (by positivity)]
      unfold l
      congr 2
      field_simp [Real.pi_ne_zero]
    have hηne:∀r,(T (jdx r)).η≠(T (jdx (r+1))).η:=by
      intro r
      have hBr:ContinuousAt (T (jdx r)).B 0:=((hT (jdx r)).B_diff.continuousOn.continuousAt (ball_mem_nhds _ one_pos))
      have hBs:ContinuousAt (T (jdx (r+1))).B 0:=((hT (jdx (r+1))).B_diff.continuousOn.continuousAt (ball_mem_nhds _ one_pos))
      have hpR:P (jdx r)=P i:=by dsimp [jdx];rw [show i+r*(ν'*m)=i+(r*ν')*m by ring,hPsh]
      have hpS:P (jdx (r+1))=P i:=by dsimp [jdx];rw [show i+(r+1)*(ν'*m)=i+((r+1)*ν')*m by ring,hPsh]
      have hPhysR:= (hT (jdx r)).phys
      have hPhysS:= (hT (jdx (r+1))).phys
      rw [hpR] at hPhysR;rw [hpS] at hPhysS
      apply distinct_actual_cusp_ends (hT (jdx r)).η_norm (hT (jdx (r+1))).η_norm
        (hT (jdx r)).y_pos (hT (jdx (r+1))).y_pos hBr hBs hPhysR hPhysS
      rw [(hT (jdx r)).B_zero,(hT (jdx (r+1))).B_zero]
      intro he
      have hL:(idx n (jdx r))<minimalPeriod (criticalIter d c) 0:=by rw [hc.2];exact idx_lt hn _
      have hR:(idx n (jdx (r+1)))<minimalPeriod (criticalIter d c) 0:=by rw [hc.2];exact idx_lt hn _
      exact hKne i r ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hL hR).1 he)
    have hDis:∀r s t,a (r*ν') s≠a ((r+1)*ν') t:=by
      intro r s t he
      let j:=idx n (i+r*(ν'*m))
      let j':=idx n (i+(r+1)*(ν'*m))
      have hj:j<n:=idx_lt hn _
      have hj':j'<n:=idx_lt hn _
      have hne:j≠j':=hKne i r
      obtain ⟨C,hC⟩:=G.chart j hj.le
      obtain ⟨C',hC'⟩:=G.chart j' hj'.le
      have he':G.H j (u s)=G.H j' (u t):=by
        simpa [a,j,j',mul_assoc] using he
      have hJ:G.H j (u s)∈phaseFatou d c j:=by rw [hC];exact C.bijInner.mapsTo (mem_ball_zero_iff.2 (huN s))
      have hJ':G.H j (u s)∈phaseFatou d c j':=by rw [he',hC'];exact C'.bijInner.mapsTo (mem_ball_zero_iff.2 (huN t))
      have hEq:phaseFatou d c j=phaseFatou d c j':=
        (connectedComponentIn_eq hJ).trans (connectedComponentIn_eq hJ').symm
      exact center_actual_phase_distinct hd hc hj hj' hne hEq
    exact actual_based_arm_ends_order hFan hInv (hP i) (hP0 i) hlC hlm hlQ hl0 hlη
      (fun r=>(hT (jdx r)).η_norm) hηne hDis
  choose t htm htp hte using hOne
  exact ⟨t,hte,htm,htp⟩

end GeneralMultibrot.UnboundedActualCenterArmOrderFrame
