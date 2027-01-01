/- True Section 9 pair lift and deck/return coherence in every degree.
Physical rays and closed internal disk charts are the actual maps.
No univalent or winding hypothesis is added to pair lifting. -/
module
public import GeneralMultibrot.UnboundedActualCapSideSeed
public import GeneralMultibrot.UnboundedActualPartialArmShift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.UnboundedActualCapSideSeed GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedActualPartialArmShift
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedPunctureCharts (lift_eq)
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualMovingDepthFamily GeneralMultibrot.ActualBasedRayTransfer
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRayStripPullback
namespace GeneralMultibrot.UnboundedActualRayPairEnd
set_option maxHeartbeats 2200000

def angleLog (α:ℝ):ℂ:=-(2*(π:ℂ)*(α:ℂ)*I)

lemma angleLog_H (α:ℝ):angleLog α∈H:=by
  unfold angleLog H
  simp [Complex.mul_re,Complex.mul_im]

lemma angleLog_re (α:ℝ):(angleLog α).re=0:=by
  unfold angleLog;simp [Complex.mul_re,Complex.mul_im]

lemma exp_angleLog (α:ℝ):exp (-(angleLog α))=phaseAngle α:=by
  unfold angleLog phaseAngle
  congr 1
  push_cast;ring

lemma angleLog_add (α β:ℝ):angleLog (α+β)=angleLog α+angleLog β:=by unfold angleLog;push_cast;ring

lemma angleLog_nat_mul (m:ℕ) (α:ℝ):angleLog ((m:ℝ)*α)=(m:ℂ)*angleLog α:=by unfold angleLog;push_cast;ring

/-- Physical pair: a periodic nontrivial internal direction, with its
actual co-landing external phase. -/
structure Pair (d n:ℕ) (hd:2≤d) (c:ℂ) (G:MarkedPhaseFamily d n c)
    (j:ℕ) (α θ:ℝ) : Prop where
  nonzero:phaseAngle α≠1
  periodic:∃ q:ℕ,0<q∧(phaseAngle α)^(d^q)=phaseAngle α
  lands:θ∈landingAngles d hd c (G.H j (phaseAngle α))

structure End (d:ℕ) (hd:2≤d) (c:ℂ) (Q A:ℂ→ℂ) (α θ:ℝ) (L:ℝ→ℂ) : Prop where
  cont:Continuous L
  lim:Tendsto L atTop (𝓝 (A (angleLog α)))
  lift:∀ t:ℝ,L t∈ball (0:ℂ) 1∧Q (L t)=dynamicalDepthPoint d hd c θ t

/-- The full ray lift is anchored at the actual chosen logarithmic
internal approach, including the appropriate deck translate. -/
theorem actual_pair_end {d n:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c n)
    (G:MarkedPhaseFamily d n c) {j:ℕ} {Q A:ℂ→ℂ} (hQ:Univ (centerMarks d c)ᶜ Q)
    (hAm:∀ y∈H,‖A y‖<1) (hAe:∀ y∈H,Q (A y)=G.H j (exp (-y))) {α θ:ℝ}
    (hL:θ∈landingAngles d hd c (G.H j (phaseAngle α))):
    ∃ L:ℝ→ℂ,End d hd c Q A α θ L:=by
  have h:=depth_lands hd hL
  rw [←exp_angleLog,←hAe _ (angleLog_H α)] at h
  obtain ⟨L,hcL,hlim,hLe⟩:=actual_ray_lift_at hd hc hQ (hAm _ (angleLog_H α)) θ h
  exact ⟨L,⟨hcL,hlim,hLe⟩⟩

theorem actual_end_unique {d:ℕ} (hd:2≤d) {c:ℂ} {Q A:ℂ→ℂ} {α θ:ℝ}
    (hQ:Univ (centerMarks d c)ᶜ Q) (hAm:∀ y∈H,‖A y‖<1) {L L':ℝ→ℂ}
    (hL:End d hd c Q A α θ L) (hL':End d hd c Q A α θ L'):
    L=L':=by
  obtain ⟨V,hVo,hV,hVi⟩:=hQ.inj_near (hAm _ (angleLog_H α))
  obtain ⟨t,ht,ht'⟩:=((hL.lim.eventually (hVo.mem_nhds hV)).and
    (hL'.lim.eventually (hVo.mem_nhds hV))).exists
  have he:Q (L t)=Q (L' t):=(hL.lift t).2.trans (hL'.lift t).2.symm
  exact funext (fun v=>lift_eq (q:=Q) isPreconnected_univ hL.cont.continuousOn hL'.cont.continuousOn
    (fun s hs=>hQ.inj_near (mem_ball1.mp (hL.lift s).1))
    (fun s hs=>(hL.lift s).2.trans (hL'.lift s).2.symm) (mem_univ t) (hVi ht ht' he) v (mem_univ v))

/-- Actual deck translation around a single phase puncture, obtained
by genuine universal-cover transfer, and matched along the entire
closed half-plane. -/
theorem actual_internal_deck {d n:ℕ} {c:ℂ} (G:MarkedPhaseFamily d n c) {j:ℕ}
    {Q A:ℂ→ℂ} (hQ:Univ (centerMarks d c)ᶜ Q)
    (hAc:ContinuousOn A H) (hAm:∀ y∈H,‖A y‖<1)
    (hAe:∀ y∈H,Q (A y)=G.H j (exp (-y))) (r:ℤ):
    ∃ T:ℂ→ℂ,DifferentiableOn ℂ T (ball 0 1)∧MapsTo T (ball 0 1) (ball 0 1)∧
      (∀ u,‖u‖<1→Q (T u)=Q u)∧
      (∀ u v,‖u‖<1→‖v‖<1→dd (T u) (T v)=dd u v)∧
      ∀ y∈H,T (A y)=A (y+angleLog r):=by
  have hshift:∀ y:ℂ,exp (-(y+angleLog r))=exp (-y):=by
    intro y
    rw [neg_add,exp_add,exp_angleLog]
    have hr:phaseAngle (r:ℝ)=1:=by
      simpa [phaseAngle] using (phaseAngle_add_int 0 r)
    rw [hr,mul_one]
  have hM:MapsTo (fun y:ℂ=>y+angleLog r) H H:=fun y hy=>by
    change 0≤(y+angleLog r).re
    rw [add_re,angleLog_re,add_zero]
    exact hy
  have hAt:Q (A (0+angleLog r))=Q (A 0):=by rw [hAe _ (hM wire_zero),hAe 0 wire_zero,hshift]
  obtain ⟨T,hTd,hTm,hTe,hT0,hTi⟩:=transfer hQ hQ (hAm 0 wire_zero) (hAm _ (hM wire_zero)) hAt
  have hEq:=lift_eq Hconvex.isPreconnected (q:=Q)
    (hTd.continuousOn.comp hAc (fun y hy=>mem_ball1.mpr (hAm y hy)))
    (hAc.comp (by fun_prop) hM)
    (fun y hy=>hQ.inj_near (mem_ball1.mp (hTm (mem_ball1.mpr (hAm y hy)))))
    (fun y hy=>by
      change Q (T (A y))=Q (A (y+angleLog r))
      rw [hTe _ (hAm y hy),hAe _ hy,hAe _ (hM hy),hshift])
    wire_zero hT0
  exact ⟨T,hTd,hTm,hTe,hTi,hEq⟩

/-- Actual finite-return physical ray phase law and the internal
return in the same chart. -/
theorem actual_pair_return {d n:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c n)
    (G:MarkedPhaseFamily d n c) {j:ℕ} (hj:j<n) {α θ:ℝ} (h:Pair d n hd c G j α θ)
    (m:ℕ) {β:ℝ} (r:ℤ) (hβ:(d:ℝ)^m*α=β+r):
    Pair d n hd c G j β ((d:ℝ)^(m*n)*θ):=by
  have hB:phaseAngle β=(phaseAngle α)^(d^m):=by
    rw [←phaseAngle_pow,show ((d^m:ℕ):ℝ)=(d:ℝ)^m by push_cast <;> rfl, hβ,phaseAngle_add_int]
  obtain ⟨q,hq,hqp⟩:=h.periodic
  have hNonzero:phaseAngle β≠1:=by
    intro h0
    rw [hB] at h0
    -- Positive d-periodic orbit and eventual equality to 1 imply 1 already.
    have hqmul:∀ l:ℕ,(phaseAngle α)^(d^(q*l))=phaseAngle α:=by
      intro l;induction l with
      | zero=>simp
      | succ l ih=>rw [Nat.mul_succ,pow_add,pow_mul,ih,hqp]
    have hm:q*(m+1)≥m:=by nlinarith
    have hh:(phaseAngle α)^(d^(q*(m+1)))=1:=by
      rw [show q*(m+1)=m+(q*(m+1)-m) by omega,pow_add,pow_mul,h0,one_pow]
    exact h.nonzero ((hqmul (m+1)).symm.trans hh)
  have hPer:(phaseAngle β)^(d^q)=phaseAngle β:=by
    rw [hB,←pow_mul,mul_comm,pow_mul,hqp]
  refine ⟨hNonzero,⟨q,hq,hPer⟩,?_⟩
  have he:=phase_lands_iterate hd hc.mem_multibrotSet h.lands (m*n)
  change (d:ℝ)^(m*n)*θ∈landingAngles d hd c ((criticalIter d c)^[m*n] (G.H j (phaseAngle α))) at he
  rw [actual_phase_power_return hd hc G hj m (by rw [norm_phaseAngle]),←hB] at he
  exact he

/-- Repeated actual based inverse return, including exact internal
angle and logarithmic depth rescaling. -/
theorem actual_return_iterate {d n:ℕ} (hd:2≤d) {c:ℂ} {Q A R:ℂ→ℂ}
    (hRm:MapsTo R (ball 0 1) (ball 0 1)) (hA:∀ y∈H,‖A y‖<1)
    (hRe:∀ u∈ball (0:ℂ) 1,(criticalIter d c)^[n] (Q (R u))=Q u)
    (hRA:∀ y∈H,R (A y)=A (y/(d:ℂ))) (m:ℕ):
    (∀ u∈ball (0:ℂ) 1,(criticalIter d c)^[(m*n)] (Q (R^[m] u))=Q u)∧
    (∀ y∈H,R^[m] (A y)=A (y/((d^m:ℕ):ℂ))):=by
  have hd0:0<d:=by omega
  have hD:(d:ℂ)≠0:=Nat.cast_ne_zero.2 hd0.ne'
  have hM:∀ (m:ℕ),MapsTo R^[m] (ball (0:ℂ) 1) (ball 0 1):=fun m=>hRm.iterate m
  constructor
  · intro u hu
    induction m with
    | zero=>simp
    | succ m ih=>
      rw [iterate_succ_apply',Nat.succ_mul,iterate_add_apply,hRe _ (hM m hu)]
      exact ih
  · intro y hy
    induction m with
    | zero=>simp
    | succ m ih=>
      have he:y/((d^m:ℕ):ℂ)∈H:=by
        change 0≤(y/((d^m:ℕ):ℂ)).re
        rw [div_natCast_re];exact div_nonneg hy (by positivity)
      rw [iterate_succ_apply',ih,hRA _ he,Nat.pow_succ,Nat.cast_mul,div_div]

lemma local_cover_return_inj {d n:ℕ} (hd:2≤d) {c:ℂ} {Q:ℂ→ℂ}
    (hQ:Univ (centerMarks d c)ᶜ Q) {u:ℂ} (hu:u∈ball (0:ℂ) 1)
    (hAvoid:(criticalIter d c)^[n] (Q u)∉centerMarks d c):
    ∃ V:Set ℂ,IsOpen V∧u∈V∧InjOn (fun w=>(criticalIter d c)^[n] (Q w)) V:=by
  let f:ℂ→ℂ:=fun w=>(criticalIter d c)^[n] (Q w)
  have hf:DifferentiableOn ℂ f (ball 0 1):=
    (GeneralMultibrot.LittleCycleDynamics.iterate_holo d c n).differentiableOn.comp hQ.diff (fun z _=>mem_univ (Q z))
  have hFD:deriv f u≠0:=by
    have h1:HasDerivAt f (deriv ((criticalIter d c)^[n]) (Q u)*deriv Q u) u:=
      ((GeneralMultibrot.LittleCycleDynamics.iterate_holo d c n).differentiableAt.hasDerivAt).comp u
        ((hQ.diff.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt)
    rw [h1.deriv]
    refine mul_ne_zero (GeneralMultibrot.LittleCycleDynamics.iterate_deriv_ne_zero hd c n ?_) (hQ.deriv_ne _ hu)
    rintro ⟨i,hi,h⟩;exact hAvoid ⟨i,h⟩
  have hs:=(hf.analyticAt (isOpen_ball.mem_nhds hu)).hasStrictDerivAt
  obtain ⟨V,hV,hVo,huV⟩:=_root_.eventually_nhds_iff.mp (hs.hasStrictFDerivAt_equiv hFD).eventually_left_inverse
  refine ⟨V,hVo,huV,fun x hx y hy he=>?_⟩
  change f x=f y at he
  rw [←hV x hx,←hV y hy,he]

/-- The lifted external ray of a physical pair is the exact image
under the genuine inverse return of the correctly translated lift of
the iterated pair. The equality holds at all depths, not only near
the actual common landing. -/
theorem actual_pair_end_return {d n:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c n)
    (G:MarkedPhaseFamily d n c) {j:ℕ} (hj:j<n)
    {Q A R:ℂ→ℂ} (hQ:Univ (centerMarks d c)ᶜ Q)
    (hAc:ContinuousOn A H) (hAm:∀ y∈H,‖A y‖<1)
    (hAe:∀ y∈H,Q (A y)=G.H j (exp (-y)))
    (hRd:DifferentiableOn ℂ R (ball 0 1)) (hRm:MapsTo R (ball 0 1) (ball 0 1))
    (hRe:∀ u∈ball (0:ℂ) 1,(criticalIter d c)^[n] (Q (R u))=Q u)
    (hRA:∀ y∈H,R (A y)=A (y/(d:ℂ)))
    {α β θ:ℝ} (m:ℕ) (r:ℤ) (hβ:(d:ℝ)^m*α=β+r)
    {L L':ℝ→ℂ} (hL:End d hd c Q A α θ L)
    (hL':End d hd c Q A β ((d:ℝ)^(m*n)*θ) L'):
    ∃ T:ℂ→ℂ,DifferentiableOn ℂ T (ball 0 1)∧MapsTo T (ball 0 1) (ball 0 1)∧
      (∀ u,‖u‖<1→Q (T u)=Q u)∧
      (∀ u v,‖u‖<1→‖v‖<1→dd (T u) (T v)=dd u v)∧
      (∀ y∈H,T (A y)=A (y+angleLog r))∧
      ∀ s:ℝ,L (s+(m*n:ℕ))=R^[m] (T (L' s)):=by
  obtain ⟨T,hTd,hTm,hTe,hTi,hTA⟩:=actual_internal_deck G hQ hAc hAm hAe r
  obtain ⟨hIt,hArm⟩:=actual_return_iterate hd hRm hAm hRe hRA m
  have hRM:MapsTo R^[m] (ball (0:ℂ) 1) (ball 0 1):=hRm.iterate m
  have hRD:DifferentiableOn ℂ R^[m] (ball (0:ℂ) 1):=hRd.iterate hRm _
  let f:ℂ→ℂ:=fun w=>(criticalIter d c)^[(m*n)] (Q w)
  let K:ℝ→ℂ:=fun s=>R^[m] (T (L' s))
  let J:ℝ→ℂ:=fun s=>L (s+(m*n:ℕ))
  have hKm:∀s,K s∈ball (0:ℂ) 1:=fun s=>hRM (hTm (hL'.lift s).1)
  have hJm:∀s,J s∈ball (0:ℂ) 1:=fun s=>(hL.lift _).1
  have hKc:Continuous K:=continuousOn_univ.mp
    (hRD.continuousOn.comp (hTd.continuousOn.comp hL'.cont.continuousOn (fun s _=>(hL'.lift s).1))
      (fun s _=>hTm (hL'.lift s).1))
  have hJc:Continuous J:=hL.cont.comp (continuous_id.add continuous_const)
  have hE:∀ s:ℝ,f (K s)=f (J s):=by
    intro s
    change (criticalIter d c)^[(m*n)] (Q (R^[m] (T (L' s))))=(criticalIter d c)^[(m*n)] (Q (L (s+(m*n:ℕ))))
    rw [hIt _ (hTm (hL'.lift s).1),hTe _ (mem_ball1.1 (hL'.lift s).1),(hL'.lift s).2,(hL.lift _).2,
      depthPoint_iterate hd (by rw [greenPotential_zero_of_mem hd hc.mem_multibrotSet];positivity) (m*n),add_sub_cancel_right]
  have hFk:∀ s:ℝ,f (K s)∉centerMarks d c:=by
    intro s
    change (criticalIter d c)^[(m*n)] (Q (R^[m] (T (L' s))))∉_
    rw [hIt _ (hTm (hL'.lift s).1)]
    exact hQ.maps (hTm (hL'.lift s).1)
  have hB:angleLog β+angleLog r=(d^m:ℕ)*angleLog α:=by
    rw [←angleLog_add,←hβ]
    simpa only [Nat.cast_pow] using (angleLog_nat_mul (d^m) α)
  have hH:angleLog β+angleLog r∈H:=by rw [←angleLog_add];exact angleLog_H _
  have hK0:R^[m] (T (A (angleLog β)))=A (angleLog α):=by
    rw [hTA _ (angleLog_H β),hArm _ hH,hB,mul_div_cancel_left₀ _ (by exact_mod_cast (pow_ne_zero m (show d≠0 by omega)) : ((d^m:ℕ):ℂ)≠0)]
  have hLim:Tendsto K atTop (𝓝 (A (angleLog α))):=by
    have hTcont:ContinuousAt T (A (angleLog β)):=hTd.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball1.2 (hAm _ (angleLog_H β))))
    have hRcont:ContinuousAt R^[m] (T (A (angleLog β))):=hRD.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (hTm (mem_ball1.mpr (hAm _ (angleLog_H β)))))
    have hh:=hRcont.tendsto.comp (hTcont.tendsto.comp hL'.lim)
    change Tendsto K atTop (𝓝 (R^[m] (T (A (angleLog β))))) at hh
    rwa [hK0] at hh
  have hJlim:Tendsto J atTop (𝓝 (A (angleLog α))):=hL.lim.comp
    (tendsto_atTop_add_const_right _ ((m*n:ℕ):ℝ) tendsto_id)
  have hFavoid:f (A (angleLog α))∉centerMarks d c:=by
    rw [←hK0]
    change (criticalIter d c)^[(m*n)] (Q (R^[m] (T (A (angleLog β)))))∉_
    rw [hIt _ (hTm (mem_ball1.mpr (hAm _ (angleLog_H β))))]
    exact hQ.maps (hTm (mem_ball1.mpr (hAm _ (angleLog_H β))))
  obtain ⟨V,hVo,hV,hVi⟩:=local_cover_return_inj hd hQ (mem_ball1.mpr (hAm _ (angleLog_H α))) hFavoid
  obtain ⟨s,hs,hs'⟩:=((hLim.eventually (hVo.mem_nhds hV)).and (hJlim.eventually (hVo.mem_nhds hV))).exists
  have hAt:K s=J s:=hVi hs hs' (hE s)
  have hEq:=lift_eq (q:=f) isPreconnected_univ hKc.continuousOn hJc.continuousOn
    (fun s _=>local_cover_return_inj hd hQ (hKm s) (hFk s)) (fun s _=>hE s) (mem_univ s) hAt
  exact ⟨T,hTd,hTm,hTe,hTi,hTA,fun s=>(hEq s (mem_univ s)).symm⟩

end GeneralMultibrot.UnboundedActualRayPairEnd
