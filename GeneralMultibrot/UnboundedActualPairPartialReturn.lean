/- Exact actual partial-return pair image and lifted ray identity.
The noncritical child-phase traversal preserves internal angle and
basepoint; every possible degree-d crossing is tracked. -/
module
public import GeneralMultibrot.UnboundedActualPeriodicAngle
public import GeneralMultibrot.UnboundedActualPartialArmShift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualRayPairEnd GeneralMultibrot.UnboundedActualPeriodicAngle
open GeneralMultibrot.UnboundedActualPartialArmShift GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedPunctureCharts
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.ActualMovingDepthFamily
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.UnboundedActualPairPartialReturn
set_option maxHeartbeats 2000000

lemma partialExponent_eq {d p j m:ℕ}:partialExponent d p j m=1∨partialExponent d p j m=d:=by
  unfold partialExponent
  split_ifs <;> simp

lemma partial_image_per {d p j m:ℕ} (hd:2≤d) {α β:ℝ} (h:Per d α)
    {r:ℤ} (he:(partialExponent d p j m:ℝ)*α=β+r):Per d β:=by
  have hB:phaseAngle β=(phaseAngle α)^(partialExponent d p j m):=by
    rw [←phaseAngle_pow,he,phaseAngle_add_int]
  rcases partialExponent_eq (d:=d) (p:=p) (j:=j) (m:=m) with hE|hE
  · rw [hE,pow_one] at hB
    obtain ⟨h0,q,hq,hqp⟩:=h
    exact ⟨hB ▸ h0,q,hq,by rw [hB,hqp]⟩
  · rw [hE] at hB
    obtain ⟨h0,q,hq,hqp⟩:=h
    have hd0:0<d:=by omega
    have hB0:phaseAngle β≠1:=by
      intro he
      rw [hB] at he
      have hh:(phaseAngle α)^(d^q)=1:=by
        obtain ⟨q',rfl⟩:=Nat.exists_eq_succ_of_ne_zero hq.ne'
        rw [pow_succ,mul_comm,pow_mul,he,one_pow]
      exact h0 (hqp.symm.trans hh)
    exact ⟨hB0,q,hq,by rw [hB,←pow_mul,mul_comm,pow_mul,hqp]⟩

lemma actual_partial_pair_image {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {j m:ℕ} (hj:j<p) (hm:m≤p)
    {α β θ:ℝ} (h:Pair d p hd c G j α θ) {r:ℤ}
    (he:(partialExponent d p j m:ℝ)*α=β+r):
    Pair d p hd c G ((j+m)%p) β ((d:ℝ)^m*θ):=by
  obtain ⟨hne,hper⟩:=partial_image_per hd (p:=p) (j:=j) (m:=m) ⟨h.nonzero,h.periodic⟩ he
  have hB:phaseAngle β=(phaseAngle α)^(partialExponent d p j m):=by
    rw [←phaseAngle_pow,he,phaseAngle_add_int]
  refine ⟨hne,hper,?_⟩
  have hL:=phase_lands_iterate hd hc.mem_multibrotSet h.lands m
  change (d:ℝ)^m*θ∈landingAngles d hd c ((criticalIter d c)^[m] (G.H j (phaseAngle α))) at hL
  rwa [actual_partial_phase_power hd hc.1 G hj hm _ (mem_closedBall_zero_iff.2 (norm_phaseAngle _).le),←hB] at hL

/-- Exact based lift identity across distinct physical phases. -/
theorem actual_partial_pair_end_return {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {j m:ℕ} (hj:j<p) (hm:m≤p)
    {P Q A B:ℂ→ℂ} (hP:Univ (centerMarks d c)ᶜ P) (hQ:Univ (centerMarks d c)ᶜ Q)
    (hAc:ContinuousOn A H) (hAm:∀ y∈H,‖A y‖<1)
    (hAe:∀ y∈H,P (A y)=G.H j (exp (-y))) (hA0:A 0=0)
    (hBc:ContinuousOn B H) (hBm:∀ y∈H,‖B y‖<1)
    (hBe:∀ y∈H,Q (B y)=G.H ((j+m)%p) (exp (-y))) (hB0:B 0=0)
    {α β θ:ℝ} (r:ℤ) (he:(partialExponent d p j m:ℝ)*α=β+r)
    {L L':ℝ→ℂ} (hL:End d hd c P A α θ L) (hL':End d hd c Q B β ((d:ℝ)^m*θ) L'):
    ∃ R T:ℂ→ℂ,DifferentiableOn ℂ R (ball 0 1)∧MapsTo R (ball 0 1) (ball 0 1)∧R 0=0∧
      DifferentiableOn ℂ T (ball 0 1)∧MapsTo T (ball 0 1) (ball 0 1)∧
      (∀ u,‖u‖<1→Q (T u)=Q u)∧
      (∀ u v,‖u‖<1→‖v‖<1→dd (T u) (T v)=dd u v)∧
      (∀ y∈H,T (B y)=B (y+angleLog r))∧
      (r=0→∀ u∈ball (0:ℂ) 1,T u=u)∧
      ∀ s:ℝ,L (s+m)=R (T (L' s)):=by
  have hP0:P 0=G.H j 1:=by have h:=hAe 0 wire_zero;simpa [hA0] using h
  have hQ0:Q 0=G.H ((j+m)%p) 1:=by have h:=hBe 0 wire_zero;simpa [hB0] using h
  obtain ⟨R,hRd,hRm,hR0,hRe,hRA,_⟩:=actual_partial_arm_inverse_shift hd hc G hj hm
    hP hQ hP0 hQ0 hAc hAm hAe hA0 hBc hBm hBe hB0
  obtain ⟨T,hTd,hTm,hTe,hTi,hTB⟩:=actual_internal_deck G hQ hBc hBm hBe r
  have hT0:r=0→∀u∈ball (0:ℂ) 1,T u=u:=by
    intro hr
    have hh:T 0=0:=by
      have hh:=hTB 0 wire_zero
      rw [hB0] at hh
      simpa [hr,angleLog,hB0] using hh
    exact lift_eq (convex_ball (0:ℂ) 1).isPreconnected (q:=Q) hTd.continuousOn continuousOn_id
      (fun u hu=>hQ.inj_near (mem_ball1.1 (hTm hu))) (fun u hu=>hTe _ (mem_ball1.1 hu))
      (mem_ball_self one_pos) hh
  let f:ℂ→ℂ:=fun z=>(criticalIter d c)^[m] (P z)
  let K:ℝ→ℂ:=fun s=>R (T (L' s))
  let J:ℝ→ℂ:=fun s=>L (s+m)
  have hKm:∀s,K s∈ball (0:ℂ) 1:=fun s=>hRm (hTm (hL'.lift s).1)
  have hJm:∀s,J s∈ball (0:ℂ) 1:=fun s=>(hL.lift _).1
  have hKc:Continuous K:=continuousOn_univ.mp
    (hRd.continuousOn.comp (hTd.continuousOn.comp hL'.cont.continuousOn (fun s _=>(hL'.lift s).1))
      (fun s _=>hTm (hL'.lift s).1))
  have hJc:Continuous J:=hL.cont.comp (continuous_id.add continuous_const)
  have hE:∀ s:ℝ,f (K s)=f (J s):=by
    intro s
    change (criticalIter d c)^[m] (P (R (T (L' s))))=(criticalIter d c)^[m] (P (L (s+m)))
    rw [hRe _ (hTm (hL'.lift s).1),hTe _ (mem_ball1.1 (hL'.lift s).1),(hL'.lift s).2,(hL.lift _).2,
      depthPoint_iterate hd (by rw [greenPotential_zero_of_mem hd hc.mem_multibrotSet];positivity) m,add_sub_cancel_right]
  have hFk:∀ s:ℝ,f (K s)∉centerMarks d c:=by
    intro s
    change (criticalIter d c)^[m] (P (R (T (L' s))))∉_
    rw [hRe _ (hTm (hL'.lift s).1)]
    exact hQ.maps (hTm (hL'.lift s).1)
  let e:=partialExponent d p j m
  have he0:e≠0:=by
    rcases partialExponent_eq (d:=d) (p:=p) (j:=j) (m:=m) with h|h <;> change partialExponent d p j m≠0 <;> rw [h] <;> omega
  have hBArg:angleLog β+angleLog r=(e:ℂ)*angleLog α:=by
    rw [←angleLog_add,←he]
    exact angleLog_nat_mul e α
  have hH:angleLog β+angleLog r∈H:=by rw [←angleLog_add];exact angleLog_H _
  have hK0:R (T (B (angleLog β)))=A (angleLog α):=by
    rw [hTB _ (angleLog_H β),hRA _ hH,hBArg,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr he0)]
  have hLim:Tendsto K atTop (𝓝 (A (angleLog α))):=by
    have hTcont:ContinuousAt T (B (angleLog β)):=hTd.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball1.2 (hBm _ (angleLog_H β))))
    have hRcont:ContinuousAt R (T (B (angleLog β))):=hRd.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (hTm (mem_ball1.mpr (hBm _ (angleLog_H β)))))
    have hh:=hRcont.tendsto.comp (hTcont.tendsto.comp hL'.lim)
    change Tendsto K atTop (𝓝 (R (T (B (angleLog β))))) at hh
    rwa [hK0] at hh
  have hJlim:Tendsto J atTop (𝓝 (A (angleLog α))):=hL.lim.comp
    (tendsto_atTop_add_const_right _ (m:ℝ) tendsto_id)
  have hFavoid:f (A (angleLog α))∉centerMarks d c:=by
    rw [←hK0]
    change (criticalIter d c)^[m] (P (R (T (B (angleLog β)))))∉_
    rw [hRe _ (hTm (mem_ball1.mpr (hBm _ (angleLog_H β))))]
    exact hQ.maps (hTm (mem_ball1.mpr (hBm _ (angleLog_H β))))
  obtain ⟨V,hVo,hV,hVi⟩:=local_cover_return_inj hd hP (mem_ball1.mpr (hAm _ (angleLog_H α))) hFavoid
  obtain ⟨s,hs,hs'⟩:=((hLim.eventually (hVo.mem_nhds hV)).and (hJlim.eventually (hVo.mem_nhds hV))).exists
  have hAt:K s=J s:=hVi hs hs' (hE s)
  have hEq:=lift_eq (q:=f) isPreconnected_univ hKc.continuousOn hJc.continuousOn
    (fun s _=>local_cover_return_inj hd hP (hKm s) (hFk s)) (fun s _=>hE s) (mem_univ s) hAt
  exact ⟨R,T,hRd,hRm,hR0,hTd,hTm,hTe,hTi,hTB,hT0,fun s=>(hEq s (mem_univ s)).symm⟩

end GeneralMultibrot.UnboundedActualPairPartialReturn
