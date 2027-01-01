/- Actual no-loss pullback of admissible pairs across noncritical phases. -/
module
public import GeneralMultibrot.UnboundedActualHalfplaneMaps
public import GeneralMultibrot.UnboundedActualPairPartialReturn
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
open GeneralMultibrot.UnboundedActualPairPartialReturn
open GeneralMultibrot.UnboundedActualPairPath GeneralMultibrot.UnboundedActualHalfplaneMaps
open GeneralMultibrot.UnboundedFiniteOrbitArea GeneralMultibrot.UnboundedShortenDiskAdapter GeneralMultibrot.UnboundedShorten
open scoped UpperHalfPlane ENNReal
namespace GeneralMultibrot.SatellitePairToZero
set_option maxHeartbeats 2000000

/-- Exact based lift identity across distinct physical phases. -/
theorem actual_partial_pair_end_return_full {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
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
      (∀ z∈ball (0:ℂ) 1,(criticalIter d c)^[m] (P (R z))=Q z)∧
      (∀ y∈H,R (B y)=A (y/(partialExponent d p j m:ℂ)))∧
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
  exact ⟨R,T,hRd,hRm,hR0,hTd,hTm,hTe,hTi,hTB,hT0,hRe,hRA,fun s=>(hEq s (mem_univ s)).symm⟩


lemma physical_admissible_partial_pull {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {m:ℕ} (hm:m≤p) {z:ℂ}
    (h:PhysicalAdmissible d p c G ((criticalIter d c)^[m] z)):
    PhysicalAdmissible d p c G z:=by
  refine ⟨?_,?_⟩
  · have hG:=greenPotential_iterate d hd c z m
    have hD:(1:ℝ)≤(d:ℝ)^m:=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
    have hN:=greenPotential_nonneg d hd c z
    have h1:=h.1
    rw [hG] at h1
    nlinarith
  · intro i hi b hb he
    have e:=actual_partial_phase_power hd hc.periodic.1 G hi hm b (mem_closedBall_zero_iff.2 hb.le)
    rw [he] at e
    have hd0:partialExponent d p i m≠0:=by rcases partialExponent_eq (d:=d) (p:=p) (j:=i) (m:=m) with h|h <;> omega
    have hbn:‖b^(partialExponent d p i m)‖<1:=by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hb hd0
    have hh:=h.2 _ (Nat.mod_lt _ hc.periodic.1) _ hbn e.symm
    rw [norm_pow] at hh
    rcases partialExponent_eq (d:=d) (p:=p) (j:=i) (m:=m) with hE|hE
    · simpa [hE] using hh
    · rw [hE] at hh
      exact hh.trans (by
        obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
        rw [pow_succ]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hb.le))

/-- No multiplicative loss, no additional return depth: reduction from
any actual phase to the critical phase. The internal angle is unchanged. -/
theorem actual_pair_to_zero {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {j:ℕ} (hj:j<p)
    {P Q A B:ℂ→ℂ} (hP:Univ (centerMarks d c)ᶜ P) (hQ:Univ (centerMarks d c)ᶜ Q)
    (hAc:ContinuousOn A H) (hAm:∀ y∈H,‖A y‖<1)
    (hAe:∀ y∈H,P (A y)=G.H j (exp (-y))) (hA0:A 0=0)
    (hBc:ContinuousOn B H) (hBm:∀ y∈H,‖B y‖<1)
    (hBe:∀ y∈H,Q (B y)=G.H 0 (exp (-y))) (hB0:B 0=0)
    {α θ:ℝ} (hpair:Pair d p hd c G j α θ)
    {L L':ℝ→ℂ} (hL:End d hd c P A α θ L)
    (hL':End d hd c Q B α ((d:ℝ)^(if j=0 then 0 else p-j)*θ) L'):
    Pair d p hd c G 0 α ((d:ℝ)^(if j=0 then 0 else p-j)*θ)∧
      ∀ s K:ℝ,PairLen d p c G Q B α L' (s-(if j=0 then 0 else p-j:ℕ)) K→
        PairLen d p c G P A α L s K:=by
  letI : DynamicsDegree:=⟨d,hd⟩
  set m:ℕ:=if j=0 then 0 else p-j
  have hm:m≤p:=by dsimp [m];split_ifs <;> omega
  have hjm:(j+m)%p=0:=by
    dsimp [m];split_ifs with h
    · simp [h]
    · rw [show j+(p-j)=p by omega,Nat.mod_self]
  have hE:partialExponent d p j m=1:=by
    unfold partialExponent
    split_ifs with h
    · dsimp [m] at h;split_ifs at h <;> omega
    · rfl
  have he:(partialExponent d p j m:ℝ)*α=α+(0:ℤ):=by simp [hE]
  have hBe':∀ y∈H,Q (B y)=G.H ((j+m)%p) (exp (-y)):=by simpa [hjm] using hBe
  have hp:=actual_partial_pair_image hd hc G hj hm hpair he
  rw [hjm] at hp
  refine ⟨hp,?_⟩
  obtain ⟨R,T,hRd,hRm,_,hTd,hTm,_,_,_,hT0,hRe,hRA,hEnd⟩:=
    actual_partial_pair_end_return_full hd hc G hj hm hP hQ hAc hAm hAe hA0 hBc hBm hBe' hB0 0 he hL hL'
  intro s K hK a ha
  obtain ⟨γ,hγ,hAdm⟩:=hK a ha
  have hx:((Real.log 2:ℂ)+angleLog α)∈H:=arm_start_H α _ (Real.log_nonneg (by norm_num))
  have hX:hpLift R (toHp (B ((Real.log 2:ℂ)+angleLog α)))=toHp (A ((Real.log 2:ℂ)+angleLog α)):=by
    unfold hpLift;rw [toHp_ycay _ (hBm _ hx),hRA _ hx,hE,Nat.cast_one,div_one]
  have hY:hpLift R (toHp (L' (s-m)))=toHp (L s):=by
    unfold hpLift
    rw [toHp_ycay _ (mem_ball1.1 (hL'.lift _).1)]
    have hh:=hEnd (s-m)
    rw [hT0 rfl _ (hL'.lift _).1,sub_add_cancel] at hh
    rw [←hh]
  let δ:Path (toHp (A ((Real.log 2:ℂ)+angleLog α))) (toHp (L s)):=
    ⟨⟨hpLift R∘γ,hpLift_cont hRd hRm |>.comp γ.continuous⟩,by change hpLift R (γ 0)=_;rw [γ.source,hX],
      by change hpLift R (γ 1)=_;rw [γ.target,hY]⟩
  refine ⟨δ,?_,?_⟩
  · have hLip:LipschitzWith 1 (hpLift R):=LipschitzWith.of_dist_le_mul (by simpa using hpLift_dist_le hRd hRm)
    have hh:=hLip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ γ univ)
    change eVariationOn (hpLift R∘γ) univ≤ENNReal.ofReal a
    exact (by simpa using hh.trans (by simpa using hγ))
  · intro t
    change PhysicalAdmissible d p c G (P (ycay UpperHalfPlane.I (hpLift R (γ t))))
    rw [hpLift_ycay hRm]
    apply physical_admissible_partial_pull hd hc G hm
    rw [hRe _ (mem_ball1.2 (norm_ycay_lt _ _))]
    exact hAdm t

end GeneralMultibrot.SatellitePairToZero
