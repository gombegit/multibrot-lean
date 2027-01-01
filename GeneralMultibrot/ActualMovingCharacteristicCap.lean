/-
Genuine moving positive characteristic cap, including the zero-height
landing, on an arbitrary selected repelling marked parameter set.
No global Julia boundary local connectivity or full parameter MLC.
-/
module
public import GeneralMultibrot.SelectedRepellingRayJoint
public import GeneralMultibrot.ActualMovingFilledHull
public import GeneralMultibrot.ActualRawSectorTarget
public import GeneralMultibrot.ActualDynamicalRayOrder

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex TauCeti
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.DynamicalRays
open GeneralMultibrot.PrimitiveHullInversion GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualOldGateArc GeneralMultibrot.ActualMovingFilledHull
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.SelectedRepellingRayJoint
namespace GeneralMultibrot.ActualMovingCharacteristicCap
set_option maxHeartbeats 1800000

theorem selected_completed_ray_continuous {d n:ℕ}(hd:2≤d)(hn:0<n)
    {T:Set ℂ}(hT:T⊆multibrotSet d){Y:T→ℂ}{A:ℝ}
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)
    (hY:∀c:T,PeriodicPointOfPeriod d c (Y c) n∧1<‖cycleMultiplier d c (Y c) n‖)
    (hA:∀c:T,A∈landingAngles d hd c (Y c)):
    Continuous (fun v:T×ℝ=>completedRay hd v.1 A (Y v.1) v.2):=by
  let φ:=fun p:ℂ × ℂ =>globalPhi d hd p.1 p.2
  let χ:=fun p:ℂ × ℂ =>globalChi d hd p.1 p.2
  have hAllowed:∀c∈T,PhaseAllowed d φ c (phaseAngle A):=by
    intro c hc i hi
    exact hi.1 (hT hc)
  have hLand:∀c∈T,∃y,PeriodicPointOfPeriod d c y n∧1<‖cycleMultiplier d c y n‖∧
      Tendsto (actualPeriodicRay d χ c (phaseAngle A) n) (𝓝[>] 0) (𝓝 y):=by
    intro c hc
    refine ⟨Y ⟨c,hc⟩,(hY ⟨c,hc⟩).1,(hY ⟨c,hc⟩).2,?_⟩
    have h:=hA ⟨c,hc⟩
    change Tendsto (rayPt χ c (phaseAngle A)) (𝓝[>] 0) (𝓝 (Y ⟨c,hc⟩)) at h
    apply h.congr'
    exact Eventually.of_forall fun t=>by rw [actualPeriodicRay,dite_eq_left (hT hc)]
  obtain ⟨Z,R,hR,hZ,hR0,hRpos⟩:=exists_actual_periodic_ray_joint_closed_on hd (globalChart d hd)
    (norm_phaseAngle A) hn hAP hAllowed hLand
  have hEq(c:T):Z c=Y c:=by
    apply tendsto_nhds_unique (hZ c).2.2
    have hh:=hA c
    change Tendsto (rayPt χ c (phaseAngle A)) (𝓝[>] 0) (𝓝 (Y c)) at hh
    exact hh.congr' (Eventually.of_forall fun t=>by rw [actualPeriodicRay,dite_eq_left (hT c.2)])
  -- On nonnegative heights R is the selected true completed ray.
  -- For negative heights the completed ray is its height-zero endpoint.
  have hRneg(v:T×ℝ)(ht:0≤v.2):R v=completedRay hd v.1 A (Y v.1) v.2:=by
    obtain ⟨v,t⟩:=v
    change 0≤t at ht
    rcases eq_or_lt_of_le ht with h|h
    · subst t
      rw [hR0,hEq];simp [completedRay,extendLanding]
    · rw [hRpos _ _ h,actualPeriodicRay,dite_eq_left (hT v.2),completedRay,extendLanding,if_pos h,
        physicalStrip_eq_angle_ray]
  let F: T×ℝ→T×ℝ:=fun v=>(v.1,max 0 v.2)
  have hcF:Continuous F:=continuous_fst.prodMk (continuous_const.max continuous_snd)
  apply (hR.comp hcF).congr
  intro v
  change R (F v)=completedRay hd v.1 A (Y v.1) v.2
  rw [hRneg (F v) (le_max_left _ _)]
  by_cases h:0≤v.2
  · simp [F,max_eq_right h]
  · have he:v.2≤0:=le_of_not_ge h
    simp [F,max_eq_left he,completedRay,extendLanding,not_lt_of_ge he]

theorem physical_cap_joint_continuous {d:ℕ}(hd:2≤d){T:Set ℂ}(hT:T⊆multibrotSet d)
    {H:ℝ}(hH:0<H):Continuous (fun p:T×ℝ=>physicalStrip hd p.1 (H,p.2)):=by
  exact (globalChart d hd).chi_cont.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_stripExp.comp (continuous_const.prodMk continuous_snd)))
    (fun p=>strip_round hd (hT p.1.2) hH)

theorem moving_characteristic_cap_frontier {d n:ℕ}(hd:2≤d)(hn:0<n)
    {T:Set ℂ}(hT:T⊆multibrotSet d){Y:T→ℂ}{A B H:ℝ}
    (hH:0<H)(hAB:A<B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)(hBP:(phaseAngle B)^(d^n)=phaseAngle B)
    (hY:∀c:T,PeriodicPointOfPeriod d c (Y c) n∧1<‖cycleMultiplier d c (Y c) n‖)
    (hA:∀c:T,A∈landingAngles d hd c (Y c))(hB:∀c:T,B∈landingAngles d hd c (Y c))
    (c₀:T):
    let V:=fun c:T=>sectorBelow hd c A B H (Y c)
    IsCompact (frontier (V c₀)) ∧
    (∀c:T,closure (V c)=filledHull (frontier (V c))) ∧
    (∀ε>0,∀ᶠ c in 𝓝 c₀,frontier (V c)⊆thickening ε (frontier (V c₀))):=by
  let V:=fun c:T=>sectorBelow hd c A B H (Y c)
  let J:=fun c:T=>capJordan hd c A B H (Y c)
  have hLA(c:T):Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 (Y c)):=by
    simp only [physicalStrip_eq_angle_ray];exact hA c
  have hLB(c:T):Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 (Y c)):=by
    simp only [physicalStrip_eq_angle_ray];exact hB c
  have hF(c:T):frontier (V c)=J c:=actual_truncated_sector_frontier_eq hd (hT c.2) hH hAB hB1 (hLA c) (hLB c)
  have hJ(c:T):IsJordanCurve (J c):=capJordan_curve hd (hT c.2) hH hAB hB1 (hLA c) (hLB c)
  have hVb(c:T):Bornology.IsBounded (V c):=
    (GeneralMultibrot.ExteriorCovering.isCompact_greenSet hd c (I:=Icc 0 H) isCompact_Icc).isBounded.subset
      (fun z hz=>⟨greenPotential_nonneg d hd c z,hz.2.le⟩)
  have hEq(c:T):closure (V c)=filledHull (frontier (V c)):=by
    rw [hF c]
    exact subset_antisymm (closure_minimal (subset_filledHull_of_frontier_subset (hVb c) (hF c).le)
      ((hJ c).isClosed.isClosed_filledHull))
      (by
        have hVo:IsOpen (V c):=
          (dynamical_ray_pair_two_components hd (hT c.2) hAB hB1 (hLA c) (hLB c)).1.inter
            (isOpen_lt ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const)
        have hsub:filledHull (J c)\J c⊆V c:=by
          -- The whole unique bounded Jordan component is the actual truncated sector.
          have hD:V c⊆filledHull (J c)\J c:=
            fun z hz=>⟨subset_filledHull_of_frontier_subset (hVb c) (hF c).le hz,by
              rw [←hF c];exact fun hh=>hh.2 (hVo.interior_eq.symm ▸ hz)⟩
          let x:=physicalStrip hd c (H/2,(A+B)/2)
          have hx: x∈V c:=by
            obtain ⟨_,_,_,_,hU,_⟩:=dynamical_ray_pair_two_components hd (hT c.2) hAB hB1 (hLA c) (hLB c)
            refine ⟨hU ⟨(H/2,(A+B)/2),⟨half_pos hH,⟨by linarith,by linarith⟩⟩,rfl⟩,?_⟩
            change greenPotential d c x<H
            rw [show greenPotential d c x=H/2 from physicalStrip_green hd (hT c.2) (half_pos hH)]
            exact half_lt_self hH
          have hC:=TauCeti.connectedComponentIn_subset_of_frontier_subset hx (hF c).le
          exact ((hJ c).isJordanDomain_filledHull_sdiff.isConnected.isPreconnected.subset_connectedComponentIn
            (hD hx) (sdiff_subset_compl _ _)).trans hC
        rw [←(hJ c).closure_filledHull_sdiff]
        exact closure_mono hsub)
  refine ⟨(hF c₀).symm ▸ (hJ c₀).isCompact,hEq,?_⟩
  intro ε hε
  have hRA:=selected_completed_ray_continuous hd hn hT hAP hY hA
  have hRB:=selected_completed_ray_continuous hd hn hT hBP hY hB
  have hCap:=physical_cap_joint_continuous hd hT hH
  have hUniform {R:T×ℝ→ℂ}(hR:Continuous R){s:Set ℝ}(hs:IsCompact s):
      ∀ᶠ c in 𝓝 c₀,∀t∈s,dist (R (c,t)) (R (c₀,t))<ε:=by
    apply hs.eventually_forall_of_forall_eventually
    intro t ht
    have hc:Continuous (fun v:T×ℝ=>dist (R v) (R (c₀,v.2))):=
      hR.dist (hR.comp (continuous_const.prodMk continuous_snd))
    exact hc.continuousAt.eventually (Iio_mem_nhds (by simpa using hε))
  filter_upwards [hUniform hRA (isCompact_Icc (a:=0) (b:=H)),hUniform hRB (isCompact_Icc (a:=0) (b:=H)),
    hUniform hCap (isCompact_Icc (a:=A) (b:=B))] with c hRa hRb hC
  intro z hz
  change z∈frontier (V c) at hz
  rw [hF c] at hz
  dsimp only [J] at hz
  rw [capJordan_eq_three_arcs hd c hH hAB] at hz
  change z∈thickening ε (frontier (V c₀))
  rw [hF c₀]
  dsimp only [J]
  rw [capJordan_eq_three_arcs hd c₀ hH hAB,mem_thickening_iff]
  rcases hz with (⟨t,ht,rfl⟩|⟨⟨v,θ⟩,⟨hv,hθ⟩,rfl⟩)|⟨t,ht,rfl⟩
  · exact ⟨_,Or.inl (Or.inl ⟨t,ht,rfl⟩),hRa t ht⟩
  · change v=H at hv;subst v
    exact ⟨_,Or.inl (Or.inr ⟨(H,θ),⟨rfl,hθ⟩,rfl⟩),hC θ hθ⟩
  · exact ⟨_,Or.inr ⟨t,ht,rfl⟩,hRb t ht⟩

end GeneralMultibrot.ActualMovingCharacteristicCap
