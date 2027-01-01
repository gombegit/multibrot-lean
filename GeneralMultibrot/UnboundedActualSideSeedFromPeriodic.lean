/- Actual Lemma 11.2a reduction from periodic-pair near-arm bounds.
The selected logarithmic representative and every genuine ray lift
are preserved; no general MLC assumption is used. -/
module
public import GeneralMultibrot.UnboundedActualSideDensity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.UnboundedActualCapSideSeed GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedActualCenterRayLiftLimit GeneralMultibrot.UnboundedActualSideDensity
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.ActualMovingDepthFamily
namespace GeneralMultibrot.UnboundedActualSideSeedFromPeriodic
set_option maxHeartbeats 1800000

lemma near_arm_sequential_closed {A:ℂ→ℂ} (hAc:ContinuousOn A H) (hAm:∀ y∈H,‖A y‖<1)
    {z:ℂ} (hz:‖z‖<1) {v:ℕ→ℂ} (hv:∀ n,‖v n‖<1)
    (hlim:Tendsto v atTop (𝓝 z)) {ρ:ℝ}
    (hNear:∀ n,∃ t∈Icc (0:ℝ) (Real.log 2),dd (v n) (A t)≤ρ):
    ∃ t∈Icc (0:ℝ) (Real.log 2),dd z (A t)≤ρ:=by
  have hHm:∀ t∈Icc (0:ℝ) (Real.log 2),(t:ℂ)∈H:=fun t ht=>by simpa [H] using ht.1
  have hA:ContinuousOn (fun t:ℝ=>A (t:ℂ)) (Icc 0 (Real.log 2)):=
    hAc.comp continuous_ofReal.continuousOn hHm
  have hdd:ContinuousOn (fun w:ℂ=>dd z w) (ball 0 1):=
    dd_continuousOn.comp (f:=fun w:ℂ=>(z,w)) (continuous_const.prodMk continuous_id).continuousOn
      (fun w hw=>⟨mem_ball1.mpr hz,hw⟩)
  have hC:=hdd.comp hA (fun t ht=>mem_ball1.mpr (hAm _ (hHm t ht)))
  obtain ⟨t,ht,hmin⟩:=isCompact_Icc.exists_isMinOn ⟨0,⟨le_rfl,Real.log_nonneg one_le_two⟩⟩ hC
  have hT:Tendsto (fun n=>dd z (v n)+ρ) atTop (𝓝 (dd z z+ρ)):=
    ((hdd.continuousAt (isOpen_ball.mem_nhds (mem_ball1.mpr hz))).tendsto.comp hlim).add_const _
  rw [dd_self,zero_add] at hT
  refine ⟨t,ht,ge_of_tendsto hT (Eventually.of_forall fun n=>?_ )⟩
  obtain ⟨t',ht',he⟩:=hNear n
  exact (hmin ht').trans ((dd_tri hz (hv n) (hAm _ (hHm _ ht'))).trans (by linarith))

theorem actual_side_seed_of_periodic {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {j:ℕ} (hj:j<p) {Q A:ℂ→ℂ} (hQ:Univ (centerMarks d c)ᶜ Q)
    (hAc:ContinuousOn A H) (hAm:∀ y∈H,‖A y‖<1)
    (hAe:∀ y∈H,Q (A y)=G.H j (exp (-y)))
    {a b τ ρ:ℝ} (hab:a<b) (hb1:b<a+1)
    (ha:a∈landingAngles d hd c (G.H j 1)) (hb:b∈landingAngles d hd c (G.H j 1))
    (hNo:∀ θ∈Ioo a b,θ∉landingAngles d hd c (G.H j 1))
    (hZ:orbitPoint d c 0 j∈connectedComponentIn
      (actualClosedRay hd c a (G.H j 1)∪actualClosedRay hd c b (G.H j 1))ᶜ
      (physicalStrip hd c (1,(a+b)/2)))
    (hPeriodic:∀ α∈Ioo (-(1/2):ℝ) (1/2),∀ θ:ℝ,Pair d p hd c G j α θ→
      ∀ L:ℝ→ℂ,End d hd c Q A α θ L→∀ s:ℝ,τ≤s→
        ∃ t∈Icc (0:ℝ) (Real.log 2),dd (L s) (A t)≤ρ):
    SideSeed d p hd c G j Q A a b τ ρ:=by
  intro r w θ hw hθ hSide
  obtain ⟨α,hα,hαW,u,v,hu,hv,hPair⟩:=actual_side_periodic_density hd hc G hj hab hb1 ha hb hNo hZ hw hθ hSide
  have hLand:θ∈landingAngles d hd c (G.H j (phaseAngle α)):=by rwa [hαW]
  have hAbs:|(angleLog α).im|≤π:=by
    have he:(angleLog α).im=-(2*π*α):=by unfold angleLog;simp [Complex.mul_im,Complex.mul_re]
    rw [he,abs_neg,abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ)),abs_of_nonneg Real.pi_pos.le]
    have hA:|α|≤1/2:=abs_le.2 hα
    nlinarith [mul_le_mul_of_nonneg_left hA Real.pi_pos.le]
  refine ⟨angleLog α,angleLog_re _,hAbs,(exp_angleLog _).trans hαW,?_⟩
  intro L hLC hLL hLE s hs
  let hL:End d hd c Q A α θ L:=⟨hLC,hLL,hLE⟩
  have hExist:∀n:ℕ,∃ ℓ:ℝ→ℂ,End d hd c Q A (u n) (v n) ℓ:=
    fun n=>actual_pair_end hd hc G hQ hAm hAe (hPair n).2.lands
  choose ℓ hℓ using hExist
  have hTL:=actual_lifted_end_limit hd hc G hQ hAc hAm hAe hu hv hLand
    (fun n=>(hPair n).2.lands) hL ℓ hℓ s
  have hM:∀n,‖ℓ n s‖<1:=fun n=>mem_ball1.1 ((hℓ n).lift s).1
  exact near_arm_sequential_closed hAc hAm (mem_ball1.1 (hLE s).1) hM hTL
    (fun n=>hPeriodic (u n) (hPair n).1 (v n) (hPair n).2 (ℓ n) (hℓ n) s hs)

end GeneralMultibrot.UnboundedActualSideSeedFromPeriodic
