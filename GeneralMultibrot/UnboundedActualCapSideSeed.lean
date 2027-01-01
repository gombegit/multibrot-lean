/- True side seed interface and its complete finite-preimage transfer.
Every selected ray is based at the actual arm's lifted landing, and
arbitrary depth and vertex limits are transported by exact all-degree
spoke charts. This is the all-degree actual analogue of side_near in
source ArmLoop.lean. -/
module
public import GeneralMultibrot.UnboundedActualCapLift
public import GeneralMultibrot.ActualShortestPortraitSector

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedPLYNetLoop (Sh S₀)
open GeneralMultibrot.UnboundedActualBaseLogVariation (exp_S₀)
open GeneralMultibrot.ActualMovingDepthFamily GeneralMultibrot.ActualBasedOneRay
open GeneralMultibrot.ActualBasedRayTransfer GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.UnboundedActualCapLift
namespace GeneralMultibrot.UnboundedActualCapSideSeed
set_option maxHeartbeats 2500000

theorem depth_lands {d:ℕ} (hd:2≤d) {c q:ℂ} {θ:ℝ}
    (hθ:θ∈landingAngles d hd c q):
    Tendsto (dynamicalDepthPoint d hd c θ) atTop (𝓝 q):=by
  have hL:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 q):=by
    simpa only [physicalStrip_eq_angle_ray,landingAngles,Set.mem_ofPred_eq] using hθ
  have hD:Tendsto (fun t:ℝ=>(d:ℝ)^(-t)) atTop (𝓝[>]0):=
    tendsto_nhdsWithin_iff.mpr ⟨depth_height_tendsto hd,Eventually.of_forall (fun t=>by
      change 0<(d:ℝ)^(-t);positivity)⟩
  exact hL.comp hD

theorem actual_ray_lift_at {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    {Q:ℂ→ℂ} (hQ:Univ (centerMarks d c)ᶜ Q) {v:ℂ} (hv:‖v‖<1) (θ:ℝ)
    (hland:Tendsto (dynamicalDepthPoint d hd c θ) atTop (𝓝 (Q v))):
    ∃ L:ℝ→ℂ,Continuous L∧Tendsto L atTop (𝓝 v) ∧
      ∀ t:ℝ,L t∈ball (0:ℂ) 1∧Q (L t)=dynamicalDepthPoint d hd c θ t:=by
  obtain ⟨L,hL,hL0,hLe⟩:=actual_one_ray_lift hd hc (univ_mob hQ hv) θ (by simpa [mob_zero] using hland)
  refine ⟨fun t=>mob v (L t),continuousOn_univ.mp ((differentiableOn_mob hv).continuousOn.comp hL.continuousOn
    (fun t _=>(hLe t).1)),?_,fun t=>⟨mapsTo_mob hv (hLe t).1,(hLe t).2⟩⟩
  have hlim:=((differentiableOn_mob hv).continuousOn.continuousAt (ball_mem_nhds (0:ℂ) one_pos)).tendsto.comp hL0
  convert hlim using 1 <;> simp [mob_zero,Function.comp_def]

/-- The only remaining Section 11.2(a) geometric seed needed for the
finite cap locality theorem: small actual based-ray distance to its
true radial arm at sufficiently deep levels. Both exact angular
preimage types and the chosen logarithmic internal approach are
retained. -/
def SideSeed (d p:ℕ) (hd:2≤d) (c:ℂ) (G:MarkedPhaseFamily d p c) (j:ℕ)
    (Q A:ℂ→ℂ) (a b τ ρ:ℝ):Prop:=
  ∀ (r:ℕ) (w:ℂ) (θ:ℝ),w^(d^r)=1→
    θ∈landingAngles d hd c (G.H j w)→
    ((phaseAngle θ)^(d^(r*p))=phaseAngle a∨(phaseAngle θ)^(d^(r*p))=phaseAngle b)→
    ∃ y:ℂ,y.re=0∧|y.im|≤π∧exp (-y)=w∧
    ∀ L:ℝ→ℂ,Continuous L→Tendsto L atTop (𝓝 (A y))→
    (∀ t:ℝ,L t∈ball (0:ℂ) 1∧Q (L t)=dynamicalDepthPoint d hd c θ t)→
    ∀ s:ℝ,τ≤s→∃ t∈Icc (0:ℝ) (Real.log 2),dd (L s) (A t)≤ρ

lemma near_arm_limit {A:ℂ→ℂ} (hAc:ContinuousOn A H) (hAm:∀ y∈H,‖A y‖<1)
    {v:ℂ} (hv:‖v‖<1) {L:ℝ→ℂ} (hL0:Tendsto L atTop (𝓝 v))
    (hLm:∀ t:ℝ,‖L t‖<1) {τ ρ:ℝ}
    (hseed:∀ s:ℝ,τ≤s→∃ t∈Icc (0:ℝ) (Real.log 2),dd (L s) (A t)≤ρ):
    ∃ t∈Icc (0:ℝ) (Real.log 2),dd v (A t)≤ρ:=by
  have hmH:∀ t∈Icc (0:ℝ) (Real.log 2),(t:ℂ)∈H:=fun t ht=>by simpa [H] using ht.1
  have hAc':ContinuousOn (fun t:ℝ=>A (t:ℂ)) (Icc 0 (Real.log 2)):=
    hAc.comp continuous_ofReal.continuousOn hmH
  have hdd:ContinuousOn (fun w:ℂ=>dd v w) (ball 0 1):=
    dd_continuousOn.comp (f:=fun w:ℂ=>(v,w)) (continuous_const.prodMk continuous_id).continuousOn
    (fun w hw=>⟨mem_ball1.mpr hv,hw⟩)
  have hcc:=hdd.comp hAc' (fun t ht=>mem_ball1.mpr (hAm _ (hmH t ht)))
  obtain ⟨t,ht,hmin⟩:=isCompact_Icc.exists_isMinOn ⟨0,⟨le_rfl,Real.log_nonneg one_le_two⟩⟩ hcc
  have hlim:Tendsto (fun s=>dd v (L s)+ρ) atTop (𝓝 (dd v v+ρ)):=
    ((hdd.continuousAt (isOpen_ball.mem_nhds (mem_ball1.mpr hv))).tendsto.comp hL0).add_const _
  rw [dd_self,zero_add] at hlim
  refine ⟨t,ht,ge_of_tendsto hlim ?_⟩
  filter_upwards [eventually_ge_atTop τ] with s hs
  obtain ⟨t',ht',hnear⟩:=hseed s hs
  exact (hmin ht').trans ((dd_tri hv (hLm s) (hAm _ (hmH t' ht'))).trans (by linarith))

/-- Exact degree-d preimage side ray localization, including its
landing vertex and every sufficiently deep physical ray point. -/
theorem actual_preimage_side_localization {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {j:ℕ} (hj:j<p)
    {Q A:ℂ→ℂ} (hQ:Univ (centerMarks d c)ᶜ Q)
    (hAc:ContinuousOn A H) (hAm:∀ y∈H,‖A y‖<1)
    (hAe:∀ y∈H,Q (A y)=G.H j (exp (-y)))
    {a b τ ρ:ℝ} (hSeed:SideSeed d p hd c G j Q A a b τ ρ)
    (h r:ℕ) {P:ℂ→ℂ} (hP:Univ (((criticalIter d c)^[h*p])⁻¹' centerMarks d c)ᶜ P)
    {ζ:ℂ} (hζ:ζ^(d^(h+r))=1) {θ:ℝ}
    (hθ:θ∈landingAngles d hd c (G.H j ζ))
    (hθSide:(phaseAngle θ)^(d^((h+r)*p))=phaseAngle a∨
      (phaseAngle θ)^(d^((h+r)*p))=phaseAngle b):
    (∃ z∈Sh (d^h),Near P ρ (G.H j ζ) (G.H j z))∧
    ∀ s:ℝ,τ≤s→∃ z∈Sh (d^h),Near P ρ
      (dynamicalDepthPoint d hd c θ (s+(h*p:ℕ))) (G.H j z):=by
  have hM:0<d^h:=by positivity
  have hζN:‖ζ‖=1:=Complex.norm_eq_one_of_pow_eq_one hζ (by positivity)
  let w:=ζ^(d^h)
  have hwN:‖w‖=1:=by dsimp [w];rw [norm_pow,hζN,one_pow]
  have hw0:w≠0:=norm_ne_zero_iff.mp (by rw [hwN];exact one_ne_zero)
  have hwP:w^(d^r)=1:=by dsimp [w];rw [←pow_mul,←pow_add];exact hζ
  let θ':ℝ:=(d:ℝ)^(h*p)*θ
  have hθW:θ'∈landingAngles d hd c (G.H j w):=by
    have hLθ:=phase_lands_iterate hd hc.mem_multibrotSet hθ (h*p)
    change θ'∈landingAngles d hd c ((criticalIter d c)^[h*p] (G.H j ζ)) at hLθ
    rw [actual_phase_power_return hd hc G hj h hζN.le] at hLθ
    exact hLθ
  have hAngle:phaseAngle θ'=phaseAngle θ^(d^(h*p)):=by
    dsimp [θ'];rw [show (d:ℝ)^(h*p)=((d^(h*p):ℕ):ℝ) by push_cast;rfl,phaseAngle_pow]
  have hθ'Side:(phaseAngle θ')^(d^(r*p))=phaseAngle a∨(phaseAngle θ')^(d^(r*p))=phaseAngle b:=by
    rw [hAngle,←pow_mul,←pow_add,←Nat.add_mul];exact hθSide
  obtain ⟨y₀,hyRe,hyIm,hyExp,hSeedChosen⟩:=hSeed r w θ' hwP hθW hθ'Side
  have hyH:y₀∈H:=hyRe.ge
  let ξ:= ζ*exp (y₀/((d^h:ℕ):ℂ))
  have hξ:ξ^(d^h)=1:=by
    change (ζ*exp (y₀/((d^h:ℕ):ℂ)))^(d^h)=1
    have hcast:((d^h:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr hM.ne'
    have heq:((d^h:ℕ):ℂ)*(y₀/((d^h:ℕ):ℂ))=y₀:=by rw [mul_comm,div_mul_cancel₀ _ hcast]
    rw [mul_pow,←exp_nat_mul,heq]
    change w*exp y₀=1
    rw [←hyExp,←exp_add,neg_add_cancel,exp_zero]
  have hξζ:ξ*exp (-y₀/((d^h:ℕ):ℂ))=ζ:=by
    dsimp [ξ];rw [mul_assoc,←exp_add,show y₀/((d^h:ℕ):ℂ)+ -y₀/((d^h:ℕ):ℂ)=0 by ring,exp_zero,mul_one]
  have hθ':θ'∈landingAngles d hd c (G.H j (exp (-y₀))):=by rw [hyExp];exact hθW
  have hLand:=depth_lands hd hθ'
  rw [←hAe y₀ hyH] at hLand
  obtain ⟨L,hLc,hL0,hLe⟩:=actual_ray_lift_at hd hc hQ (hAm y₀ hyH) θ' hLand
  have hNear:=hSeedChosen L hLc hL0 hLe
  refine ⟨?_,?_⟩
  · obtain ⟨t,ht,hn⟩:=near_arm_limit hAc hAm (hAm y₀ hyH) hL0
      (fun t=>mem_ball1.mp (hLe t).1) hNear
    obtain ⟨C,hCc,hCm,hCe,hCiso⟩:=actual_root_spoke_lift hd hc G hj h hQ hAc hAm hAe hP hξ
    have htH:(t:ℂ)∈H:=by simpa [H] using ht.1
    let z:=ξ*exp (-(t:ℂ)/((d^h:ℕ):ℂ))
    have hz:z∈Sh (d^h):=by
      change (ξ*exp (-(t:ℂ)/((d^h:ℕ):ℂ)))^(d^h)∈S₀
      rw [root_spoke_power hM hξ];exact exp_S₀ ht.1 ht.2
    refine ⟨z,hz,C y₀,C t,hCm _ hyH,hCm _ htH,?_,?_,?_⟩
    · rw [hCe y₀ hyH,hξζ]
    · exact hCe _ htH
    · rw [hCiso y₀ hyH _ htH];exact hn
  · intro s hs
    apply actual_deep_side_near hd hc G hj h hQ hAc hAm hAe hP hξ hyH θ
    · rw [hξζ];exact depth_lands hd hθ
    · exact hLc
    · exact hL0
    · exact hLe
    · exact hNear s hs

end GeneralMultibrot.UnboundedActualCapSideSeed
