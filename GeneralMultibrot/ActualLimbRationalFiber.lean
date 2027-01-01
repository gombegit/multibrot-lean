/- Actual closed satellite-limb shrinking gives rational-fiber
rigidity, without assuming MLC or continuity of straightening.
This is the exact topological bridge used at record subsequences. -/
module
public import GeneralMultibrot.ActualSatelliteClosedLimb
public import GeneralMultibrot.UnramifiedRaySwitch
public import GeneralMultibrot.ActualCharacteristicParameterWake
public import GeneralMultibrot.ActualRepellingPairFiniteCutReduction
public import GeneralMultibrot.UnboundedActualL41
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualLimbRationalFiber
open ActualSatelliteClosedLimb ActualRationalFibers
open ActualDynamicalRayOrder ActualDynamicalBoettcher
open ParameterRaysCore ActualParameterSectorSeparation ActualParameterRaySectors
open ActualCharacteristicParameterWake UnramifiedRaySwitch
open RepellingLandingMotion
set_option maxHeartbeats 1700000

lemma periodic_landed_root_of_unity {d:ℕ}(hd:2≤d)
    {E:ExteriorData d}{c u:ℂ}(h:PeriodicLanded E c u):
    ∃ m:ℕ,0<m∧u^m=1:=by
  obtain ⟨hnorm,⟨n,hn,hpow⟩,_⟩:=h
  have hD:1<d^n:=one_lt_pow₀ (by omega) hn.ne'
  have hu:u≠0:=by intro he;rw [he,norm_zero] at hnorm;norm_num at hnorm
  refine ⟨d^n-1,by omega,?_⟩
  have he:=hpow
  rw [show d^n=(d^n-1)+1 by omega,pow_succ] at he
  exact mul_right_cancel₀ hu (he.trans (one_mul u).symm)

theorem actual_rationalFiber_subset_limb {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    {α β:ℝ}{r a c:ℂ}
    (hA:PeriodicLanded E r (phaseAngle α))(hB:PeriodicLanded E r (phaseAngle β))
    (hc:c∈Limb E α β r a)(hcr:c≠r):
    actualRationalFiber E c⊆Limb E α β r a:=by
  let L:=Cut E α β r
  have hEq:L=closedRay E (phaseAngle α) r∪closedRay E (phaseAngle β) r:=by
    unfold L Cut
    rw [completed_parameterRay_eq hd E,completed_parameterRay_eq hd E,strip_zero_phaseAngle,strip_zero_phaseAngle]
  have hLine:CutTopology.Line (multibrotSet d) L r:=by
    rw [hEq]
    exact actual_ray_pair_line hd E hA.1 hB.1 hA.2.2 hB.2.2
  have hcL:c∉L:=by
    intro he
    have hh:c∈multibrotSet d∩L:=⟨hc.1,he⟩
    rw [hLine.2] at hh;exact hcr hh
  have hcW:c∈connectedComponentIn Lᶜ a:=hc.2.resolve_right hcL
  have hRat:L∈actualRationalCuts E c:=
    ⟨phaseAngle α,phaseAngle β,r,periodic_landed_root_of_unity hd hA,periodic_landed_root_of_unity hd hB,
      hA.1,hB.1,hA.2.2,hB.2.2,hEq,hcL⟩
  intro b hb
  have hSide:b∈CutTopology.side L c:=mem_iInter₂.1 hb.2 L hRat
  have he:connectedComponentIn Lᶜ a=connectedComponentIn Lᶜ c:=connectedComponentIn_eq hcW
  refine ⟨hb.1,?_⟩
  change b∈CutTopology.side L a
  unfold CutTopology.side at hSide ⊢
  rwa [he]

theorem actual_rationalFiber_subsingleton_of_shrinking_limbs {d:ℕ}
    (hd:2≤d)(E:ExteriorData d){c:ℂ}
    (h:∀ ε:ℝ,0<ε→∃ (α β:ℝ)(r a:ℂ),
      PeriodicLanded E r (phaseAngle α)∧PeriodicLanded E r (phaseAngle β)∧
      c∈Limb E α β r a∧c≠r∧
      ∀ x∈Limb E α β r a,∀y∈Limb E α β r a,‖x-y‖≤ε):
    (actualRationalFiber E c).Subsingleton:=by
  intro x hx y hy
  by_contra hne
  have hD:0<‖x-y‖:=norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨α,β,r,a,hA,hB,hc,hcr,hDiam⟩:=h (‖x-y‖/2) (half_pos hD)
  have hSub:=actual_rationalFiber_subset_limb hd E hA hB hc hcr
  linarith [hDiam x (hSub hx) y (hSub hy)]

/-- Actual conformal radius at every hyperbolic component center has a
uniform finite bound, by the genuine disk chart into M_d ⊆ D(0,2).
Thus a quantitative O(s_H/q) diameter with q→∞ actually shrinks. -/
theorem actual_component_center_derivative_le_four {d n:ℕ}(hd:2≤d)
    {c:ℂ}(A:HyperbolicMultiplierChart d n c):‖deriv A.ψ 0‖≤4:=by
  have hA:∀ w∈ball (0:ℂ) 1,‖A.ψ w‖≤2:=by
    intro w hw
    exact mem_closedBall_zero_iff.1 (multibrotSet_subset_closedBall hd
      (hyperbolicComponent_closure_subset_multibrot hd c (subset_closure (A.ψ_maps hw))))
  have hMap:MapsTo A.ψ (ball (0:ℂ) 1) (closedBall (A.ψ 0) 4):=by
    intro w hw
    exact mem_closedBall_iff_norm.2 ((norm_sub_le _ _).trans (by linarith [hA w hw,hA 0 (mem_ball_self one_pos)]))
  simpa using Complex.norm_deriv_le_div_of_mapsTo_ball A.ψ_analytic.differentiableOn hMap (by norm_num:0<(1:ℝ))

theorem actual_rationalFiber_subsingleton_of_uniform_record_limb_bounds {d:ℕ}
    (hd:2≤d)(E:ExteriorData d){c:ℂ}{C:ℝ}(hC:0<C)
    (h:∀ q₀:ℕ,∃ (q n:ℕ)(cH:ℂ)(A:HyperbolicMultiplierChart d n cH)(α β:ℝ)(r a:ℂ),
      q₀≤q∧0<q∧PeriodicLanded E r (phaseAngle α)∧PeriodicLanded E r (phaseAngle β)∧
      c∈Limb E α β r a∧c≠r∧
      ∀ x∈Limb E α β r a,∀y∈Limb E α β r a,‖x-y‖≤C*‖deriv A.ψ 0‖/(q:ℝ)):
    (actualRationalFiber E c).Subsingleton:=by
  apply actual_rationalFiber_subsingleton_of_shrinking_limbs hd E
  intro ε hε
  obtain ⟨q₀,hq₀⟩:=exists_nat_gt (4*C/ε)
  obtain ⟨q,n,cH,A,α,β,r,a,hq,hqpos,hA,hB,hc,hcr,hDiam⟩:=h q₀
  have hqR:0<(q:ℝ):=Nat.cast_pos.2 hqpos
  have hBound:C*‖deriv A.ψ 0‖/(q:ℝ)≤ε:=by
    have hb:=actual_component_center_derivative_le_four hd A
    have hqR':4*C/ε<(q:ℝ):=hq₀.trans_le (by exact_mod_cast hq)
    rw [div_lt_iff₀ hε] at hqR'
    rw [div_le_iff₀ hqR]
    nlinarith [mul_le_mul_of_nonneg_left hb hC.le]
  exact ⟨α,β,r,a,hA,hB,hc,hcr,fun x hx y hy=>(hDiam x hx y hy).trans hBound⟩

end GeneralMultibrot.ActualLimbRationalFiber
