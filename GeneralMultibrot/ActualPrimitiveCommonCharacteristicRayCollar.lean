/- The actual common short physical ray interval near a primitive
characteristic representative. Uniformity comes from checked
repelling moving-parameter tail, not from Julia local connectivity. -/
module
public import GeneralMultibrot.RepellingRayContinuation
public import GeneralMultibrot.ActualPrimitivePositiveRayChartJointLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.RepellingRayContinuation
open GeneralMultibrot.ActualLandingPhasePeriod (image_ray_lands)
namespace GeneralMultibrot.ActualPrimitiveCommonCharacteristicRayCollar
set_option maxHeartbeats 1800000

theorem actual_common_central_characteristic_ray_tail {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c:ℕ→ℂ}{c₀ y₀:ℂ}(hc:∀j,c j∈multibrotSet d)(hc₀:c₀∈multibrotSet d)
    (hcl:Tendsto c atTop (𝓝 c₀))
    (hy₀:ExactPeriodicPoint d c₀ y₀ p)(hRep:1<‖cycleMultiplier d c₀ y₀ p‖)
    {A:ℝ}(hA:A∈landingAngles d hd c₀ y₀)(hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    {V:ℕ→Set ℂ}{V₀:Set ℂ}(hV₀:IsOpen V₀)
    (hBase:(criticalIter d c₀)^[p-1] y₀∈V₀)
    {ε:ℝ}(hε:0<ε)
    (hRoom:∀ᶠ j in atTop,ball ((criticalIter d c₀)^[p-1] y₀) ε⊆V j):
    ∃r>0,
      (∀t∈Ioo 0 r,rayPt (fun q=>globalChi d hd q.1 q.2) c₀ ((phaseAngle A)^(d^(p-1))) t∈V₀)∧
      ∀ᶠ j in atTop,∀t∈Ioo 0 r,rayPt (fun q=>globalChi d hd q.1 q.2) (c j) ((phaseAngle A)^(d^(p-1))) t∈V j:=by
  let z₀:ℂ:=(criticalIter d c₀)^[p-1] y₀
  let u:ℂ:=(phaseAngle A)^(d^(p-1))
  have hu:‖u‖=1:=by simp[u,norm_pow,norm_phaseAngle]
  have huP:u^(d^p)=u:=by
    dsimp[u]
    rw[←pow_mul,Nat.mul_comm (d^(p-1)) (d^p),pow_mul,hAP]
  have hzP:PeriodicPointOfPeriod d c₀ z₀ p:=hy₀.periodic.iterate (p-1)
  have hzRep:1<‖cycleMultiplier d c₀ z₀ p‖:=
    (cycleMultiplier_periodic_shift hy₀.periodic (p-1)).symm ▸ hRep
  have hzLand:Tendsto (rayPt (fun q=>globalChi d hd q.1 q.2) c₀ u) (𝓝[>]0) (𝓝 z₀):=
    image_ray_lands hd (globalChart d hd) hc₀ (norm_phaseAngle A) (p-1) hA
  obtain ⟨δ,hδ,hBV⟩:=Metric.mem_nhds_iff.1 (hV₀.mem_nhds hBase)
  let η:=min ε δ
  have hη:0<η:=lt_min hε hδ
  obtain ⟨r,hr,hTail⟩:=periodic_ray_persistent_tail hd (globalChart d hd) hc₀ hu hp huP hzP.2 hzRep hzLand η hη
  refine ⟨r,hr,?_,?_⟩
  · intro t ht
    apply hBV
    have ht':t∈Ioc (greenPotential d c₀ 0) r:=by rw[greenPotential_zero_of_mem hd hc₀];exact ⟨ht.1,ht.2.le⟩
    have h:=hTail.self_of_nhds t ht'
    exact mem_ball.2 (by rw[dist_eq_norm];exact h.trans_le (min_le_right _ _))
  · filter_upwards[hcl.eventually hTail,hRoom] with j hj hRoom'
    intro t ht
    apply hRoom'
    have ht':t∈Ioc (greenPotential d (c j) 0) r:=by rw[greenPotential_zero_of_mem hd (hc j)];exact ⟨ht.1,ht.2.le⟩
    exact mem_ball.2 (by rw[dist_eq_norm];exact (hj t ht').trans_le (min_le_left _ _))

end GeneralMultibrot.ActualPrimitiveCommonCharacteristicRayCollar
