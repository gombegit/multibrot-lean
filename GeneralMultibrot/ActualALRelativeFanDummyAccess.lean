/- When the actual forbidden periodic vertical lands in another
fine island, its complete trace is disjoint from the critical
enlarged island. A true landed dynamical divider ray at the
original (not rotated) critical bush supplies a harmless auxiliary
physical marked cut in the smaller actual neighborhood avoiding
that original vertical. No assumed generic accessibility. -/
module
public import GeneralMultibrot.ActualALRelativeFanTipAvoid
public import GeneralMultibrot.ActualExactPreimageRayPhase

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualALRelativeFanCensus GeneralMultibrot.ActualALInverseBushExhaustion
open GeneralMultibrot.ActualALRelativeFanTipAvoid GeneralMultibrot.ActualALRelativeFanCertifiedMark
open GeneralMultibrot.ActualExactPreimageRayPhase GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.ActualPeriodicFanIncidence
noncomputable section
namespace GeneralMultibrot.ActualALRelativeFanDummyAccess
set_option maxHeartbeats 2000000

theorem actual_periodic_bush_dummy_marked_access {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p)
    (Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))
    (O:ReturnGeom Lold)(R:ReturnGeom L)(hSub:littleFill L⊆littleFill Lold)
    (hyK:y∈criticalIter d c '' littleFill L)
    {A:ℝ}(ha:A∈landingAngles d hd c y)
    (hPer:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hMin:∀k:ℕ,0<k → (phaseAngle A)^(d^k)=phaseAngle A→p*q≤k):
    let f:=criticalIter d c
    let Q:=fun i:Fin q=>f^[i.val*p] '' littleFill L
    let P:=fun i:Fin q=>f^[i.val*p+1] '' littleFill L
    let a:=f^[p-1] y
    ∃η:ℝ→ℂ,Continuous η∧η 0=a∧η 0∈bush Q∧
      (∀ζ:ℂ,ζ^d=1 → ζ≠1 → η 0≠ζ*a)∧
      (∀t∈Ioc (0:ℝ) 1,f (η t)∉bush P):=by
  dsimp only
  let f:=criticalIter d c
  let Q:=fun i:Fin q=>f^[i.val*p] '' littleFill L
  let P:=fun i:Fin q=>f^[i.val*p+1] '' littleFill L
  let a:=f^[p-1] y
  obtain ⟨ha0,hFa,hA,hY,hQ,hMap,hReg,hCrit,hTouch,hFan,hDis,hFull⟩:=
    actual_relative_critical_flower_inverse_fans hd hq hc hy Lold L O R hSub hyK ha hPer hMin
  obtain ⟨β,hβ,_⟩:=preimage_of_landing_ray_exact_phase hd hc.1 ha hFa
  have hLand:Tendsto (fun t=>physicalStrip hd c (t,β)) (𝓝[>] 0) (𝓝 a):=by
    simp only [physicalStrip_eq_angle_ray]
    exact hβ
  let η:=completedRay hd c β a
  have h0:η 0=a:=by simp[η,completedRay,extendLanding]
  have hQglob:bush Q⊆filledJuliaSet d c:=by
    intro z hz
    obtain ⟨i,w,hw,rfl⟩:=mem_iUnion.1 hz
    exact littleCycle_subset_filled (Nat.mul_pos hy.1 (by omega)) L (mem_littleCycle.2 ⟨i.val*p,
      by rw[Nat.mul_comm p q];exact Nat.mul_lt_mul_of_pos_right i.isLt hy.1,w,hw,rfl⟩)
  have hPglob:bush P⊆filledJuliaSet d c:=by
    intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    obtain ⟨w,hw,he⟩:=(hMap i).2 hi
    have hwG:=hQglob (mem_iUnion.2 ⟨i,hw⟩)
    have hfw:f w∈filledJuliaSet d c:=by
      change w∈f⁻¹' filledJuliaSet d c
      rw[preimage_filledJuliaSet hd]
      exact hwG
    exact he ▸ hfw
  refine ⟨η,completedRay_continuous hd hc.1 hLand,h0,h0.symm ▸ mem_iUnion.2 ⟨⟨0,by omega⟩,hA _⟩,?_ ,?_⟩
  · intro ζ hζ hζ1 he
    rw[h0] at he
    have h:=mul_left_cancel₀ ha0 (show a*1=a*ζ by rw[mul_one,mul_comm a ζ];exact he)
    exact hζ1 h.symm
  · intro t ht he
    have hG:=greenPotential_zero_of_mem_filled hd (hPglob he)
    rw[greenPotential_step d hd,completedRay_green hd hc.1 hLand t ht.1.le] at hG
    exact (mul_pos (by positivity:0<(d:ℝ)) ht.1).ne' hG

end GeneralMultibrot.ActualALRelativeFanDummyAccess
