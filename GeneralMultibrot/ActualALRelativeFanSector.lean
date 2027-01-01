/-
Private general-degree Multibrot AL6.3. Locate every actual
attached inverse fan on its genuine ray-pair side from the actual
critical-value characteristic gap, not from abstract fan labels.
The complementary target gap is zero-free and all noncritical
petals occupy that side. Their rotated punctures are preconnected
and accumulate at their own actual tip, so lie entirely in the
exact inverse sector. The critical point provides a true sample
of periodic material on the opposite side.
-/
module
public import GeneralMultibrot.ActualALRotatedFanTipNoncut
public import GeneralMultibrot.ActualInverseFanSectorIncidence
public import GeneralMultibrot.ActualFixedSectorComplements
public import GeneralMultibrot.ActualRegularAttachmentSides

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualRelativeMarkedChildGeometry
open GeneralMultibrot.ActualALRelativeFanCensus GeneralMultibrot.ActualALRotatedFanTipNoncut
open GeneralMultibrot.ActualPeriodicFanIncidence GeneralMultibrot.ActualSatelliteTwoSidedChild
open GeneralMultibrot.ActualSharedChildGapMark GeneralMultibrot.ActualArbitraryChildPhaseNoncut
open GeneralMultibrot.ActualInverseSectorEveryVertex GeneralMultibrot.ActualInverseFanSectorIncidence
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.ActualRegularAttachmentSides
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPositivePhaseAttachment GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualOrbitPortraitUnlink
noncomputable section
namespace GeneralMultibrot.ActualALRelativeFanSector
set_option maxHeartbeats 2600000

/-- The actual critical-value characteristic sector contains the
critical-value periodic petal and none of the punctured others. -/
theorem actual_relative_other_petals_in_complement {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p)
    (Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))
    (O:ReturnGeom Lold)(R:ReturnGeom L)(hSub:littleFill L⊆littleFill Lold)
    (hyK:y∈criticalIter d c '' littleFill L)
    {A B:ℝ}(hGap₀:NextGap (landingAngles d hd c y) A B)(hB1:B<A+1)
    (hPer:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hMin:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k)
    (hcS:c∈inside hd c y A B):
    let f:=criticalIter d c
    let P:=fun i:Fin q=>f^[i.val*p+1] '' littleFill L
    let i₀:Fin q:=⟨0,by omega⟩
    P i₀\{y}⊆inside hd c y A B∧
      (∀i≠i₀,P i\{y}⊆outside hd c y A B):=by
  let f:=criticalIter d c
  let P:=fun i:Fin q=>f^[i.val*p+1] '' littleFill L
  let i₀:Fin q:=⟨0,by omega⟩
  have hp:0<p:=hy.1
  let r:Fin p:=⟨0,hp⟩
  have hGeo:=actual_relative_marked_children_geometry hd hq r.isLt hc hy Lold L
    O.Ueq O.Vconn O.Vbounded O.zero R.Ueq R.Vconn R.Vbounded R.Vfull R.skip R.zero
    hSub hyK hGap₀.1 hPer hMin
  obtain ⟨a,b,hGap,hInj,hCov,hSide⟩:=hGeo.2.1
  have hyc:y≠c:=by
    intro he
    have hyK:y∈cut hd c y A B:=Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
    exact (show y∉cut hd c y A B from connectedComponentIn_subset _ _ (Eq.mp (congrArg (fun z:ℂ=>z∈inside hd c y A B) he.symm) hcS)) hyK
  have hcP:c∈P i₀:=by
    have h0:f 0=c:=criticalIter_zero (by omega) c
    simpa [P,i₀,←h0] using mem_image_of_mem f R.zero
  have hcSide:c∈inside hd c y (a i₀) (b i₀):=by
    exact by
      have h:=hSide i₀ (by simpa [P,r] using (show c∈P i₀\{y} from ⟨hcP,hyc.symm⟩))
      simpa[r] using h
  have hG₀:NextGap (landingAngles d hd c y) (a i₀) (b i₀):=by simpa[r] using (hGap i₀).1
  have hEq:=actual_shared_adjacent_gap_sectors_equal hd hc.1 hGap₀ hB1 hG₀ (hGap i₀).2 ⟨c,hcS,hcSide⟩
  have hPhase:=actual_shared_adjacent_gap_marks_equal hd hc.1 hGap₀ hB1 hG₀ (hGap i₀).2 ⟨c,hcS,hcSide⟩
  refine ⟨?_,?_⟩
  · intro z hz
    rw [hEq]
    exact hSide i₀ hz
  · intro i hi z hz
    have hGi:NextGap (landingAngles d hd c y) (a i) (b i):=by simpa[r] using (hGap i).1
    have hOther:=other_adjacent_gap_in_opposite_side hd hc.1 hGap₀ hB1 hGi (hGap i).2
      (fun he=>hi (hInj (he.symm.trans hPhase.1)))
    apply hOther
    exact hSide i hz

/-- Actual full additional attached fan occupies the lifted
complementary ray sector at its exact tip. The opposite side
contains 0, which is literal old periodic material. -/
theorem actual_relative_extra_fan_inverse_sector {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p)
    (Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))
    (O:ReturnGeom Lold)(R:ReturnGeom L)(hSub:littleFill L⊆littleFill Lold)
    (hyK:y∈criticalIter d c '' littleFill L)
    {A B:ℝ}(hGap₀:NextGap (landingAngles d hd c y) A B)(hB1:B<A+1)
    (hPer:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hMin:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k)
    (hcS:c∈inside hd c y A B)
    {ζ:ℂ}(hζ:ζ^d=1)(h1:ζ≠1):
    let f:=criticalIter d c
    let Q:=fun i:Fin q=>f^[i.val*p] '' littleFill L
    let a:=f^[p-1] y
    let i₀:Fin q:=⟨0,by omega⟩
    let x:=ζ*a
    ∃α β:ℝ,α<β∧β<α+1∧α∈landingAngles d hd c x∧β∈landingAngles d hd c x∧
      extraFan Q i₀ ζ\{x}⊆inside hd c x α β∧
      (0:ℂ)∈bush Q\{x}∧(0:ℂ)∈outside hd c x α β:=by
  let f:=criticalIter d c
  let Q:=fun i:Fin q=>f^[i.val*p] '' littleFill L
  let P:=fun i:Fin q=>f^[i.val*p+1] '' littleFill L
  let a:=f^[p-1] y
  let i₀:Fin q:=⟨0,by omega⟩
  let x:=ζ*a
  have hp:0<p:=hy.1
  have hpq:0<p*q:=Nat.mul_pos hp (by omega)
  have hζ0:ζ≠0:=by intro he;rw [he,zero_pow (by omega:d≠0)] at hζ;exact zero_ne_one hζ
  obtain ⟨ha0,hFa,hA,hY,hGeo,hMap,hReg,hCrit,hTouch,hFan,hDis,hFull⟩:=
    actual_relative_critical_flower_inverse_fans hd hq hc hy Lold L O R hSub hyK hGap₀.1 hPer hMin
  have hPopp:= (actual_relative_other_petals_in_complement hd hq hc hy Lold L O R hSub hyK hGap₀ hB1 hPer hMin hcS).2
  have hyc:y≠c:=by
    intro he
    have hyRay:y∈cut hd c y A B:=Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
    exact (show y∉cut hd c y A B from connectedComponentIn_subset _ _ (Eq.mp (congrArg (fun z:ℂ=>z∈inside hd c y A B) he.symm) hcS)) hyRay
  have hxF:f x=y:=(rotation_maps hζ).trans hFa
  have hx0:x≠0:=mul_ne_zero hζ0 ha0
  let S:=inside hd c y B (A+1)
  have hA1:A+1∈landingAngles d hd c y:=by simpa using landingAngles_add_int hGap₀.1 (1:ℤ)
  have hS: S=outside hd c y A B:=opposite_sector_eq hd c y A B
  have hcNo:c∉S:=by
    rw [hS]
    have haL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by
      simp only [physicalStrip_eq_angle_ray];exact hGap₀.1
    have hbL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by
      simp only [physicalStrip_eq_angle_ray];exact hGap₀.2.1
    exact fun hz=>disjoint_left.1
      (dynamical_ray_pair_two_components hd hc.1 hGap₀.2.2.1 hB1 haL hbL).2.2.1 hcS hz
  obtain ⟨j,g,hgc,hInv,hα,hβ,hU,hBij⟩:=
    actual_inverse_sector_every_vertex hd hc.1 hB1 (by linarith[hGap₀.2.2.1])
      hGap₀.2.1 hA1 hyc hxF hcNo
  let α:ℝ:=(B+(j:ℝ))/d
  let β:ℝ:=((A+1)+(j:ℝ))/d
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hAB:α<β:=(div_lt_div_iff_of_pos_right hdR).2 (by linarith)
  have hB':β<α+1:=by
    have hD:(2:ℝ)≤d:=by exact_mod_cast hd
    have hDiff:(A+1-B)/(d:ℝ)<1:=(div_lt_iff₀ hdR).2 (by linarith[hGap₀.2.2.1])
    have he:β-α=(A+1-B)/(d:ℝ):=by dsimp[α,β];ring
    linarith
  let U:=inside hd c x α β
  have hUmap:MapsTo f U S:=hBij.mapsTo
  let A₀:ℝ:=(d:ℝ)^(p-1)*A
  have hA₀:A₀∈landingAngles d hd c a:=actual_shifted_angle_lands hd hc.1 hGap₀.1
  have hyRep:=hc.2.1 _ _ hy.periodic
  have hP₀:=(actual_orbit_angle_exact_period hd hc.1 hy
    (norm_ne_zero_iff.1 ((zero_lt_one.trans hyRep).ne')) hpq hGap₀.1 hPer hMin (p-1) hA₀).1
  have hQpun(i:Fin q):IsPreconnected (Q i\{a}):=
    (actual_arbitrary_little_phase_noncut (i:=i.val*p) hd hpq
      (by rw [Nat.mul_comm p q];exact Nat.mul_lt_mul_of_pos_right i.isLt hp) hc.1 L
      R.Ueq R.Vconn R.Vbounded R.Vfull R.skip R.zero (hA i) hA₀ hP₀).2.2.2
  have hFin:extraFan Q i₀ ζ\{x}⊆U:=by
    intro z hz
    obtain ⟨i,hi,w,hw,rfl⟩:=mem_iUnion₂.1 hz.1
    let D:=rotate ζ (Q i\{a})
    have hN:w≠a:=fun he=>hz.2 (by rw [he];rfl)
    have hZD:ζ*w∈D:=⟨w,⟨hw,hN⟩,rfl⟩
    have hDc:IsPreconnected D:=(hQpun i).image _ (continuous_const.mul continuous_id).continuousOn
    have hNear:a∈closure (Q i\{a}):=
      closure_puncture_of_connected_nontrivial (hGeo i).2.1 (hA i) ⟨w,hw,hN⟩
    have hCl:x∈closure D:=mem_closure_image (continuous_const.mul continuous_id).continuousAt hNear
    have hDm:D⊆f⁻¹'S:=by
      rintro u ⟨v,hv,rfl⟩
      change criticalIter d c (ζ*v)∈S
      rw [rotation_maps hζ,hS]
      exact hPopp i hi ⟨(hMap i).1 hv.1,fun he=>hv.2 ((hReg i hi).1 hv.1 (hA i) ((mem_singleton_iff.1 he).trans hFa.symm))⟩
    exact connected_lift_in_inverse_sector hd hc.1 hB1 (by linarith[hGap₀.2.2.1])
      hGap₀.2.1 hA1 hyc hxF hcNo hgc hInv hα hβ hU D hDc hCl hDm hZD
  have h0K:(0:ℂ)∈bush Q:=mem_iUnion.2 ⟨i₀,by simpa [Q,i₀] using R.zero⟩
  have h0Not:(0:ℂ)∉U:=by
    intro hz
    apply hcNo
    have h:=hUmap hz
    change criticalIter d c 0∈S at h
    rwa [criticalIter_zero (by omega:0<d) c] at h
  have h0glob:(0:ℂ)∈filledJuliaSet d c:=
    littleCycle_subset_filled hpq L (mem_littleCycle.2 ⟨0,hpq,0,R.zero,rfl⟩)
  have hαL:Tendsto (fun t=>physicalStrip hd c (t,α)) (𝓝[>] 0) (𝓝 x):=by
    simp only [physicalStrip_eq_angle_ray];exact hα
  have hβL:Tendsto (fun t=>physicalStrip hd c (t,β)) (𝓝[>] 0) (𝓝 x):=by
    simp only [physicalStrip_eq_angle_ray];exact hβ
  have hLine:=actual_closed_pair_line hd hc.1 hαL hβL
  have h0G:(0:ℂ)∉cut hd c x α β:=by
    intro hz
    have hh:(0:ℂ)∈filledJuliaSet d c∩cut hd c x α β:=⟨h0glob,hz⟩
    change (0:ℂ)∈filledJuliaSet d c∩(actualClosedRay hd c α x∪actualClosedRay hd c β x) at hh
    rw [hLine.2] at hh
    exact hx0 ((mem_singleton_iff.1 hh).symm)
  have hSides:=dynamical_ray_pair_two_components hd hc.1 hAB hB' hαL hβL
  have h0Both:(0:ℂ)∈U∪outside hd c x α β:=hSides.2.2.2.1.symm ▸ h0G
  exact ⟨α,β,hAB,hB',hα,hβ,hFin,⟨h0K,fun he=>hx0 ((mem_singleton_iff.1 he).symm)⟩,
    h0Both.resolve_left h0Not⟩

end GeneralMultibrot.ActualALRelativeFanSector
