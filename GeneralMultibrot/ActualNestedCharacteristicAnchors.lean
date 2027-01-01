/-
Strict nesting of genuine satellite characteristic marks at a common
actual parameter. The unique LOWER PHYSICAL PERIOD point of the
younger phase replaces the degree-two single-fixed-ray argument.
Actual angular intervals and physical parameter cuts are calibrated,
not merely center/wake names.
-/
module
public import GeneralMultibrot.ActualConnectedNarrowAnchor
public import GeneralMultibrot.ActualCharacteristicSectorCore
public import GeneralMultibrot.ActualParameterRaySectors
public import GeneralMultibrot.ParabolicParameterPhaseExact

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualConnectedNarrowAnchor
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ActualSatelliteClosedLimb GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.ParabolicParameterPhaseExact
namespace GeneralMultibrot.ActualNestedCharacteristicAnchors
set_option maxHeartbeats 1800000

theorem actual_crossed_filled_sector_contains_mark {d:ℕ}(hd:2≤d){c y:ℂ}(hc:c∈multibrotSet d)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    {K:Set ℂ}(hK:IsPreconnected K)(hKK:K⊆filledJuliaSet d c)
    (hIn:(K∩gapSector hd c y A B).Nonempty)
    (hOut:(K\gapSector hd c y A B).Nonempty):y∈K:=by
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by
    simp only [physicalStrip_eq_angle_ray];exact hB
  let Q:=actualClosedRay hd c A y∪actualClosedRay hd c B y
  let U:=gapSector hd c y A B
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have hUo:IsOpen U:= (dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL).1
  obtain ⟨z,hzK,hzFr⟩:=hK.inter_frontier_nonempty hIn hOut
  have hzC: z∈U∪Q:=CutTopology.closure_comp hLine.1 (physicalStrip hd c (1,(A+B)/2)) hzFr.1
  have hzQ:z∈Q:=hzC.resolve_left (fun h=>hzFr.2 (hUo.interior_eq.symm ▸ h))
  have hzY:z=y:=mem_singleton_iff.1 (hLine.2 ▸ ⟨hKK hzK,hzQ⟩)
  exact hzY ▸ hzK

theorem actual_inner_landed_mark_short_angles {d:ℕ}(hd:2≤d){c y v:ℂ}(hc:c∈multibrotSet d)
    {A B C D:ℝ}(hAB:A<B)(hShort:B-A<1/2)
    (hCD:C<D)(hShort':D-C<1/2)
    (hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    (hC:C∈landingAngles d hd c v)(hD:D∈landingAngles d hd c v)
    (hv:v∈gapSector hd c y A B):
    ∃k:ℤ,A<C+k∧D+k<B:=by
  have hInner(θ:ℝ)(hθ:θ∈landingAngles d hd c v):∃k:ℤ,θ+k∈Ioo A B:=by
    by_contra! h
    have he:=ray_outside_sector_of_angle_exclusion hd hc hAB (by linarith) hA hB hθ h
    exact Set.disjoint_left.1 he (show v∈actualClosedRay hd c θ v from ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩) hv
  obtain ⟨i,hi⟩:=hInner C hC
  obtain ⟨j,hj⟩:=hInner D hD
  have hdiff:(-1:ℝ)<((j-i:ℤ):ℝ)∧((j-i:ℤ):ℝ)<1:=by
    push_cast
    constructor
    · linarith [hi.1,hi.2,hj.1,hj.2]
    · linarith [hi.1,hi.2,hj.1,hj.2]
  have hE:j=i:=by
    have h1:(-1:ℤ)<j-i:=by exact_mod_cast hdiff.1
    have h2:j-i<1:=by exact_mod_cast hdiff.2
    omega
  exact ⟨i,hi.1,hE ▸ hj.2⟩

theorem actual_nested_characteristic_inner_anchor {d:ℕ}(hd:2≤d){c y v:ℂ}(hc:c∈multibrotSet d)
    {A B C D:ℝ}(hAB:A<B)(hShort:B-A<1/2)
    (hCD:C<D)(hShort':D-C<1/2)
    (hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    (hC:C∈landingAngles d hd c v)(hD:D∈landingAngles d hd c v)
    (hcU:c∈gapSector hd c y A B)(hcV:c∈gapSector hd c v C D)
    {K J:Set ℂ}(hK:IsPreconnected K)(hJ:IsPreconnected J)
    (hKK:K⊆filledJuliaSet d c)(hJJ:J⊆filledJuliaSet d c)
    (hcK:c∈K)(hyK:y∈K)(hcJ:c∈J)(hvJ:v∈J)(hyJ:y∉J):
    (∃k:ℤ,A<C+k∧D+k<B)∧v∈K:=by
  have hvU:v∈gapSector hd c y A B:=by
    by_contra hv
    exact hyJ (actual_crossed_filled_sector_contains_mark hd hc hAB (by linarith) hA hB hJ hJJ
      ⟨c,hcJ,hcU⟩ ⟨v,hvJ,hv⟩)
  obtain ⟨k,hkA,hkB⟩:=actual_inner_landed_mark_short_angles hd hc hAB hShort hCD hShort' hA hB hC hD hvU
  have hEx:∀l:ℤ,A+l∉Ioo C D:=by
    intro l hl
    have hL:(0:ℝ)<((l+k:ℤ):ℝ):=by push_cast;linarith [hl.1,hkA]
    have hR:((l+k:ℤ):ℝ)<1:=by push_cast;linarith [hl.2,hkB,hShort]
    have hL':(0:ℤ)<l+k:=by exact_mod_cast hL
    have hR':l+k<1:=by exact_mod_cast hR
    omega
  have hyV:y∉gapSector hd c v C D:=by
    intro hy
    exact Set.disjoint_left.1 (ray_outside_sector_of_angle_exclusion hd hc hCD (by linarith) hC hD hA hEx)
      (show y∈actualClosedRay hd c A y from ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩) hy
  exact ⟨⟨k,hkA,hkB⟩,actual_crossed_filled_sector_contains_mark hd hc hCD (by linarith) hC hD hK hKK
    ⟨c,hcK,hcV⟩ ⟨y,hyK,hyV⟩⟩

theorem actual_strict_parameter_wake_inner_all {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    {A B C D:ℝ}{r u:ℂ}(hAC:A<C)(hCD:C<D)(hDB:D<B)(hB1:B<A+1)(hru:r≠u)
    (hA:PeriodicLanded E r (phaseAngle A))(hB:PeriodicLanded E r (phaseAngle B))
    (hC:PeriodicLanded E u (phaseAngle C))(hD:PeriodicLanded E u (phaseAngle D)):
    multibrotSet d∩(Wake E C D u (parameterStrip E (1,(C+D)/2))∪{u})
      ⊆ Wake E A B r (parameterStrip E (1,(A+B)/2)):=by
  have hAB:A<B:=hAC.trans (hCD.trans hDB)
  have hD1:D<C+1:=by linarith
  have hAL:Tendsto (fun t=>parameterStrip E (t,A)) (𝓝[>] 0) (𝓝 r):=by
    exact parameterStrip_lands_phase hd E hA.2.2
  have hBL:Tendsto (fun t=>parameterStrip E (t,B)) (𝓝[>] 0) (𝓝 r):=by
    exact parameterStrip_lands_phase hd E hB.2.2
  have hCL:Tendsto (fun t=>parameterStrip E (t,C)) (𝓝[>] 0) (𝓝 u):=by
    exact parameterStrip_lands_phase hd E hC.2.2
  have hDL:Tendsto (fun t=>parameterStrip E (t,D)) (𝓝[>] 0) (𝓝 u):=by
    exact parameterStrip_lands_phase hd E hD.2.2
  let G:=Cut E A B r
  let Q:=Cut E C D u
  let U:=Wake E A B r (parameterStrip E (1,(A+B)/2))
  let V:=Wake E C D u (parameterStrip E (1,(C+D)/2))
  let O:=Wake E D (C+1) u (parameterStrip E (1,(D+C+1)/2))
  have hG:CutTopology.Line (multibrotSet d) G r:=actual_parameter_closed_pair_line hd E hAL hBL
  have hQ:CutTopology.Line (multibrotSet d) Q u:=actual_parameter_closed_pair_line hd E hCL hDL
  have hNested:=actual_nested_parameter_wakes hd E hAC hCD hDB hB1 hAL hBL hCL hDL
  obtain ⟨hVo,hOo,hDis,_,_,hOutside⟩:=parameter_ray_pair_two_components hd E hCD hD1 hCL hDL
  have hrM:r∈multibrotSet d:= (show r∈multibrotSet d∩G from hG.2.symm ▸ mem_singleton r).1
  have hrQ:r∉Q:=fun h=>hru (mem_singleton_iff.1 (hQ.2 ▸ ⟨hrM,h⟩))
  have hrOcl:r∈closure (connectedComponentIn Qᶜ (parameterStrip E (1,(D+C+1)/2))):=by
    apply isClosed_closure.mem_of_tendsto hAL
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply subset_closure
    have h:=hOutside ⟨(t,A+1),⟨ht,⟨by linarith,by linarith⟩⟩,rfl⟩
    have he:=parameterStrip_turn E t A (1:ℤ)
    push_cast at he
    rwa [he] at h
  have hrO:r∈connectedComponentIn Qᶜ (parameterStrip E (1,(D+C+1)/2)):=
    (CutTopology.closure_comp hQ.1 _ hrOcl).resolve_right hrQ
  have hVnot:r∉V:=fun h=>Set.disjoint_left.1 hDis h hrO
  have huQ:u∈Q:=(show u∈multibrotSet d∩Q from hQ.2.symm ▸ mem_singleton u).2
  intro z hz
  have hzSide:z∈CutTopology.side Q (parameterStrip E (1,(C+D)/2)):=by
    rcases hz.2 with h|h
    · exact Or.inl h
    · exact Or.inr ((mem_singleton_iff.1 h).symm ▸ huQ)
  have hzNested:z∈CutTopology.side G (parameterStrip E (1,(A+B)/2)):=hNested hzSide
  rcases hzNested with hzU|hzG
  · exact hzU
  · have hzR:z=r:=mem_singleton_iff.1 (hG.2 ▸ ⟨hz.1,hzG⟩)
    subst z
    exact (hzSide.elim hVnot hrQ).elim

end GeneralMultibrot.ActualNestedCharacteristicAnchors
