/- The actual narrow survivor Stage fits in the true characteristic hard
limb by exact root and two-ray uniqueness. This lemma does not assert
ordinary limbs are small; their geometry is only available on Stage.copy. -/
module
public import GeneralMultibrot.ActualSatelliteStageConnected
public import GeneralMultibrot.ActualSatelliteCenterNarrowMembership
public import GeneralMultibrot.ActualNamedSatelliteWakeSeparation
public import GeneralMultibrot.ActualRootDoubleRayUnique
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualSatelliteCenterNarrowMembership GeneralMultibrot.ActualRootDoubleRayUnique
open GeneralMultibrot.ActualSatelliteExactTwo GeneralMultibrot.ActualNamedSatelliteWakeSeparation
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualRepellingColandingLocus GeneralMultibrot.ActualWakeHyperbolicSupport
namespace GeneralMultibrot.ActualSatelliteCopyStage.Stage
set_option maxHeartbeats 2200000
variable {d p q:ℕ}{hd:2≤d}{E:ExteriorData d}{a:ℂ}

/-- The exact satellite root of a Stage is the unique physically named
satellite attachment in the closure of that very child component. -/
theorem root_eq_of_named_satellite (S:Stage hd E a p q)
    (hE:∀c,E.chart c=parameterPhi d hd c){r z:ℂ}
    (hz:ExactPeriodicPoint d r z p)(hPrim:IsPrimitiveRoot (cycleMultiplier d r z p) q)
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) S.center)):
    S.r=r:=by
  have hN:1<p*q:=by
    have hh:q≤p*q:=Nat.le_mul_of_pos_left _ S.xExact.1
    have:=S.q_ge
    omega
  have hPar₀:∃b,PeriodicPointOfPeriod d S.r b (p*q)∧cycleMultiplier d S.r b (p*q)=1:=by
    refine ⟨S.rootPoint,⟨S.pos,(show IsPeriodicPt (criticalIter d S.r) p S.rootPoint from S.rootExact.periodic.2).mul_const q⟩,?_⟩
    rw [cycleMultiplier_multiple S.rootExact.periodic,S.rootPrimitive.pow_eq_one]
  have hPar₁:∃b,PeriodicPointOfPeriod d r b (p*q)∧cycleMultiplier d r b (p*q)=1:=by
    refine ⟨z,⟨S.pos,(show IsPeriodicPt (criticalIter d r) p z from hz.periodic.2).mul_const q⟩,?_⟩
    rw [cycleMultiplier_multiple hz.periodic,hPrim.pow_eq_one]
  obtain ⟨u,v,huv,hu,hv,huP,hvP,_,_,huL,hvL,_⟩:=actual_satellite_exactly_two_parameter_rays hd S.q_ge E hE hz hPrim
  exact actual_two_ray_boundary_unique hd S.pos E hE S.centerExact hN S.rootInCenterClosure hr hPar₀ hPar₁
    ⟨phaseAngle S.A,phaseAngle S.B,phaseAngle_ne_of_strict_turn S.AB S.B1,S.leftRay,S.rightRay⟩
    ⟨u,v,huv,⟨hu,⟨p*q,S.pos,huP⟩,huL⟩,⟨hv,⟨p*q,S.pos,hvP⟩,hvL⟩⟩

/-- At the named physical root, the exact old-cycle multiplier is
independent of the chosen point of the unique neutral periodic orbit. -/
theorem multiplier_eq_of_named_satellite (S:Stage hd E a p q) {r z:ℂ}
    (hRoot:S.r=r)(hz:ExactPeriodicPoint d r z p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier d r z p) q):
    cycleMultiplier d r z p=cycleMultiplier d S.r S.rootPoint p:=by
  subst r
  have hq0:q≠0:=by have:=S.q_ge;omega
  exact nonrepelling_same_period_multiplier_unique hd hz.periodic S.rootExact.periodic
    (Complex.norm_eq_one_of_pow_eq_one hPrim.pow_eq_one hq0).le
    (Complex.norm_eq_one_of_pow_eq_one S.rootPrimitive.pow_eq_one hq0).le

/-- The center identifies the same component of the complement of the
physical two-ray cut. Thus every narrow-survivor point, including the
attachment root, belongs to the actual closed characteristic limb. -/
theorem copy_subset_named_limb (S:Stage hd E a p q)
    (hE:∀c,E.chart c=parameterPhi d hd c){r z:ℂ}
    (hz:ExactPeriodicPoint d r z p)(hPrim:IsPrimitiveRoot (cycleMultiplier d r z p) q)
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) S.center))
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:PeriodicLanded E r (phaseAngle A))(hB:PeriodicLanded E r (phaseAngle B))
    (hInside:S.center∈Wake E A B r (parameterStrip E (1,(A+B)/2))):
    S.copy⊆Limb E A B r (parameterStrip E (1,(A+B)/2)):=by
  have hrEq:=S.root_eq_of_named_satellite hE hz hPrim hr
  have hCut:S.cut=Cut E A B r:=by
    unfold Stage.cut Cut
    rw [hrEq]
    exact actual_satellite_periodic_pair_cut_unique hd S.q_ge E hE hz hPrim S.AB S.B1 hAB hB1
      (hrEq ▸ S.leftRay) (hrEq ▸ S.rightRay) hA hB
  obtain ⟨hCenter,_⟩:=actual_stage_center_mark hd E hE S
  have hPar:S.r∈parabolicReturnParameters d (p*q):=by
    refine ⟨S.rootPoint,⟨S.pos,(show IsPeriodicPt (criticalIter d S.r) p S.rootPoint from S.rootExact.periodic.2).mul_const q⟩,?_⟩
    rw [cycleMultiplier_multiple S.rootExact.periodic,S.rootPrimitive.pow_eq_one]
  have hCenterNe:S.center≠S.r:=by
    intro he
    have hh:S.center∈hyperbolicLocus d:=⟨p*q,0,S.centerExact.periodic,by rw [S.centerExact.multiplier_zero hd,norm_zero];norm_num⟩
    exact (hyperbolic_not_parabolicReturn hd (he ▸ hh)) hPar
  have hCenterWake:S.center∈S.wake:=by
    rcases (S.copy_in_wake_or_root hCenter).2 with h|h
    · exact h
    · exact False.elim (hCenterNe h)
  have hScc:connectedComponentIn S.cutᶜ S.center=S.wake:=(connectedComponentIn_eq hCenterWake).symm
  have hOcc:connectedComponentIn (Cut E A B r)ᶜ S.center=Wake E A B r (parameterStrip E (1,(A+B)/2)):=(connectedComponentIn_eq hInside).symm
  have hWakeEq:S.wake=Wake E A B r (parameterStrip E (1,(A+B)/2)):=by rw [←hScc,hCut,hOcc]
  intro w hw
  have hCopy:=S.copy_in_wake_or_root hw
  rcases hCopy.2 with hW|hR
  · have hW':w∈Wake E A B r (parameterStrip E (1,(A+B)/2)):=by rwa [hWakeEq] at hW
    exact ⟨hCopy.1,Or.inl hW'⟩
  · have he:w=r:=(mem_singleton_iff.1 hR).trans hrEq
    rw [he]
    exact (actual_closed_limb hd E hA.2.2 hB.2.2).2.2.2

end GeneralMultibrot.ActualSatelliteCopyStage.Stage
