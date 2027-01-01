/- Actual previous Stage's canonical divider on the full old wake and
inside the genuine parent multiplier disk. Phase-one anchor is the
literal shared contact in the old physical frame. -/
module
public import GeneralMultibrot.ActualSatelliteCopyStage
public import GeneralMultibrot.ActualNonfixedProp107
public import GeneralMultibrot.ActualCanonicalDividerClosedWake
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualWakeHyperbolicSupport
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.DynamicalRays GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ActualRepellingColandingLocus GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedActualCenterFrame
open GeneralMultibrot.UnboundedActualCenterCuspFamily GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterContactClassification
namespace GeneralMultibrot.ActualStageOldMarkBundle
set_option maxHeartbeats 1700000

lemma actual_profile_phase_one_contact [Deg:CuspDegree]{C:ℝ}{Q n:ℕ}{c:ℂ}
    (P:ActualNFProfile C Q n c):P.G.H 1 1∈phaseContacts Deg.d c P.F.n 1:=by
  have hn:1<P.F.n:=by change 1<P.F.k*P.F.nm;have:=P.F.two_le;have:=P.F.nm_pos;nlinarith
  have hi:idx P.F.n 1=1:=by rw [idx,Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hn)];norm_num
  have hP0:P.F.P 1 0=P.G.H 1 1:=by
    have he:=(P.hT 1).A_eq 0 wire_zero
    rw [(P.hT 1).A_zero,neg_zero,exp_zero,hi] at he;exact he
  have h:=P.hContact 1
  rwa [hi,hP0] at h

/-- The actual hyperbolic disk sits inside its true characteristic wake,
as soon as the physical center is known there. -/
theorem actual_stage_parent_disk_mem_wake {d p q:ℕ}(hd:2≤d)(E:ExteriorData d)
    {a:ℂ}(S:Stage hd E a p q)(hc:S.center∈S.wake)
    (A:HyperbolicMultiplierChart d (p*q) S.center):A.ψ '' ball 0 1⊆S.wake:=by
  let H:=connectedComponentIn (hyperbolicLocus d) S.center
  have hPar:S.r∈parabolicReturnParameters d (p*q):=by
    refine ⟨S.rootPoint,⟨S.pos,(show IsPeriodicPt (criticalIter d S.r) p S.rootPoint from S.rootExact.periodic.2).mul_const q⟩,?_⟩
    rw [cycleMultiplier_multiple S.rootExact.periodic,S.rootPrimitive.pow_eq_one]
  have hH:H⊆S.cutᶜ:=by
    intro z hz hCut
    have hzHyp:=connectedComponentIn_subset _ _ hz
    have hzM:=hyperbolicComponent_closure_subset_multibrot hd S.center (subset_closure hz)
    have h:=show z∈multibrotSet d∩S.cut from ⟨hzM,hCut⟩
    rw [S.line.2,mem_singleton_iff] at h
    exact (hyperbolic_not_parabolicReturn hd (h ▸ hzHyp)) hPar
  have hcHyp:S.center∈hyperbolicLocus d:=⟨p*q,0,S.centerExact.periodic,by rw [S.centerExact.multiplier_zero hd,norm_zero];norm_num⟩
  have hHc:S.center∈H:=mem_connectedComponentIn hcHyp
  have hSub:H⊆S.wake:=by
    have hEq:connectedComponentIn S.cutᶜ S.center=S.wake:=(connectedComponentIn_eq hc).symm
    rw [←hEq]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hHc hH
  rintro z ⟨u,hu,rfl⟩
  exact hSub (A.ψ_maps hu)

/-- Genuine canonical older mark on every child parameter and the entire
parent chart interior. The phase-one anchor comes from actual center
landing A; uniqueness of the shared phase contact is used. -/
theorem actual_stage_old_mark_bundle {d p q:ℕ}(hd:2≤d)(E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a:ℂ}(S:Stage hd E a p q){N:Set ℂ}(hN:N⊆S.wake)
    (A:HyperbolicMultiplierChart d (p*q) S.center)(hc:S.center∈S.wake)
    {z y:ℂ}(hz:z∈phaseContacts d S.center (p*q) 1)
    (hy:y∈phaseContacts d S.center (p*q) 1)(hyA:S.A∈landingAngles d hd S.center y):
    ∃ W:ℂ→ℂ,AnalyticOnNhd ℂ W S.wake∧
      ContinuousOn W (N∪A.ψ '' ball 0 1)∧W S.center=z∧
      (∀x∈N∪A.ψ '' ball 0 1,ExactPeriodicPoint d x (W x) p)∧
      (∀x∈N∪A.ψ '' ball 0 1,1<‖cycleMultiplier d x (W x) p‖)∧
      ∀x∈N∩multibrotSet d,S.A∈landingAngles d hd x (W x):=by
  obtain ⟨W,hWa,hW,_⟩:=S.canonical hE
  have hH:=actual_stage_parent_disk_mem_wake hd E S hc A
  have hSub:N∪A.ψ '' ball 0 1⊆S.wake:=union_subset hN hH
  have hContact:(phaseContacts d S.center (p*q) 0).Nonempty:=by
    obtain ⟨u,hu,he⟩:=(phase_contacts_step_bijective hd S.centerExact 0).surjOn hz
    exact ⟨u,hu⟩
  obtain ⟨u,g,hu,hgn,hgd,hRep,hQ,_⟩:=actual_center_contact_classification hd S.centerExact hContact
  have hz':z=orbitPoint d S.center u 1:=by rwa [hQ 1,mem_singleton_iff] at hz
  have hy':y=orbitPoint d S.center u 1:=by rwa [hQ 1,mem_singleton_iff] at hy
  have hDyn (x:ℂ)(hx:x∈S.wake)(hxM:x∈multibrotSet d):S.A∈landingAngles d hd x (W x):=by
    have h:=(hW x hx).2.2
    rw [show actualPeriodicRay d (fun v=>globalChi d hd v.1 v.2) x (phaseAngle S.A) (p*q)=
      DynamicalRays.rayPt (fun v=>globalChi d hd v.1 v.2) x (phaseAngle S.A) from by funext t;rw [actualPeriodicRay,dite_eq_left hxM]] at h
    exact h
  have hCenter:W S.center=z:=(tendsto_nhds_unique (hDyn _ hc S.centerExact.mem_multibrotSet) hyA).trans (hy'.trans hz'.symm)
  refine ⟨W,hWa,hWa.continuousOn.mono hSub,hCenter,(fun x hx=>(hW x (hSub hx)).1),?_,?_⟩
  · intro x hx
    have hR:=(hW x (hSub hx)).2.1
    rw [cycleMultiplier_multiple (hW x (hSub hx)).1.periodic,norm_pow] at hR
    by_contra! h
    exact (not_lt_of_ge (pow_le_one₀ (norm_nonneg _) h)) hR
  · exact fun x hx=>hDyn x (hN hx.1) hx.2
end GeneralMultibrot.ActualStageOldMarkBundle
