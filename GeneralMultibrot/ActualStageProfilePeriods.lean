/- Exact period match between a physical Stage and any genuine NF
profile for its actual center. No choice of a misleading k or p. -/
module
public import GeneralMultibrot.ActualStageOldMarkBundle
public import GeneralMultibrot.ActualSatelliteCenterNarrowMembership
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualStageOldMarkBundle GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualSatelliteCenterNarrowMembership GeneralMultibrot.ActualWakeHyperbolicSupport
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualRepellingColandingLocus GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedCenterIntegerIndex
open GeneralMultibrot.ActualMotionQuasisymmetry GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterContactClassification GeneralMultibrot.CenterContactUniqueness
namespace GeneralMultibrot.ActualStageProfilePeriods
set_option maxHeartbeats 1000000
variable [Deg:CuspDegree]

theorem actual_stage_profile_periods {p k Q:ℕ}(E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {a:ℂ}(S:Stage Deg.hd E a p k){B:ℝ}(P:ActualNFProfile B Q (p*k) S.center):
    P.F.nm=p∧P.F.k=k:=by
  let d:=Deg.d
  have hd:2≤d:=Deg.hd
  have hn:1<P.F.n:=by change 1<P.F.k*P.F.nm;have:=P.F.two_le;have:=P.F.nm_pos;nlinarith
  have hi:idx P.F.n 1=1:=by rw [idx,Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hn)];norm_num
  have hNF:P.F.P 1 0∈phaseContacts d S.center (p*k) 1:=by
    have h:=P.hContact 1
    rwa [hi,P.n_eq] at h
  obtain ⟨hCenter,y,hy,hyA,hyB⟩:=actual_stage_center_mark hd E hE S
  have hPar:S.r∈parabolicReturnParameters d (p*k):=by
    refine ⟨S.rootPoint,⟨S.pos,(show IsPeriodicPt (criticalIter d S.r) p S.rootPoint from S.rootExact.periodic.2).mul_const k⟩,?_⟩
    rw [cycleMultiplier_multiple S.rootExact.periodic,S.rootPrimitive.pow_eq_one]
  have hCenterNe:S.center≠S.r:=by
    intro he
    have hh:S.center∈hyperbolicLocus d:=⟨p*k,0,S.centerExact.periodic,by rw [S.centerExact.multiplier_zero hd,norm_zero];norm_num⟩
    exact (hyperbolic_not_parabolicReturn hd (he ▸ hh)) hPar
  have hCenterWake:S.center∈S.wake:=by
    rcases (S.copy_in_wake_or_root hCenter).2 with h|h
    · exact h
    · exact False.elim (hCenterNe h)
  obtain ⟨w,hw,_,hwA,_,_,_,_,_⟩:=S.mark hE S.centerExact.mem_multibrotSet hCenterWake
  have hY:y=w:=tendsto_nhds_unique hyA hwA
  have hNFy:P.F.P 1 0=y:=actual_center_phase_contacts_subsingleton hd S.centerExact 1 hNF hy
  have hEq:P.F.P 1 0=w:=hNFy.trans hY
  have hPp:ExactPeriodicPoint d S.center w P.F.nm:=hEq ▸ P.hPer 1
  have hNm:P.F.nm=p:=hPp.2.symm.trans hw.2
  have hN:P.F.k*P.F.nm=p*k:=P.n_eq
  rw [hNm] at hN
  have hN':P.F.k*p=k*p:=hN.trans (Nat.mul_comm p k)
  exact ⟨hNm,Nat.eq_of_mul_eq_mul_right S.xExact.1 hN'⟩
end GeneralMultibrot.ActualStageProfilePeriods
