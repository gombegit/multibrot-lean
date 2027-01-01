/-
Actual anchored phase of a moving attracting n-cycle on the genuine
closed hyperbolic component. All boundary phase extensions come
from the finite polynomial relation; no boundary MLC or arbitrary
mark continuation is assumed. A designated neutral boundary phase
fixes the cyclic shift of the continuous attracting branch.
-/
module
public import GeneralMultibrot.HyperbolicBoundaryJordan
public import GeneralMultibrot.UnboundedMovingOrbitTrack
public import GeneralMultibrot.RationalRayLanding
public import GeneralMultibrot.ActualShortestPortraitSector

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.UnboundedMovingOrbitTrack
open GeneralMultibrot.FiniteBoundaryExtension
namespace GeneralMultibrot.ActualClosedAttractingPhaseAnchor
set_option maxHeartbeats 1900000

theorem actual_closed_attracting_phase_anchor {d n:ℕ}(hd:2≤d){a u b:ℂ}
    (ha:a∈attractingPeriodLocus d n)
    (hu:u∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hb:PeriodicPointOfPeriod d u b n)(hμ:‖cycleMultiplier d u b n‖≤1):
    ∃ X:closure (connectedComponentIn (hyperbolicLocus d) a)→ℂ,
      Continuous X∧X ⟨u,hu⟩=b∧
      (∀ c : closure (connectedComponentIn (hyperbolicLocus d) a),PeriodicPointOfPeriod d (c:ℂ) (X c) n)∧
      ∀ c : closure (connectedComponentIn (hyperbolicLocus d) a), (c:ℂ)∈connectedComponentIn (hyperbolicLocus d) a→
        ExactPeriodicPoint d c (X c) n∧‖cycleMultiplier d c (X c) n‖<1:=by
  classical
  let H:=connectedComponentIn (hyperbolicLocus d) a
  let D:=closedBall (0:ℂ) 1
  obtain ⟨A⟩:=hyperbolicComponent_biholomorphic_multiplier_chart hd ha
  obtain ⟨F,hF,hEq,hInj,hImg,hFront,hRel⟩:=A.continuous_injective_closedDisk_extension hd ha
  obtain ⟨Z,hZ,hZ0,hZspec⟩:=actual_initial_attracting_branch hd A
  have hn:0<n:=hb.1
  let Γ: Set (ℂ × ℂ):=(fun w:ℂ=>(w,F w)) '' D
  have hΓ:IsCompact Γ:=(isCompact_closedBall _ _).image_of_continuousOn (continuousOn_id.prodMk hF)
  let Q:Set ((ℂ × ℂ) × ℂ):=(Γ ×ˢ closedBall (0:ℂ) 2)∩
    {v|orbitPoint d v.1.2 v.2 n=v.2}∩
    {v|cycleMultiplier d v.1.2 v.2 n=v.1.1^(d-1)}
  have hQ:IsCompact Q:=by
    have h1:Continuous (fun v:(ℂ × ℂ) × ℂ=>orbitPoint d v.1.2 v.2 n):=
      (continuous_orbitPoint_joint d n).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    have h2:Continuous (fun v:(ℂ × ℂ) × ℂ=>cycleMultiplier d v.1.2 v.2 n):=
      (continuous_cycleMultiplier_joint d n).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact ((hΓ.prod (isCompact_closedBall _ _)).inter_right (isClosed_eq h1 continuous_snd)).inter_right
      (isClosed_eq h2 ((continuous_fst.comp continuous_fst).pow _))
  let R:Set (ℂ × ℂ):=(fun v:(ℂ × ℂ) × ℂ=>(v.1.1,v.2)) '' Q
  have hR:IsClosed R:=(hQ.image ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).isClosed
  have hRp {w z:ℂ}(h:(w,z)∈R):w∈D∧PeriodicPointOfPeriod d (F w) z n∧
      cycleMultiplier d (F w) z n=w^(d-1):=by
    rcases h with ⟨⟨⟨v,c⟩,x⟩,⟨⟨⟨hG,hB⟩,hP⟩,hM⟩,he⟩
    change (v,x)=(w,z) at he
    have hv:v=w:=congrArg Prod.fst he
    have hx:x=z:=congrArg Prod.snd he
    subst v;subst x
    obtain ⟨t,ht,he'⟩:=hG
    have ht':t=w:=congrArg Prod.fst he'
    subst t
    have hc:F w=c:=congrArg Prod.snd he'
    subst c
    exact ⟨ht,⟨hn,hP⟩,hM⟩
  have hZspec' {w:ℂ}(hw:w∈ball (0:ℂ) 1):ExactPeriodicPoint d (F w) (Z w) n∧
      cycleMultiplier d (F w) (Z w) n=w^(d-1):=by
    rw [hEq hw]
    exact hZspec w hw
  have hZB:MapsTo Z (ball 0 1) (closedBall (0:ℂ) 2):=by
    intro w hw
    have hFH:F w∈closure H:=by rw [←hImg];exact ⟨w,ball_subset_closedBall hw,rfl⟩
    exact mem_closedBall_zero_iff.2 (norm_periodicPoint_over_hyperbolicComponent_closure hd hFH (hZspec' hw).1.periodic)
  have hGraph:∀ w∈ball (0:ℂ) 1,(w,Z w)∈R:=by
    intro w hw
    exact ⟨((w,F w),Z w),⟨⟨⟨⟨w,ball_subset_closedBall hw,rfl⟩,hZB hw⟩,(hZspec' hw).1.periodic.2⟩,
      (hZspec' hw).2⟩,rfl⟩
  have hFin:∀ w∈D,{z:ℂ|(w,z)∈R}.Finite:=by
    intro w _
    exact (RationalRayLanding.finite_fixed_iterate hd (F w) hn).subset (fun z hz=>(hRp hz).2.1.2)
  obtain ⟨ZZ,hZZ,hZZEq,_,hZZR⟩:=exists_continuous_closedDisk_extension (isCompact_closedBall _ _)
    hZ.continuousOn hZB hR hGraph hFin
  let g:D→closure H:=fun w=>⟨F w,by rw [←hImg];exact ⟨w,w.2,rfl⟩⟩
  have hg:Continuous g:=hF.restrict.subtype_mk _
  have hgInj:Injective g:=fun w v h=>Subtype.ext (hInj w.2 v.2 (congrArg Subtype.val h))
  have hgSur:Surjective g:=by
    intro t
    have ht:t.val∈F '' D:=by rw [hImg];exact t.2
    obtain ⟨w,hw,he⟩:=ht
    exact ⟨⟨w,hw⟩,Subtype.ext he⟩
  let e0:=Equiv.ofBijective g ⟨hgInj,hgSur⟩
  letI:CompactSpace D:=isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let e:D≃ₜclosure H:=Continuous.homeoOfEquivCompactToT2 (f:=e0) hg
  have he (t:closure H):F (e.symm t)=t:=congrArg Subtype.val (e.apply_symm_apply t)
  let ξ:=e.symm ⟨u,hu⟩
  have hx:F ξ=u:=he ⟨u,hu⟩
  have hξR:=hRp (hZZR ξ ξ.2)
  have hξP:PeriodicPointOfPeriod d u (ZZ ξ) n:=by rw [←hx];exact hξR.2.1
  have hξM:‖cycleMultiplier d u (ZZ ξ) n‖≤1:=by
    rw [←hx,hξR.2.2,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 ξ.2)
  obtain ⟨j,hj⟩:=nonrepelling_periodic_iterates_same_orbit hd hξP hb hξM hμ
  let X:closure H→ℂ:=fun t=>orbitPoint d t (ZZ (e.symm t)) j
  have hX:Continuous X:=(continuous_orbitPoint_joint d j).comp
    (continuous_subtype_val.prodMk (hZZ.restrict.comp e.symm.continuous))
  have hAt (t:closure H):PeriodicPointOfPeriod d t (ZZ (e.symm t)) n:=by
    rw [←he t]
    exact (hRp (hZZR _ (e.symm t).2)).2.1
  have hIn (t:closure H)(ht:(t:ℂ)∈H):((e.symm t:D):ℂ)∈ball 0 1:=by
    let w:=A.χ t
    have hw:w∈ball (0:ℂ) 1:=A.χ_maps ht
    have hFw:F w=t:=(hEq hw).trans (A.right_inverse ht)
    have hwe:w=(e.symm t:ℂ):=hInj (ball_subset_closedBall hw) (e.symm t).2 (hFw.trans (he t).symm)
    rwa [←hwe]
  refine ⟨X,hX,hj,?_,?_⟩
  · intro t
    exact ⟨hn,(show IsPeriodicPt (criticalIter d t) n (ZZ (e.symm t)) from (hAt t).2).apply_iterate j⟩
  · intro t ht
    have hw:=hIn t ht
    have hspec:=hZspec' hw
    have hZeq:ZZ (e.symm t)=Z (e.symm t):=hZZEq hw
    have hh:ExactPeriodicPoint d t (ZZ (e.symm t)) n:=by rw [←he t,hZeq];exact hspec.1
    have hm:cycleMultiplier d t (ZZ (e.symm t)) n=(e.symm t:ℂ)^(d-1):=by
      rw [←he t]
      exact (hRp (hZZR _ (e.symm t).2)).2.2
    change ExactPeriodicPoint d t (orbitPoint d t (ZZ (e.symm t)) j) n∧
      ‖cycleMultiplier d t (orbitPoint d t (ZZ (e.symm t)) j) n‖<1
    refine ⟨ActualShortestPortraitSector.exact_periodic_shift hh j,?_⟩
    rw [cycleMultiplier_periodic_shift hh.periodic,hm,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw) (by omega)
end GeneralMultibrot.ActualClosedAttractingPhaseAnchor
