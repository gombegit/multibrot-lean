/- A noncut point of an actual invariant little filled set admits a
physical fixed-return ray, and at a genuine primitive extension every
fixed-return point has full absolute period. Neither assertion follows
by just treating the little set as a globally filled Julia set. -/
module
public import GeneralMultibrot.ActualAKLSPairedContactFansRepelling
public import GeneralMultibrot.ActualPrimitivePrincipalCensus
public import GeneralMultibrot.ActualSatelliteTwoSidedChild
public import GeneralMultibrot.ActualBetaNoncut

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.RepellingAccessibility
open GeneralMultibrot.ActualSatelliteTwoSidedChild GeneralMultibrot.ActualBetaNoncut
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualPrimitiveLiftTrackedReturn GeneralMultibrot.ActualRelativeChildAllPhasesNoncut GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualHybridPhaseEquivariance GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualAKLSPrimitiveBetaCore
set_option maxHeartbeats 4000000

/-- A noncut invariant compact little set cannot have a locally
rotating multiple-ray contact: the actual two-sided material theorem
would place its punctured connected set in two complementary components. -/
theorem actual_physical_fixed_return_access_of_noncut {d n:ℕ}(hd:2≤d)
    {a x:ℂ}(ha:a∈RepellingInfinite d)
    (hp:ExactPeriodicPoint d a x n)
    {K:Set ℂ}(hKG:K⊆filledJuliaSet d a)(hMap:MapsTo ((criticalIter d a)^[n]) K K)
    (hK:IsPreconnected K)(hx:x∈K)(hNC:IsPreconnected (K\{x}))(hNE:(K\{x}).Nonempty):
    (markedPhases d n 1 hd a x).Nonempty:=by
  classical
  have hRep:=ha.2.1 x n hp.periodic
  obtain ⟨u,hu,⟨m,hm,hmP⟩,hU⟩:=repelling_periodic_ray_accessible hd hp.1 (globalChart d hd)
    ha.1 hp.periodic.2 hRep
  let ex:Prop:=∃k:ℕ,0<k∧u^(d^k)=u
  have hEx:ex:=⟨m,hm,hmP⟩
  let N:=Nat.find hEx
  have hN:0<N:=(Nat.find_spec hEx).1
  have hNP:u^(d^N)=u:=(Nat.find_spec hEx).2
  have hMin(k:ℕ)(hk:0<k)(he:u^(d^k)=u):N≤k:=Nat.find_min' hEx ⟨hk,he⟩
  have hFix:orbitPoint d a x N=x:=by
    have e:=image_ray_lands hd (globalChart d hd) ha.1 hu N hU
    rw [hNP] at e
    exact tendsto_nhds_unique e hU
  obtain ⟨q,hNq⟩:=(show IsPeriodicPt (criticalIter d a) N x from hFix).minimalPeriod_dvd
  rw [hp.2] at hNq
  have hq:0<q:=by
    apply Nat.pos_of_ne_zero
    intro hq0
    rw [hq0,mul_zero] at hNq
    exact hN.ne' hNq
  by_cases hq1:q=1
  · refine ⟨u,hu,?_,hU⟩
    rw [Nat.mul_one]
    have e:N=n:=by simpa only [hq1,Nat.mul_one] using hNq
    simpa only [e] using hNP
  have hq2:2≤q:=by omega
  obtain ⟨θ,hθ⟩:=exists_real_angle hu
  have hLand:θ∈landingAngles d hd a x:=by
    change Tendsto (rayPt _ a (phaseAngle θ)) _ _
    rw [hθ];exact hU
  have hPP:(phaseAngle θ)^(d^(n*q))=phaseAngle θ:=by
    rw [hθ,←hNq];exact hNP
  have hMP(k:ℕ)(hk:0<k)(he:(phaseAngle θ)^(d^k)=phaseAngle θ):n*q≤k:=by
    rw [hθ] at he
    rw [←hNq];exact hMin k hk he
  obtain ⟨A,B,hAB,hB1,hSides⟩:=actual_two_sided_adjacent_gap_of_connected_child hd hq2 ha.1
    hp hRep hLand hPP hMP hKG hMap hK hx hNC hNE subset_rfl
  let G:=actualClosedRay hd a A x∪actualClosedRay hd a B x
  let U:=connectedComponentIn Gᶜ (physicalStrip hd a (1,(A+B)/2))
  let W:=connectedComponentIn Gᶜ (physicalStrip hd a (1,(B+A+1)/2))
  have hA:Tendsto (fun t=>physicalStrip hd a (t,A)) (𝓝[>]0) (𝓝 x):=by
    simp only [physicalStrip_eq_angle_ray];exact hAB.1
  have hB:Tendsto (fun t=>physicalStrip hd a (t,B)) (𝓝[>]0) (𝓝 x):=by
    simp only [physicalStrip_eq_angle_ray];exact hAB.2.1
  have hLine:=actual_closed_pair_line hd ha.1 hA hB
  have hxG:x∈G:=by
    have h:x∈filledJuliaSet d a∩G:=by rw [hLine.2];exact mem_singleton _
    exact h.2
  have hPunct:(K\{x})⊆Gᶜ:=by
    intro z hz hzG
    have h:z∈filledJuliaSet d a∩G:=⟨hKG hz.1,hzG⟩
    rw [hLine.2] at h
    exact hz.2 h
  obtain ⟨⟨w,hwK,hwU⟩,⟨v,hvK,hvW⟩⟩:=hSides
  have hwG:w∉G:=connectedComponentIn_subset _ _ hwU
  have hvG:v∉G:=connectedComponentIn_subset _ _ hvW
  have hw:w∈K\{x}:=⟨hwK,fun h=>hwG (Eq.mpr (congrArg (fun z=>z∈G) (show w=x from h)) hxG)⟩
  have hv:v∈K\{x}:=⟨hvK,fun h=>hvG (Eq.mpr (congrArg (fun z=>z∈G) (show v=x from h)) hxG)⟩
  have hsub:K\{x}⊆connectedComponentIn Gᶜ w:=hNC.subset_connectedComponentIn hw hPunct
  have hEq:U=connectedComponentIn Gᶜ w:=connectedComponentIn_eq hwU
  have hDis:Disjoint U W:=(dynamical_ray_pair_two_components hd ha.1 hAB.2.2.1 hB1 hA hB).2.2.1
  exact False.elim (disjoint_left.1 hDis (hEq.symm ▸ hsub hv) hvW)

/-- An actual new primitive relative period excludes every smaller
absolute period, including nonmultiples of the previous return period:
the old phase-intersection invariant would make such a point fixed
already by the old return, contradicting its model primitive disjointness. -/
theorem actual_primitive_lift_full_period {d p s:ℕ}(hd:2≤d)(hs:2≤s)
    {c:ℂ}(hc:c∈multibrotSet d){T:TrackedReturn d hd c p}(hp:0<p)(C:ModelChart T)
    (N:LittleReturn d C.a s)(L:LittleReturn d c (p*s))
    (hNest:littleFill L⊆littleFill T.L)(hImg:C.J '' littleFill L=littleFill N)
    (hPri:∀i<s,∀j<s,i≠j→Disjoint ((criticalIter d C.a)^[i] '' littleFill N)
      ((criticalIter d C.a)^[j] '' littleFill N))
    {z:ℂ}(hz:z∈littleFill L)(hFix:(criticalIter d c)^[p*s] z=z):
    ExactPeriodicPoint d c z (p*s):=by
  let f:=criticalIter d c
  let m:=minimalPeriod f z
  have hm0:0<m:=(show IsPeriodicPt f (p*s) z from hFix).minimalPeriod_pos (Nat.mul_pos hp (by omega))
  have hmle:m≤p*s:=(show IsPeriodicPt f (p*s) z from hFix).minimalPeriod_le (Nat.mul_pos hp (by omega))
  have hmFix:f^[m] z=z:=isPeriodicPt_minimalPeriod f z
  refine ⟨Nat.mul_pos hp (by omega),le_antisymm hmle ?_⟩
  by_contra! hmlt
  have hzM:C.J z∈littleFill N:=hImg ▸ mem_image_of_mem C.J hz
  have hz0:C.J z∈(criticalIter d C.a)^[0] '' littleFill N:=by simpa using hzM
  have hInj(j:ℕ)(hj:0<j)(hjs:j<s)(hZ:f^[p*j] z=z):False:=by
    have hCon:=actual_old_fill_iterate_conjugacy C (hNest hz) j
    rw [←iterate_mul,hZ] at hCon
    exact disjoint_left.1 (hPri 0 (by omega) j hjs hj.ne) hz0
      ⟨C.J z,hzM,hCon.symm⟩
  by_cases hmod:m%p=0
  · let j:=m/p
    have hmj:m=p*j:=by
      have e:=Nat.mod_add_div m p
      rw [hmod,zero_add] at e
      exact e.symm
    have hj:0<j:=Nat.pos_of_ne_zero (fun h=>hm0.ne' (by simpa [h] using hmj))
    have hjs:j<s:=by
      by_contra! h
      apply not_le_of_gt hmlt
      change p*s≤m
      rw [hmj]
      exact Nat.mul_le_mul_left p h
    exact hInj j hj hjs (hmj ▸ hmFix)
  · have hzOld:z∈littleFill T.L:=hNest hz
    have hzI:z∈f^[m] '' littleFill T.L:=⟨z,hzOld,hmFix⟩
    rw [actual_little_phase_image_mod hd T.L T.hU T.hVc T.hVb T.h0] at hzI
    obtain ⟨u,hu,hUp,hU⟩:=T.hMarks (m%p) (Nat.pos_of_ne_zero hmod) (Nat.mod_lt m hp) z ⟨hzOld,hzI⟩
    have huP:u^(d^p)=u:=by simpa using hUp
    have H:=image_ray_lands hd (globalChart d hd) hc hu p hU
    rw [huP] at H
    have he:f^[p] z=z:=tendsto_nhds_unique H hU
    exact hInj 1 one_pos (by omega) (by simpa using he)

end GeneralMultibrot.ActualAKLSPrimitiveBetaCore
