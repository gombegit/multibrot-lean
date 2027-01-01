module
public import GeneralMultibrot.ActualPrimitiveMixedBoundaryBridge
public import GeneralMultibrot.ActualAKLSFinitePhaseComparisons
public import GeneralMultibrot.ActualHybridIntrinsicDivider
public import GeneralMultibrot.ActualRelativeChildAllPhasesNoncut
public import GeneralMultibrot.ActualSatelliteChildGapAssignment

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualHybridPhaseEquivariance
open GeneralMultibrot.ActualRelativeChildAllPhasesNoncut
open GeneralMultibrot.ActualSatelliteChildGapAssignment GeneralMultibrot.ActualSatelliteTwoSidedChild
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCharacteristicSectorCore
noncomputable section
open GeneralMultibrot.ActualSatelliteMarkedIntersections GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualPrimitiveMixedDeepReturns GeneralMultibrot.ActualAKLSFinitePhaseComparisons
open GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualPuzzlePullbackRecurrence Bornology
namespace GeneralMultibrot.ActualAKLSSatelliteContacts
set_option maxHeartbeats 3000000

theorem actual_satellite_relative_contact_unique {d p q:ℕ} (hd:2≤d) (hq:2≤q)
    {c b:ℂ} (hc:c∈multibrotSet d) (hp:ExactPeriodicPoint d c b p)
    (hRep:1<‖cycleMultiplier d c b p‖)
    {K:Set ℂ} (hKG:K⊆filledJuliaSet d c)
    (hKInv:MapsTo ((criticalIter d c)^[p]) K K)
    (hMod:∀j:ℕ,(criticalIter d c)^[j] '' K=(criticalIter d c)^[j%p] '' K)
    (hOld:markedIntersectionInvariant hd c p K)
    (L:LittleReturn d c (p*q))
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[p*q]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀i:ℕ, 0 < i → i < p*q → (criticalIter d c)^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L) (hb:b∈littleFill L) (hSub:littleFill L⊆K)
    {A:ℝ} (hA:A∈landingAngles d hd c b)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k) :
    ∀ i:ℕ,0 < i→i < p*q→i%p=0→∀z∈littleFill L∩((criticalIter d c)^[i] '' littleFill L),z=b := by
  let f:=criticalIter d c
  let C:=littleFill L
  have hFix:f^[p] b=b:=hp.periodic.2
  have hGeo:=actual_relative_child_all_phases_noncut (i:=0) hd hp.1 (by omega:0<q) hc hFix L
    hU hVc hVb hVf hSkip h0 (by simpa using hb) hA hAP
  have hCc:IsPreconnected C:=by simpa only [Nat.mul_zero,iterate_zero,image_id] using (hGeo 0).2.2.1
  have hCne:(C\{b}).Nonempty:=by simpa only [Nat.mul_zero,iterate_zero,image_id] using (hGeo 0).2.2.2.1
  have hNC:∀j<q,IsPreconnected ((f^[p*j] '' C)\{b}):=by
    intro j hj;simpa only [iterate_zero,image_id] using (hGeo j).2.2.2.2
  obtain ⟨P,Q,hGap,hInj,hMat,hCov⟩:=actual_assign_satellite_children_to_distinct_gaps hd hq hc hp hRep
    hA hAP hAM hKG hKInv hCc hb hCne hSub hNC
  have hB: (markedPhases d (p*q) 1 hd c b).Nonempty:=
    ⟨phaseAngle A,norm_phaseAngle A,by simpa only [Nat.mul_one] using hAP,hA⟩
  intro i hi hilt hm x hx
  have hEq:p*(i/p)=i:=by simpa [hm] using Nat.mod_add_div i p
  have hjlt:i/p<q:=(Nat.div_lt_iff_lt_mul hp.1).2 (by rwa [mul_comm])
  have hjp:0 < i/p:=by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,mul_zero] at hEq
    exact hi.ne' hEq.symm
  let j0:Fin q:=⟨0,by omega⟩
  let ji:Fin q:=⟨i/p,hjlt⟩
  have hNe:j0≠ji:=fun he=>hjp.ne' ((congrArg Fin.val he).symm)
  have hPhaseNe:phaseAngle (P j0)≠phaseAngle (P ji):=fun he=>hNe (hInj he)
  have hxb:x=b:=by
    by_contra he
    have hx0:x∈((f^[p*j0.val] '' C)\{b}):= by
      simpa [j0] using (show x∈C\{b} from ⟨hx.1,he⟩)
    have hxi:x∈((f^[p*ji.val] '' C)\{b}):=by
      rw [show p*ji.val=i from hEq]
      exact ⟨hx.2,he⟩
    have hLeft: x∈connectedComponentIn (actualClosedRay hd c (P j0) b∪actualClosedRay hd c (Q j0) b)ᶜ
      (physicalStrip hd c (1,(P j0+Q j0)/2)):=(hMat j0).2 hx0
    have hRight: x∈connectedComponentIn (actualClosedRay hd c (P j0) b∪actualClosedRay hd c (Q j0) b)ᶜ
      (physicalStrip hd c (1,(Q j0+P j0+1)/2)):=
      other_adjacent_gap_in_opposite_side hd hc (hGap j0).1 (hGap j0).2 (hGap ji).1 (hGap ji).2 hPhaseNe
        ((hMat ji).2 hxi)
    have hPL:Tendsto (fun t=>physicalStrip hd c (t,P j0)) (𝓝[>] 0) (𝓝 b):=by
      simp only [physicalStrip_eq_angle_ray];exact (hGap j0).1.1
    have hQL:Tendsto (fun t=>physicalStrip hd c (t,Q j0)) (𝓝[>] 0) (𝓝 b):=by
      simp only [physicalStrip_eq_angle_ray];exact (hGap j0).1.2.1
    obtain ⟨_,_,hDis,_,_,_⟩:=dynamical_ray_pair_two_components hd hc (hGap j0).1.2.2.1 (hGap j0).2 hPL hQL
    exact disjoint_left.1 hDis hLeft hRight
  exact hxb

/-- New phase-zero contacts cannot inherit any earlier contact:
an old fixed exterior access and the true new characteristic
period are incompatible. The only one is the selected divider,
and only at indices divisible by the immediate old period. -/
theorem actual_satellite_zero_contact {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {c x:ℂ}(hc:c∈RepellingInfinite d)(hx:ExactPeriodicPoint d c x p)
    (T:TrackedReturn d hd c p)(N:TrackedReturn d hd c (p*q))
    (hNest:littleFill N.L⊆littleFill T.L)(hxK:x∈littleFill N.L)
    {A:ℝ}(hA:A∈landingAngles d hd c x)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀j:ℕ,0 < j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j):
    ∀i:ℕ,0 < i→i < p*q→∀z∈littleFill N.L∩((criticalIter d c)^[i] '' littleFill N.L),
      p∣i ∧ z=x:=by
  let f:=criticalIter d c
  have hp:=hx.1
  have hpq:p<p*q:=by have e:=Nat.mul_le_mul_left p hq;omega
  have hRep:=hc.2.1 x p hx.periodic
  have hKG:littleFill T.L⊆filledJuliaSet d c:=by
    intro z hz
    exact littleCycle_subset_filled hp T.L (mem_littleCycle.2 ⟨0,hp,z,hz,rfl⟩)
  have hFK:MapsTo (f^[p]) (littleFill T.L) (littleFill T.L):=fun _ hz=>littleFill_return_invariant T.L hz
  have hMod:=actual_little_phase_image_mod hd T.L T.hU T.hVc T.hVb T.h0
  have hRel:=actual_satellite_relative_contact_unique hd hq hc.1 hx hRep hKG hFK hMod T.hMarks
    N.L N.hU N.hVc N.hVb N.hVf N.hSkip N.h0 hxK hNest hA hAP hAM
  intro i hi hin z hz
  by_cases hm:i%p=0
  · exact ⟨Nat.dvd_of_mod_eq_zero hm,hRel i hi hin hm z hz⟩
  exfalso
  have hzOld:z∈littleFill T.L∩(f^[i%p] '' littleFill T.L):=by
    refine ⟨hNest hz.1,?_⟩
    rw [←hMod i]
    exact image_mono hNest hz.2
  have hzFix:f^[p] z=z:=actual_marked_parent_intersection_fixed hc.1 T
    (Nat.pos_of_ne_zero hm) (Nat.mod_lt _ hp) hzOld
  have hzP:z∈littleFill N.L∩(f^[p] '' littleFill N.L):=⟨hz.1,⟨z,hz.1,hzFix⟩⟩
  have he:z=x:=hRel p hp hpq (Nat.mod_self _) z hzP
  rw [he] at hzOld
  obtain ⟨u,hu,hPu,hLu⟩:=T.hMarks (i%p) (Nat.pos_of_ne_zero hm) (Nat.mod_lt _ hp) x hzOld
  have hPu':u^(d^p)=u:=by simpa only [Nat.mul_one] using hPu
  have hμ:=norm_ne_zero_iff.1 ((zero_lt_one.trans hRep).ne')
  have hShort: (phaseAngle A)^(d^p)=phaseAngle A:=
    periodic_anchor_forces_every_landing_phase hd hc.1 hx hμ hp hu (norm_phaseAngle A) hLu hA hPu'
  exact (not_le_of_gt hpq) (hAM p hp hShort)

/-- Every physical satellite child contact is exactly a translate
of the immediate selected divider. The two phase indices must agree
modulo the old return period. -/
theorem actual_satellite_all_contacts {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {c x:ℂ}(hc:c∈RepellingInfinite d)(hx:ExactPeriodicPoint d c x p)
    (T:TrackedReturn d hd c p)(N:TrackedReturn d hd c (p*q))
    (hNest:littleFill N.L⊆littleFill T.L)(hxK:x∈littleFill N.L)
    {A:ℝ}(hA:A∈landingAngles d hd c x)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀j:ℕ,0 < j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j):
    ∀i j:ℕ,i < j→j < p*q→∀z∈((criticalIter d c)^[i] '' littleFill N.L)
      ∩((criticalIter d c)^[j] '' littleFill N.L),
      p∣(j-i)∧z=(criticalIter d c)^[i] x:=by
  let f:=criticalIter d c
  have hpq:0 < p*q:=Nat.mul_pos hx.1 (by omega)
  have hxfix:f^[p*q] x=x:=by
    rw [iterate_mul]
    exact Function.iterate_fixed hx.periodic.2 q
  have hZero:=actual_satellite_zero_contact hd hq hc hx T N hNest hxK hA hAP hAM
  intro i j hij hj z hz
  by_cases hi:i=0
  · subst i
    simpa only [Nat.sub_zero,iterate_zero,image_id,id_eq] using hZero j hij hj z (by simpa using hz)
  obtain ⟨u,hu,huE⟩:=hz.1
  obtain ⟨v,hv,hvE⟩:=hz.2
  have h0:f^[p*q] u ∈ littleFill N.L:=littleFill_return_invariant N.L hu
  have h1:f^[p*q] v ∈ littleFill N.L:=littleFill_return_invariant N.L hv
  have hAeq:f^[p*q-i] z=f^[p*q] u:=by
    rw [←huE,←iterate_add_apply,Nat.sub_add_cancel (hij.le.trans hj.le)]
  have hBeq:f^[p*q-i] z=f^[j-i] (f^[p*q] v):=by
    rw [←hvE,←iterate_add_apply,←iterate_add_apply]
    congr 1
    omega
  have hZ:f^[p*q-i] z∈littleFill N.L∩(f^[j-i] '' littleFill N.L):=
    ⟨hAeq.symm ▸ h0,⟨_,h1,hBeq.symm⟩⟩
  obtain ⟨hDiv,hZx⟩:=hZero (j-i) (by omega) (by omega) _ hZ
  refine ⟨hDiv,?_⟩
  have hTail:InjOn (f^[p*q-i]) (f^[i] '' N.L.U):=
    (actual_little_phase_tail_chart hd hpq N (Nat.pos_of_ne_zero hi) (hij.le.trans hj.le)).2.2.2.2.1.injOn
  apply hTail
  · exact ⟨u,littleFill_subset_U N.L hu,huE⟩
  · exact mem_image_of_mem _ (littleFill_subset_U N.L hxK)
  · rw [hZx,←iterate_add_apply,Nat.sub_add_cancel (hij.le.trans hj.le),hxfix]
end GeneralMultibrot.ActualAKLSSatelliteContacts
