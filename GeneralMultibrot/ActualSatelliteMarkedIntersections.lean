/-
Private general-degree Multibrot. The actual shared phase intersection
invariant propagates through a genuine pure-satellite refinement:
each old intersection has a fixed-return physical access, and each
new same-parent intersection is precisely the new common divider.
This is independent of symbolic digit labels and does not assume a
next intrinsic dividing point's global period.
-/
module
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
namespace GeneralMultibrot.ActualSatelliteMarkedIntersections
set_option maxHeartbeats 1900000

/-- Every true nontrivial phase intersection of the given period-n
marked critical filled set has a genuine exterior phase fixed by the
n-return. This weak invariant is sufficient to exclude a smaller
physical period of an intrinsic dividing fixed point. -/
def markedIntersectionInvariant {d:ℕ} (hd:2≤d) (c:ℂ) (n:ℕ) (K:Set ℂ) : Prop :=
  ∀ i:ℕ, 0 < i → i < n → ∀x∈K∩((criticalIter d c)^[i] '' K),
    (markedPhases d n 1 hd c x).Nonempty

theorem marked_return_access_lifts_multiple {d p q:ℕ} (hd:2≤d) {c x:ℂ}
    (h:(markedPhases d p 1 hd c x).Nonempty) :
    (markedPhases d (p*q) 1 hd c x).Nonempty := by
  obtain ⟨u,hu,hP,hL⟩:=h
  have hPu:u^(d^p)=u:=by simpa only [Nat.mul_one] using hP
  have hQ:∀j:ℕ,u^(d^(p*j))=u:=by
    intro j;induction j with
    | zero=>simp
    | succ j ih=>rw [Nat.mul_succ,pow_add,pow_mul,ih,hPu]
  exact ⟨u,hu,by simpa only [Nat.mul_one] using hQ q,hL⟩

/-- The actual marked old-phase intersection condition propagates to
a genuine satellite child, using only true old phase-image periodicity
and the already verified true local child gap assignment. -/
theorem actual_satellite_marked_intersections {d p q:ℕ} (hd:2≤d) (hq:2≤q)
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
    markedIntersectionInvariant hd c (p*q) (littleFill L) := by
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
  intro i hi hilt x hx
  by_cases hm:i%p=0
  · have hEq:p*(i/p)=i:=by simpa [hm] using Nat.mod_add_div i p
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
    exact hxb.symm ▸ hB
  · have hmi:0 < i%p:=Nat.pos_of_ne_zero hm
    have hmp:i%p<p:=Nat.mod_lt _ hp.1
    have hxK:x∈K∩(f^[i%p] '' K):=by
      refine ⟨hSub hx.1,?_⟩
      have hxI:x∈f^[i] '' K:=(image_mono hSub) hx.2
      rwa [hMod i] at hxI
    exact marked_return_access_lifts_multiple (q:=q) hd (hOld (i%p) hmi hmp x hxK)

/-- The global filled Julia is the initial period-one parent, with
exact all-phase image identity and vacuous old shared-mark invariant. -/
theorem actual_global_initial_marked_parent {d:ℕ} (hd:2≤d) (c:ℂ) :
    MapsTo ((criticalIter d c)^[1]) (filledJuliaSet d c) (filledJuliaSet d c) ∧
    (∀j:ℕ,(criticalIter d c)^[j] '' filledJuliaSet d c=(criticalIter d c)^[j%1] '' filledJuliaSet d c) ∧
    markedIntersectionInvariant hd c 1 (filledJuliaSet d c) := by
  let f:=criticalIter d c
  let K:=filledJuliaSet d c
  have hEq:f ⁻¹' K=K:=preimage_filledJuliaSet hd c
  have hImg:f '' K=K:=by
    calc
      f '' K = f '' (f ⁻¹' K) := by rw [hEq]
      _ = K := (PolynomialCovering.criticalIter_surjective d (by omega:0<d) c).image_preimage K
  have hMap:MapsTo f K K:=by intro x hx;have e:=mem_image_of_mem f hx;rwa [hImg] at e
  have hIm:∀j:ℕ,f^[j] '' K=K:=by
    intro j;induction j with
    | zero=>simp
    | succ j ih=>
      rw [iterate_succ',show (f ∘ f^[j]) '' K=f '' (f^[j] '' K) from (image_image f (f^[j]) K).symm,ih,hImg]
  refine ⟨by simpa only [iterate_one] using hMap,?_,?_⟩
  · intro j;exact (hIm j).trans (hIm (j%1)).symm
  · intro i hi hilt;omega

/-- The genuine nested-return form. No old phase-image periodicity or
old-return invariance is assumed separately, since both are actual
consequences of the old LittleReturn. -/
theorem actual_nested_satellite_marked_intersections {d p q:ℕ} (hd:2≤d) (hq:2≤q)
    {c b:ℂ} (hc:c∈multibrotSet d) (hp:ExactPeriodicPoint d c b p)
    (hRep:1<‖cycleMultiplier d c b p‖)
    (Lold:LittleReturn d c p)
    (hOldU:Lold.U=connectedComponentIn (((criticalIter d c)^[p]) ⁻¹' Lold.V) 0)
    (hOldVc:IsPreconnected Lold.V) (hOldVb:Bornology.IsBounded Lold.V)
    (hOld0:(0:ℂ)∈littleFill Lold)
    (hOld:markedIntersectionInvariant hd c p (littleFill Lold))
    (L:LittleReturn d c (p*q))
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[p*q]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀i:ℕ, 0 < i → i < p*q → (criticalIter d c)^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L) (hb:b∈littleFill L) (hSub:littleFill L⊆littleFill Lold)
    {A:ℝ} (hA:A∈landingAngles d hd c b)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k) :
    markedIntersectionInvariant hd c (p*q) (littleFill L) := by
  have hKG:littleFill Lold⊆filledJuliaSet d c:=by
    intro z hz
    exact littleCycle_subset_filled hp.1 Lold (mem_littleCycle.2 ⟨0,hp.1,z,hz,rfl⟩)
  have hFK:MapsTo ((criticalIter d c)^[p]) (littleFill Lold) (littleFill Lold):=
    fun _ hz=>littleFill_return_invariant Lold hz
  exact actual_satellite_marked_intersections hd hq hc hp hRep hKG hFK
    (actual_little_phase_image_mod hd Lold hOldU hOldVc hOldVb hOld0) hOld
    L hU hVc hVb hVf hSkip h0 hb hSub hA hAP hAM

end GeneralMultibrot.ActualSatelliteMarkedIntersections
