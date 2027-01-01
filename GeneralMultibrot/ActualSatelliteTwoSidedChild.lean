/-
Private general-degree Multibrot.
A connected genuine touching child piece produces a two-sided physical
adjacent gap at a satellite dividing vertex. The child contact enters
a distinct next gap under the actual noncritical return germ. The
intrinsic nonconstancy needed for actual hybrid phase bijection is
therefore derived from physical material, not assumed.
-/
module
public import GeneralMultibrot.ActualConnectedPieceGap
public import GeneralMultibrot.ActualLocalSectorForward
public import GeneralMultibrot.ActualSatellitePhaseMapInjective

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualConnectedPieceGap
open GeneralMultibrot.ActualLocalSectorForward GeneralMultibrot.DegreeOneCyclicPeriod
open GeneralMultibrot.ExpandingLiftFiniteFibers
noncomputable section
namespace GeneralMultibrot.ActualSatelliteTwoSidedChild
set_option maxHeartbeats 2200000

/-- Two distinct consecutive angular gaps at the same true landing
vertex occupy distinct sectors. Any complete adjacent gap with a
different initial phase lies inside the opposite physical sector of
the given gap. -/
theorem other_adjacent_gap_in_opposite_side {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈multibrotSet d) {A B P Q:ℝ}
    (hAB:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1)
    (hPQ:NextGap (landingAngles d hd c b) P Q) (hQ1:Q<P+1)
    (hne:phaseAngle A≠phaseAngle P) :
    connectedComponentIn (actualClosedRay hd c P b∪actualClosedRay hd c Q b)ᶜ
      (physicalStrip hd c (1,(P+Q)/2))⊆
    connectedComponentIn (actualClosedRay hd c A b∪actualClosedRay hd c B b)ᶜ
      (physicalStrip hd c (1,(B+A+1)/2)) := by
  let Θ:=landingAngles d hd c b
  let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
  let G':=actualClosedRay hd c P b∪actualClosedRay hd c Q b
  let W:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
  let S:=connectedComponentIn G'ᶜ (physicalStrip hd c (1,(P+Q)/2))
  have hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hAB.1
  have hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hAB.2.1
  obtain ⟨_,_,_,_,_,hEW⟩:=dynamical_ray_pair_two_components hd hc hAB.2.2.1 hB1 hA hB
  obtain ⟨j,hj,hj'⟩:=normalize_angle_interval A P
  let P':=P+(j:ℝ)
  let Q':=Q+(j:ℝ)
  have hShift:∀x∈Θ,∀j:ℤ,x+j∈Θ:=fun x hx j=>landingAngles_add_int hx j
  have hGap':NextGap Θ P' Q':=nextGap_shift hShift hPQ j
  have hAP:A<P':=lt_of_le_of_ne hj (fun he=>hne ((congrArg phaseAngle he).trans (phaseAngle_add_int P j)))
  have hBP:B≤P':=le_of_not_gt (fun h=>hAB.2.2.2.2 _ hGap'.1 ⟨hAP,h⟩)
  have hQ':Q'≤A+1:=by
    by_contra! he
    have hA1:A+1∈Θ:=by simpa using hShift A hAB.1 1
    exact hGap'.2.2.2.2 _ hA1 ⟨hj',he⟩
  have hRef:physicalStrip hd c (1,(P+Q)/2)∈W:=by
    have hEq:physicalStrip hd c (1,(P+Q)/2)=physicalStrip hd c (1,(P'+Q')/2):=by
      rw [show (P'+Q')/2=(P+Q)/2+j by dsimp [P',Q'];ring,physical_turn]
    rw [hEq]
    exact hEW ⟨(1,(P'+Q')/2),⟨one_pos,⟨by linarith [hGap'.2.2.1],by linarith [hGap'.2.2.1]⟩⟩,rfl⟩
  have hSG:S⊆Gᶜ:=by
    intro z hz h
    rcases h with h|h
    · have e:=ray_outside_sector_of_angle_exclusion hd hc hPQ.2.2.1 hQ1 hPQ.1 hPQ.2.1 hAB.1
        (fun k=>hPQ.2.2.2.2 _ (hShift A hAB.1 k))
      exact disjoint_left.1 e h hz
    · have e:=ray_outside_sector_of_angle_exclusion hd hc hPQ.2.2.1 hQ1 hPQ.1 hPQ.2.1 hAB.2.1
        (fun k=>hPQ.2.2.2.2 _ (hShift B hAB.2.1 k))
      exact disjoint_left.1 e h hz
  have hRefS:physicalStrip hd c (1,(P+Q)/2)∈S:=by
    have e:physicalStrip hd c (1,(P+Q)/2)∈exteriorSector hd c P Q:=
      ⟨(1,(P+Q)/2),⟨one_pos,⟨by linarith [hPQ.2.2.1],by linarith [hPQ.2.2.1]⟩⟩,rfl⟩
    have hP:Tendsto (fun t=>physicalStrip hd c (t,P)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hPQ.1
    have hQ:Tendsto (fun t=>physicalStrip hd c (t,Q)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hPQ.2.1
    exact (dynamical_ray_pair_two_components hd hc hPQ.2.2.1 hQ1 hP hQ).2.2.2.2.1 e
  have e:=isPreconnected_connectedComponentIn.subset_connectedComponentIn hRefS hSG
  have he:W=connectedComponentIn Gᶜ (physicalStrip hd c (1,(P+Q)/2)):=connectedComponentIn_eq hRef
  exact Eq.mpr (congrArg (fun Z:Set ℂ=>S⊆Z) he) e

/-- A nonconstant connected child piece accumulating at the actual
repelling satellite vertex and carried into the parent little filled
set by the return gives a true two-sided adjacent ray pair. -/
theorem actual_two_sided_adjacent_gap_of_touching_piece {d p q:ℕ} (hd:2≤d) (hq:2≤q)
    {c b:ℂ} (hc:c∈multibrotSet d) (hp:ExactPeriodicPoint d c b p)
    (hμ:1<‖cycleMultiplier d c b p‖)
    {a0:ℝ} (ha0:a0∈landingAngles d hd c b)
    (hAP:(phaseAngle a0)^(d^(p*q))=phaseAngle a0)
    (hAM:∀ k,0<k→(phaseAngle a0)^(d^k)=phaseAngle a0→p*q≤k)
    {K Jpiece:Set ℂ} (hKG:K⊆filledJuliaSet d c)
    (hFK:MapsTo ((criticalIter d c)^[p]) K K)
    (hJc:IsPreconnected Jpiece) (hJn:Jpiece.Nonempty) (hJK:Jpiece⊆K)
    (hbJ:b∉Jpiece) (hbCl:b∈closure Jpiece) :
    ∃ A B:ℝ,NextGap (landingAngles d hd c b) A B ∧ B<A+1 ∧
      let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
      let U:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
      let W:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
      (K∩U).Nonempty∧(K∩W).Nonempty := by
  let Θ:=landingAngles d hd c b
  let n:=p*q
  let D:=d^p
  let F:ℂ→ℂ:=(criticalIter d c)^[p]
  have hn:0<n:=Nat.mul_pos hp.1 (by omega)
  have hq0:0<q:=by omega
  have hμ0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hμ).ne')
  have hD:1<D:=one_lt_pow₀ (by omega:1<d) hp.1.ne'
  have hFix:orbitPoint d c b p=b:=hp.periodic.2
  have hPlt:p<n:=by
    dsimp [n]
    have e:=Nat.mul_lt_mul_of_pos_left (show 1<q by omega) hp.1
    simpa only [mul_one] using e
  let b0:ℝ:=(d:ℝ)^p*a0
  have hb0:b0∈Θ:=landingAngles_mul hd hc hFix ha0
  have hne0:phaseAngle a0≠phaseAngle b0:=fun h=>by
    have e:(phaseAngle a0)^(d^p)=phaseAngle a0:=by
      rw [←phaseAngle_pow]
      change phaseAngle (((d^p:ℕ):ℝ)*a0)=_
      rw [Nat.cast_pow]
      exact h.symm
    exact (not_le_of_gt hPlt) (hAM p hp.1 e)
  obtain ⟨A,B,hGap,hB1,hJU⟩:=actual_connected_piece_inside_adjacent_gap hd hn hc hp hμ ha0 hb0 hne0 hAP
    hJc hJn (hJK.trans hKG) hbJ
  have hPer:∀t∈Θ,(phaseAngle t)^(d^n)=phaseAngle t ∧ ∀k,0<k→(phaseAngle t)^(d^k)=phaseAngle t→n≤k := by
    intro t ht
    exact actual_orbit_angle_exact_period hd hc hp hμ0 hn ha0 hAP hAM 0 ht
  obtain ⟨G,hG,hMono,hAdd⟩:=exists_actual_order_lift hd hc hFix hμ0
  have hMap:MapsTo G Θ Θ:=fun t ht=>(hG t ht).1
  have hShift:∀x∈Θ,∀k:ℤ,x+k∈Θ:=fun _ hx k=>landingAngles_add_int hx k
  have hCong:∀t∈Θ,∃k:ℤ,G t=(D:ℝ)*t+k:=by intro t ht;simpa only [D,Nat.cast_pow] using (hG t ht).2
  have hP:phaseAngle (((D^q:ℕ):ℝ)*a0)=phaseAngle a0:=by
    rw [phaseAngle_pow,show D^q=d^(p*q) from (pow_mul d p q).symm,hAP]
  obtain ⟨k,hk⟩:=iterate_phase_congruence hMap hCong q ha0
  obtain ⟨l,hl⟩:=phaseAngle_eq_iff.1 hP
  let k0:ℤ:=k+l
  have hAnchor:G^[q] a0=a0+(k0:ℝ):=by
    rw [hk,show (D:ℝ)^q*a0=a0+l from by exact_mod_cast hl]
    dsimp [k0];push_cast;ring
  have hFixLift:∀t∈Θ,G^[q] t=t+(k0:ℝ):=fun t ht=>phase_period_transfer_no_presumed_period hD hMap hMono hShift hAdd hCong ha0 ht hq0 hAnchor
  have hSurj:∀z∈Θ,∃w∈Θ,G w=z:=by
    intro z hz
    have hz':z+(-k0:ℤ)∈Θ:=hShift z hz (-k0)
    refine ⟨G^[q-1] (z+(-k0:ℤ)),hMap.iterate _ hz',?_⟩
    rw [←Function.iterate_succ_apply' G (q-1) (z+(-k0:ℤ)),show (q-1).succ=q by omega,hFixLift _ hz']
    push_cast;ring
  have hNext:=nextGap_map hMap hMono hShift hAdd hSurj hGap
  obtain ⟨j,hj⟩:=hCong A hGap.1
  let P:ℝ:=(d:ℝ)^p*A
  let R:ℝ:=G B-(j:ℝ)
  have hPA:G A+(-j:ℤ)=P:=by rw [hj];dsimp [P,D];push_cast;ring
  have hRB:G B+(-j:ℤ)=R:=by dsimp [R];push_cast;ring
  have hNext':NextGap Θ P R:=by
    have h:=nextGap_shift hShift hNext (-j)
    rwa [hPA,hRB] at h
  have hR1:R<P+1:=by
    have hA1:A+1∈Θ:=by simpa using hShift A hGap.1 1
    have hG1:G (A+1)=G A+1:=by simpa using hAdd A hGap.1 1
    have e:=hMono hGap.2.1 hA1 hB1
    rw [hG1] at e
    dsimp [P,R]
    push_cast at hPA
    linarith
  have hPhase:phaseAngle ((d:ℝ)^p*B)=phaseAngle R:=by
    rw [←hRB,phaseAngle_add_int]
    obtain ⟨j',hj'⟩:=hCong B hGap.2.1
    rw [hj',phaseAngle_add_int]
    simp [D]
  have hNe:phaseAngle A≠phaseAngle P:=fun h=>by
    have e:(phaseAngle A)^(d^p)=phaseAngle A:=by
      rw [←phaseAngle_pow,Nat.cast_pow]
      exact h.symm
    exact (not_le_of_gt hPlt) ((hPer A hGap.1).2 p hp.1 e)
  have hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hGap.1
  have hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hGap.2.1
  have hP:Tendsto (fun t=>physicalStrip hd c (t,P)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hNext'.1
  have hR:Tendsto (fun t=>physicalStrip hd c (t,R)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hNext'.2.1
  have hDeriv:deriv F b≠0:=by rw [show deriv F b=cycleMultiplier d c b p from deriv_iterate_eq_cycleMultiplier d c b p];exact hμ0
  obtain ⟨r,hr,hFor⟩:=local_periodic_sector_forward hd hc hGap.2.2.1 hB1 hNext'.2.2.1 hR1 hPhase
    hA hB hP hR hFix hDeriv
  have hOther:=other_adjacent_gap_in_opposite_side hd hc hGap hB1 hNext' hR1 hNe
  obtain ⟨z,hzR,hzJ⟩:=mem_closure_iff_nhds.mp hbCl (ball b r) (ball_mem_nhds b hr)
  obtain ⟨w,hwJ⟩:=hJn
  refine ⟨A,B,hGap,hB1,⟨w,hJK hwJ,hJU hwJ⟩,?_⟩
  exact ⟨F z,hFK (hJK hzJ),hOther (hFor ⟨hJU hzJ,hzR⟩)⟩

/-- A nontrivial connected child has its contact point in the closure
of the punctured child, without requiring any path-connectedness. -/
theorem contact_in_punctured_child_closure {C:Set ℂ} {b:ℂ}
    (hC:IsPreconnected C) (hb:b∈C) (hne:(C\{b}).Nonempty) :
    b∈closure (C\{b}) := by
  by_contra h
  have hCov:C⊆({b}:Set ℂ)∪closure (C\{b}):=by
    intro z hz
    by_cases e:z=b
    · exact Or.inl e
    · exact Or.inr (subset_closure ⟨hz,e⟩)
  obtain ⟨w,hw⟩:=hne
  obtain ⟨z,hz,hzB,hzC⟩:=isPreconnected_closed_iff.mp hC {b} (closure (C\{b}))
    isClosed_singleton isClosed_closure hCov ⟨b,hb,rfl⟩ ⟨w,hw.1,subset_closure hw⟩
  exact h ((show z=b from hzB) ▸ hzC)

/-- Physical two-sided pair from one genuine nontrivial child whose
marked beta is noncut in that child. All connectedness hypotheses are
actual little filled-set statements. -/
theorem actual_two_sided_adjacent_gap_of_connected_child {d p q:ℕ} (hd:2≤d) (hq:2≤q)
    {c b:ℂ} (hc:c∈multibrotSet d) (hp:ExactPeriodicPoint d c b p)
    (hμ:1<‖cycleMultiplier d c b p‖)
    {a0:ℝ} (ha0:a0∈landingAngles d hd c b)
    (hAP:(phaseAngle a0)^(d^(p*q))=phaseAngle a0)
    (hAM:∀ k,0<k→(phaseAngle a0)^(d^k)=phaseAngle a0→p*q≤k)
    {K C:Set ℂ} (hKG:K⊆filledJuliaSet d c)
    (hFK:MapsTo ((criticalIter d c)^[p]) K K)
    (hC:IsPreconnected C) (hb:b∈C) (hNC:IsPreconnected (C\{b}))
    (hne:(C\{b}).Nonempty) (hCK:C⊆K) :
    ∃ A B:ℝ,NextGap (landingAngles d hd c b) A B ∧ B<A+1 ∧
      let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
      let U:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
      let W:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
      (K∩U).Nonempty∧(K∩W).Nonempty :=
  actual_two_sided_adjacent_gap_of_touching_piece hd hq hc hp hμ ha0 hAP hAM hKG hFK
    hNC hne (sdiff_subset.trans hCK) (fun hz=>hz.2 rfl)
    (contact_in_punctured_child_closure hC hb hne)

end GeneralMultibrot.ActualSatelliteTwoSidedChild
