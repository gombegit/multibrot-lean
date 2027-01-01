/-
Private general-degree Multibrot.
The full q genuine touching child phases occupy q distinct actual
consecutive sectors at the parent dividing vertex. This is a physical
sector assignment, not a combinatorial assumed tuning substitution.
-/
module
public import GeneralMultibrot.ActualSatelliteTwoSidedChild
public import GeneralMultibrot.ActualSatelliteAllPhaseCard

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualConnectedPieceGap
open GeneralMultibrot.ActualLocalSectorForward GeneralMultibrot.ActualSatelliteTwoSidedChild
open GeneralMultibrot.DegreeOneCyclicPeriod GeneralMultibrot.ExpandingLiftFiniteFibers
open GeneralMultibrot.ActualSatelliteAllPhaseCard GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.ActualOldCriticalGate
noncomputable section
namespace GeneralMultibrot.ActualSatelliteChildGapAssignment
set_option maxHeartbeats 2200000

/-- All q genuine child phases of an actual satellite touching parent
have distinct complete physical gap labels and the punctured children
lie wholly inside their assigned sectors. Parent invariance and the
noncut property of every touching child are actual dynamic inputs. -/
theorem actual_assign_satellite_child_material_to_distinct_gaps {d p q:ℕ}
    (hd:2≤d) (hq:2≤q) {c b:ℂ} (hc:c∈multibrotSet d)
    (hp:ExactPeriodicPoint d c b p) (hμ:1<‖cycleMultiplier d c b p‖)
    {a0:ℝ} (ha0:a0∈landingAngles d hd c b)
    (hAP:(phaseAngle a0)^(d^(p*q))=phaseAngle a0)
    (hAM:∀ k,0<k→(phaseAngle a0)^(d^k)=phaseAngle a0→p*q≤k)
    {K C:Set ℂ} (hKG:K⊆filledJuliaSet d c) (hFK:MapsTo ((criticalIter d c)^[p]) K K)
    (hC:IsPreconnected C) (hb:b∈C) (hne:(C\{b}).Nonempty) (hCK:C⊆K)
    (hNC:IsPreconnected (C\{b})) :
    ∃ L R:Fin q → ℝ,(∀ i,NextGap (landingAngles d hd c b) (L i) (R i) ∧ R i<L i+1) ∧
      Injective (fun i=>phaseAngle (L i)) ∧
      (∀ i,((((criticalIter d c)^[p*i.val] '' C)\{b})∩
        connectedComponentIn (actualClosedRay hd c (L i) b∪actualClosedRay hd c (R i) b)ᶜ
          (physicalStrip hd c (1,(L i+R i)/2))).Nonempty) ∧
      (∀ A∈landingAngles d hd c b,∃ i,phaseAngle A=phaseAngle (L i)) := by
  let Θ:=landingAngles d hd c b
  let n:=p*q
  let D:=d^p
  let F:= (criticalIter d c)^[p]
  let Jpiece:=C\{b}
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
  have hJc:IsPreconnected Jpiece:=hNC
  obtain ⟨A,B,hGap,hB1,hJU⟩:=actual_connected_piece_inside_adjacent_gap hd hn hc hp hμ ha0 hb0 hne0 hAP
    hJc hne (sdiff_subset.trans (hCK.trans hKG)) (fun h=>h.2 rfl)
  have hBCl:b∈closure Jpiece:=contact_in_punctured_child_closure hC hb hne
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
  let L:Fin q→ℝ:=fun i=>G^[i.val] A
  let R:Fin q→ℝ:=fun i=>G^[i.val] B
  have hNextAll(i:ℕ):NextGap Θ (G^[i] A) (G^[i] B):=by
    induction i with
    | zero=>simpa using hGap
    | succ i ih=>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact nextGap_map hMap hMono hShift hAdd hSurj ih
  have hLen (i:ℕ):G^[i] B<G^[i] A+1:=by
    have e:=iterate_strictMonoOn hMap hMono i hGap.2.1 (show A+1∈Θ by simpa using hShift A hGap.1 1) hB1
    have he:G^[i] (A+1)=G^[i] A+1:=by simpa using iterate_shift hMap hAdd i hGap.1 1
    rwa [he] at e
  have phaseIter (i:ℕ) (t:ℝ) (ht:t∈Θ):
      phaseAngle (G^[i] t)=(phaseAngle t)^(D^i):=by
    obtain ⟨j,hj⟩:=iterate_phase_congruence hMap hCong i ht
    rw [hj,phaseAngle_add_int,←Nat.cast_pow,phaseAngle_pow]
  have hInj:Injective (fun i=>phaseAngle (L i)):=by
    let g:ℂ→ℂ:=fun z=>z^D
    let u:=phaseAngle A
    have hPq:IsPeriodicPt g q u:=by
      change (fun z:ℂ=>z^D)^[q] u=u
      rw [iterate_phase_power,show D^q=d^(p*q) from (pow_mul d p q).symm]
      exact (hPer A hGap.1).1
    have hMin:Function.minimalPeriod g u=q:=by
      have hpos:=hPq.minimalPeriod_pos hq0
      refine le_antisymm (Nat.le_of_dvd hq0 hPq.minimalPeriod_dvd) ?_
      have e:=Function.iterate_minimalPeriod (f:=g) (x:=u)
      simp only [g,iterate_phase_power] at e
      have hh:=(hPer A hGap.1).2 (p*Function.minimalPeriod g u) (Nat.mul_pos hp.1 hpos) (by rw [pow_mul];exact e)
      exact (Nat.mul_le_mul_left_iff hp.1).1 hh
    intro i j h
    have hEq:g^[i.val] u=g^[j.val] u:=by
      change phaseAngle (G^[i.val] A)=phaseAngle (G^[j.val] A) at h
      rw [phaseIter i.val A hGap.1,phaseIter j.val A hGap.1] at h
      simpa only [g,u,iterate_phase_power] using h
    have e:Set.InjOn (fun k:ℕ=>g^[k] u) (Iio (Function.minimalPeriod g u)):=Function.iterate_injOn_Iio_minimalPeriod
    rw [hMin] at e
    exact Fin.ext (e i.isLt j.isLt hEq)
  have hAllAngle:∀t∈Θ,∃i:Fin q,phaseAngle t=phaseAngle (L i):=by
    have hCard:Nat.card (actualLandedPhases d hd c b)=q:=
      actual_satellite_orbit_phase_count hd hq hc hp hμ ha0 hb0 hne0 hAP hAM 0
    let T:=actualLandedPhases d hd c b
    let M:Fin q→T:=fun i=>⟨phaseAngle (L i),norm_phaseAngle _,(hNextAll i.val).1⟩
    have hi:Injective M:=fun i j e=>hInj (congrArg Subtype.val e)
    haveI : Finite T:=Nat.finite_of_card_ne_zero (by change Nat.card (actualLandedPhases d hd c b)≠0;rw [hCard];omega)
    haveI : Fintype T:=Fintype.ofFinite T
    let e:Fin q≃T:=Fintype.equivOfCardEq (by rw [Fintype.card_fin,←Nat.card_eq_fintype_card];exact hCard.symm)
    have hS:=Finite.surjective_of_injective (e.symm.injective.comp hi)
    intro t ht
    let v:T:=⟨phaseAngle t,norm_phaseAngle _,ht⟩
    obtain ⟨i,hi⟩:=hS (e.symm v)
    exact ⟨i,(congrArg Subtype.val (e.symm.injective hi)).symm⟩
  refine ⟨L,R,fun i=>⟨hNextAll i.val,hLen i.val⟩,hInj,?_,hAllAngle⟩
  intro i
  let n':ℕ:=p*i.val
  let Fi:= (criticalIter d c)^[n']
  let Ci:=Fi '' C
  let G_i:=actualClosedRay hd c (L i) b∪actualClosedRay hd c (R i) b
  let S_i:=connectedComponentIn (G_i)ᶜ (physicalStrip hd c (1,(L i+R i)/2))
  obtain ⟨j,hj⟩:=iterate_phase_congruence hMap hCong i.val hGap.1
  let P:ℝ:=(d:ℝ)^n'*A
  let Q:ℝ:=R i-(j:ℝ)
  have hLA:L i=P+j:=by
    change G^[i.val] A=P+j
    rw [hj]
    dsimp [P,n',D]
    rw [Nat.cast_pow,←pow_mul]
  have hP1:L i+(-j:ℤ)=P:=by rw [hLA];push_cast;ring
  have hQ1:R i+(-j:ℤ)=Q:=by dsimp [Q];push_cast;ring
  have hGap_i:NextGap Θ P Q:=by
    have e:=nextGap_shift hShift (hNextAll i.val) (-j)
    rwa [hP1,hQ1] at e
  have hQlt:Q<P+1:=by
    dsimp [Q]
    have e:=hLen i.val
    change R i<L i+1 at e
    rw [hLA] at e
    linarith
  have hPhase:phaseAngle ((d:ℝ)^n'*B)=phaseAngle Q:=by
    rw [←hQ1,phaseAngle_add_int]
    change phaseAngle ((d:ℝ)^n'*B)=phaseAngle (G^[i.val] B)
    rw [phaseIter i.val B hGap.2.1,←pow_mul,show (d:ℝ)^n'=((d^n':ℕ):ℝ) by push_cast;rfl,phaseAngle_pow]
  have hFiFix:Fi b=b:=(show IsPeriodicPt (criticalIter d c) p b from hp.periodic.2).mul_const i.val
  have hRep:deriv Fi b≠0:=by
    rw [show deriv Fi b=cycleMultiplier d c b n' from deriv_iterate_eq_cycleMultiplier d c b n']
    have e:=cycleMultiplier_multiple hp.periodic i.val
    change cycleMultiplier d c b (p*i.val)=_ at e
    dsimp [n']
    rw [e]
    exact pow_ne_zero _ hμ0
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hGap.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hGap.2.1
  have hPL:Tendsto (fun t=>physicalStrip hd c (t,P)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hGap_i.1
  have hQL:Tendsto (fun t=>physicalStrip hd c (t,Q)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hGap_i.2.1
  obtain ⟨r,hr,hLocal⟩:=local_periodic_sector_forward hd hc hGap.2.2.1 hB1 hGap_i.2.2.1 hQlt hPhase
    hAL hBL hPL hQL hFiFix hRep
  obtain ⟨z,hzR,hzJ⟩:=mem_closure_iff_nhds.mp hBCl (ball b r) (ball_mem_nhds b hr)
  have hzFiS:Fi z∈connectedComponentIn
      (actualClosedRay hd c P b∪actualClosedRay hd c Q b)ᶜ
      (physicalStrip hd c (1,(P+Q)/2)):=
    hLocal ⟨hJU hzJ,hzR⟩
  have hGieq:actualClosedRay hd c P b∪actualClosedRay hd c Q b=G_i:=by
    dsimp [G_i]
    rw [closedRay_phase_eq,closedRay_phase_eq,closedRay_phase_eq,closedRay_phase_eq,
      ←hP1,←hQ1,phaseAngle_add_int,phaseAngle_add_int]
  have hMid:physicalStrip hd c (1,(P+Q)/2)=physicalStrip hd c (1,(L i+R i)/2):=by
    rw [←hP1,←hQ1,show (L i+(-j:ℤ)+(R i+(-j:ℤ)))/2=(L i+R i)/2+(-j:ℤ) by push_cast;ring,
      physical_turn]
  rw [hGieq,hMid] at hzFiS
  have hS_i:Fi z∈S_i:=hzFiS
  have hFiC:Fi z∈Ci:=mem_image_of_mem Fi hzJ.1
  have hbG_i:b∈G_i:=Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
  have hFiNe:Fi z≠b:=fun e=>connectedComponentIn_subset _ _ hS_i (e.symm ▸ hbG_i)
  exact ⟨Fi z,⟨hFiC,hFiNe⟩,hS_i⟩

/-- Every punctured child that is actually connected lies wholly in
its assigned true sector. -/
theorem actual_assign_satellite_children_to_distinct_gaps {d p q:ℕ}
    (hd:2≤d) (hq:2≤q) {c b:ℂ} (hc:c∈multibrotSet d)
    (hp:ExactPeriodicPoint d c b p) (hμ:1<‖cycleMultiplier d c b p‖)
    {a0:ℝ} (ha0:a0∈landingAngles d hd c b)
    (hAP:(phaseAngle a0)^(d^(p*q))=phaseAngle a0)
    (hAM:∀ k,0<k→(phaseAngle a0)^(d^k)=phaseAngle a0→p*q≤k)
    {K C:Set ℂ} (hKG:K⊆filledJuliaSet d c) (hFK:MapsTo ((criticalIter d c)^[p]) K K)
    (hC:IsPreconnected C) (hb:b∈C) (hne:(C\{b}).Nonempty) (hCK:C⊆K)
    (hNC:∀ i<q,IsPreconnected (((criticalIter d c)^[p*i] '' C)\{b})) :
    ∃ L R:Fin q → ℝ,(∀ i,NextGap (landingAngles d hd c b) (L i) (R i) ∧ R i<L i+1) ∧
      Injective (fun i=>phaseAngle (L i)) ∧
      (∀ i,(((criticalIter d c)^[p*i.val] '' C)\{b}).Nonempty ∧
        (((criticalIter d c)^[p*i.val] '' C)\{b})⊆connectedComponentIn
          (actualClosedRay hd c (L i) b∪actualClosedRay hd c (R i) b)ᶜ
          (physicalStrip hd c (1,(L i+R i)/2))) ∧
      (∀ A∈landingAngles d hd c b,∃ i,phaseAngle A=phaseAngle (L i)) := by
  have hC0:IsPreconnected (C\{b}):=by simpa using hNC 0 (by omega:0<q)
  obtain ⟨L,R,hGap,hInj,hMat,hCov⟩:=actual_assign_satellite_child_material_to_distinct_gaps hd hq hc hp hμ
    ha0 hAP hAM hKG hFK hC hb hne hCK hC0
  refine ⟨L,R,hGap,hInj,?_,hCov⟩
  intro i
  let Fi:ℂ→ℂ:=(criticalIter d c)^[p*i.val]
  let Ci:=Fi '' C
  let Gi:=actualClosedRay hd c (L i) b∪actualClosedRay hd c (R i) b
  let S:=connectedComponentIn Giᶜ (physicalStrip hd c (1,(L i+R i)/2))
  have hCiK:Ci⊆K:=by
    have hMap:MapsTo Fi K K:=by
      change MapsTo ((criticalIter d c)^[p*i.val]) _ _
      rw [iterate_mul]
      exact hFK.iterate i.val
    exact image_subset_iff.mpr (hMap.comp hCK)
  have hCut:CutTopology.Line (filledJuliaSet d c) Gi b:=actual_closed_pair_line hd hc
    (by simp only [physicalStrip_eq_angle_ray];exact (hGap i).1.1)
    (by simp only [physicalStrip_eq_angle_ray];exact (hGap i).1.2.1)
  have hCiSub:Ci\{b}⊆Giᶜ:=by
    intro w hw hwG
    have h:w∈filledJuliaSet d c∩Gi:=⟨hKG (hCiK hw.1),hwG⟩
    rw [hCut.2] at h
    exact hw.2 h
  obtain ⟨w,hw,hwS⟩:=hMat i
  have hNCi:IsPreconnected (Ci\{b}):=hNC i.val i.isLt
  refine ⟨⟨w,hw⟩,?_⟩
  have e:=hNCi.subset_connectedComponentIn hw hCiSub
  have he:S=connectedComponentIn Giᶜ w:=connectedComponentIn_eq hwS
  exact Eq.mpr (congrArg (fun S:Set ℂ=>Ci\{b}⊆S) he) e

/-- Any chosen actual adjacent physical ray pair at the satellite
dividing point has genuine little-fill material on both sides, from
ONE connected nontrivial touching child with noncut marked contact.
No noncut hypothesis on other children is needed for this conclusion. -/
theorem actual_every_adjacent_gap_two_sided {d p q:ℕ}
    (hd:2≤d) (hq:2≤q) {c b:ℂ} (hc:c∈multibrotSet d)
    (hp:ExactPeriodicPoint d c b p) (hμ:1<‖cycleMultiplier d c b p‖)
    {a0:ℝ} (ha0:a0∈landingAngles d hd c b)
    (hAP:(phaseAngle a0)^(d^(p*q))=phaseAngle a0)
    (hAM:∀ k,0<k→(phaseAngle a0)^(d^k)=phaseAngle a0→p*q≤k)
    {K C:Set ℂ} (hKG:K⊆filledJuliaSet d c) (hFK:MapsTo ((criticalIter d c)^[p]) K K)
    (hC:IsPreconnected C) (hb:b∈C) (hne:(C\{b}).Nonempty) (hCK:C⊆K)
    (hNC:IsPreconnected (C\{b})) {A B:ℝ}
    (hAB:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1) :
    let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
    let U:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
    let W:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
    (K∩U).Nonempty∧(K∩W).Nonempty := by
  dsimp only
  let Θ:=landingAngles d hd c b
  let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
  let U:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  let W:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
  obtain ⟨L,R,hGap,hInj,hMat,hCov⟩:=actual_assign_satellite_child_material_to_distinct_gaps hd hq hc hp hμ
    ha0 hAP hAM hKG hFK hC hb hne hCK hNC
  obtain ⟨i,hi⟩:=hCov A hAB.1
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.mp hi
  have hG_i:NextGap Θ A (R i+(k:ℝ)):=by
    have e:=nextGap_shift (fun x hx j=>landingAngles_add_int hx j) (hGap i).1 k
    rwa [←hk] at e
  have hB_i:B=R i+(k:ℝ):=by
    rcases lt_trichotomy B (R i+(k:ℝ)) with h|h|h
    · exact (hG_i.2.2.2.2 B hAB.2.1 ⟨hAB.2.2.1,h⟩).elim
    · exact h
    · exact (hAB.2.2.2.2 _ hG_i.2.1 ⟨hG_i.2.2.1,h⟩).elim
  have hSector_i:connectedComponentIn (actualClosedRay hd c (L i) b∪actualClosedRay hd c (R i) b)ᶜ
      (physicalStrip hd c (1,(L i+R i)/2))=U:=by
    have hLi:actualClosedRay hd c (L i) b=actualClosedRay hd c A b:=by
      rw [closedRay_phase_eq,closedRay_phase_eq,hi]
    have hRi:actualClosedRay hd c (R i) b=actualClosedRay hd c B b:=by
      rw [closedRay_phase_eq,closedRay_phase_eq,hB_i,phaseAngle_add_int]
    have hRef:physicalStrip hd c (1,(L i+R i)/2)=physicalStrip hd c (1,(A+B)/2):=by
      rw [hk,hB_i,show (L i+(k:ℝ)+(R i+(k:ℝ)))/2=(L i+R i)/2+k by ring,physical_turn]
    rw [hLi,hRi,hRef]
  have hCsub (i:Fin q):((criticalIter d c)^[p*i.val] '' C)⊆K:=by
    have hMap:MapsTo ((criticalIter d c)^[p*i.val]) K K:=by rw [iterate_mul];exact hFK.iterate i.val
    exact image_subset_iff.mpr (hMap.comp hCK)
  obtain ⟨z,hz,hzS⟩:=hMat i
  have hU: (K∩U).Nonempty:=⟨z,hCsub i hz.1,hSector_i ▸ hzS⟩
  let j:Fin q:=if i.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have hij:i≠j:=by
    intro e
    have e':i.val=j.val:=congrArg Fin.val e
    by_cases h:i.val=0
    · have h1:j.val=1:=by simp [j,h]
      have h01:(0:ℕ)=1:=h.symm.trans (e'.trans h1)
      omega
    · have h0:j.val=0:=by simp [j,h]
      exact h (e'.trans h0)
  have hNe:phaseAngle A≠phaseAngle (L j):=fun he=>hij (hInj (hi.symm.trans he))
  have hOther:=other_adjacent_gap_in_opposite_side hd hc hAB hB1 (hGap j).1 (hGap j).2 hNe
  obtain ⟨w,hw,hwS⟩:=hMat j
  exact ⟨hU,⟨w,hCsub j hw.1,hOther hwS⟩⟩

end GeneralMultibrot.ActualSatelliteChildGapAssignment
