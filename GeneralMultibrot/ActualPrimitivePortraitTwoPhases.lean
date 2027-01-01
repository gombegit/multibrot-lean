/- Primitive (ray period equals point period) complete portrait.
   General-d version of Mukherjee, Rational Parameter Rays of the
   Multibrot Sets, arXiv:1410.6729 Lemma 2.7. Reuses the exact checked
   physical characteristic-neighbor proof of our satellite theorem;
   a third angle forces the two fixed endpoint phases into one orbit,
   which is impossible. -/
module
public import GeneralMultibrot.ActualSatelliteAllPhaseCard
public import GeneralMultibrot.ActualSatellitePortraitTransitive
public import GeneralMultibrot.ActualFullWakeNarrowReturn
public import GeneralMultibrot.ActualNarrowConnectivityChain
public import GeneralMultibrot.ActualCharacteristicParameterWakeGeneral
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.CyclicAdjacentTransitivity
open GeneralMultibrot.ActualCharacteristicAdjacentTransfer GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.DegreeOneCyclicPeriod GeneralMultibrot.ExpandingLiftFiniteFibers
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualCharacteristicSector
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.UnbrokenPeriodicProfile
noncomputable section
open GeneralMultibrot.ActualSatellitePortraitTransitive
open GeneralMultibrot.ActualSatelliteAllPhaseCard GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualCharacteristicGapWidth
namespace GeneralMultibrot.ActualPrimitivePortraitTwoPhases
set_option maxHeartbeats 2200000


theorem actual_primitive_characteristic_two_phases {d p:ℕ} (hd:2≤d)
    {c x:ℂ} (hc:c∈multibrotSet d) (hp:ExactPeriodicPoint d c x p)
    (hμ:cycleMultiplier d c x p≠0) {A B:ℝ}
    (hA:A∈landingAngles d hd c x) (hB:B∈landingAngles d hd c x) (hAB:A < B) (hB1:B < A+1)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hAM:∀k:ℕ,0 < k → (phaseAngle A)^(d^k)=phaseAngle A → p≤k)
    (hcU:c∈gapSector hd c x A B)
    (hMin:∀i:ℕ,∀s t:ℝ,s∈landingAngles d hd c (orbitPoint d c x i)→
      t∈landingAngles d hd c (orbitPoint d c x i)→s < t→t < s+1→B-A≤t-s)
    (hEx:∀i:ℕ,∀s∈landingAngles d hd c (orbitPoint d c x i),s∉Ioo A B)
    (hAvoid:∀i:ℕ,∀s∈landingAngles d hd c (orbitPoint d c x i),
      Disjoint (actualClosedRay hd c s (orbitPoint d c x i)) (gapSector hd c x A B)) :
    ∀v∈landingAngles d hd c x,phaseAngle v=phaseAngle A∨phaseAngle v=phaseAngle B := by
  let q:ℕ:=1
  let Θ:=landingAngles d hd c x
  let D:=d^p
  have hD:1 < D := one_lt_pow₀ (by omega:1 < d) hp.1.ne'
  have hDp:0 < D := by omega
  have hq0:0 < q := by decide
  have hFix:orbitPoint d c x p=x := hp.periodic.2
  have hI:NextGap Θ A B := ⟨hA,hB,hAB,hB1.le,fun z hz=>hEx 0 z hz⟩
  have hdδ:0 < B-A := sub_pos.mpr hAB
  have hMinGap:∀s t,NextGap Θ s t→B-A≤t-s := by
    intro s t hG
    by_cases hh:t < s+1
    · exact hMin 0 s t hG.1 hG.2.1 hG.2.2.1 hh
    · have he:=le_antisymm hG.2.2.2.1 (le_of_not_gt hh)
      linarith
  obtain ⟨H,hH,hMono,hAdd⟩:=exists_actual_order_lift hd hc hFix hμ
  have hMap:MapsTo H Θ Θ := fun t ht=>(hH t ht).1
  have hShift:∀x∈Θ,∀k:ℤ,x+k∈Θ := fun _ hx k=>landingAngles_add_int hx k
  have hCong:∀t∈Θ,∃k:ℤ,H t=(D:ℝ)*t+k := by
    intro t ht
    simpa only [D,Nat.cast_pow] using (hH t ht).2
  have hP:phaseAngle (((D^q:ℕ):ℝ)*A)=phaseAngle A := by
    rw [phaseAngle_pow,show D^q=d^p from by simp [D,q],hAP]
  obtain ⟨k,hk⟩:=iterate_phase_congruence hMap hCong q hA
  obtain ⟨l,hl⟩:=phaseAngle_eq_iff.1 hP
  let K:ℤ:=k+l
  have hAnchor:H^[q] A=A+(K:ℝ) := by
    rw [hk,show (D:ℝ)^q*A=A+l from by exact_mod_cast hl]
    dsimp [K];push_cast;ring
  have hFixLift:∀t∈Θ,H^[q] t=t+(K:ℝ) := fun t ht=>phase_period_transfer_no_presumed_period hD hMap hMono hShift hAdd hCong hA ht hq0 hAnchor
  let den:ℝ:=(D:ℝ)^q-1
  have hden:0 < den := by dsimp [den];exact sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast hD) hq0.ne')
  have hLattice:∀x∈Θ,∃j:ℤ,x=(j:ℝ)/den := by
    intro t ht
    obtain ⟨j,hj⟩ := iterate_phase_congruence hMap hCong q ht
    have he:=hFixLift t ht
    rw [hj] at he
    refine ⟨K-j,(eq_div_iff hden.ne').2 ?_⟩
    dsimp [den];push_cast;linear_combination he
  by_cases hTwo:∀t∈Θ,phaseAngle t=phaseAngle A ∨ phaseAngle t=phaseAngle B
  · exact hTwo
  · exfalso
    push_neg at hTwo
    obtain ⟨t,ht,htA,htB⟩:=hTwo
    obtain ⟨k',hkA,hk1⟩ := normalize_angle_interval A t
    let T:=t+(k':ℝ)
    have hT:T∈Θ := hShift t ht k'
    have hTA:A < T := by
      apply lt_of_le_of_ne hkA
      intro he
      have hh:phaseAngle t=phaseAngle A := by rw [he];exact (phaseAngle_add_int t k').symm
      exact htA hh
    have hTB:B < T := by
      by_contra! he
      rcases he.eq_or_lt with he|he
      · exact htB ((phaseAngle_add_int t k').symm.trans (congrArg phaseAngle he))
      · exact hI.2.2.2.2 T hT ⟨hTA,he⟩
    obtain ⟨a,hL⟩:=previousGap_exists_lattice hden hShift hLattice hA
    obtain ⟨b,hR⟩:=nextGap_exists_lattice hden hShift hLattice hB
    have hbT:b≤T := by
      by_contra! he
      exact hR.2.2.2.2 T hT ⟨hTB,he⟩
    have hT1:T-1∈Θ := by simpa [sub_eq_add_neg] using hShift T hT (-1:ℤ)
    have haT:T-1≤a := by
      by_contra! he
      exact hL.2.2.2.2 (T-1) hT1 ⟨he,by change T < A+1 at hk1;linarith⟩
    have hOrder:b≤a+1 := by linarith
    obtain ⟨r,hr,hMove⟩:=actual_characteristic_maps_to_neighbor hd hc hp hμ hI hB1 hL hR hOrder hcU hMin hEx hAvoid
    have hPhaseIter (r:ℕ) (s:ℝ) (hs:s∈Θ):phaseAngle (H^[r] s)=(phaseAngle s)^(D^r) := by
      obtain ⟨l,hl⟩ := iterate_phase_congruence hMap hCong r hs
      rw [hl,phaseAngle_add_int,←Nat.cast_pow,phaseAngle_pow]
    have hDpow:D^r=d^(p*r) := (pow_mul d p r).symm
    have hMove':phaseAngle (H^[r] A)=phaseAngle B ∨ phaseAngle (H^[r] B)=phaseAngle A := by
      rcases hMove with h|h
      · exact Or.inr ((hPhaseIter _ _ hB).trans (hDpow.symm ▸ h.2))
      · exact Or.inl ((hPhaseIter _ _ hA).trans (hDpow.symm ▸ h.1))
    have hFixed (r:ℕ) (t:ℝ) (ht: t∈Θ):phaseAngle (H^[r] t)=phaseAngle t:=by
      induction r with
      | zero=>rfl
      | succ r ih=>
        rw [iterate_succ_apply' H r t]
        have he:=hFixLift (H^[r] t) (hMap.iterate r ht)
        change H^[1] (H^[r] t)=H^[r] t+(K:ℝ) at he
        rw [iterate_one] at he
        rw [he,phaseAngle_add_int]
        exact ih
    have hne:=phaseAngle_ne_of_strict_turn hAB hB1
    rcases hMove' with h|h
    · exact hne ((hFixed r A hA).symm.trans h)
    · exact hne (((hFixed r B hB).symm.trans h).symm)


end GeneralMultibrot.ActualPrimitivePortraitTwoPhases

namespace GeneralMultibrot.ActualPrimitivePortraitTwoPhases

/-- Exactly two actual landed phases at the nontrivial primitive
characteristic point, not merely a selected two-ray subset. -/
theorem actual_primitive_characteristic_phase_count {d p:ℕ}(hd:2≤d)
    {c x:ℂ}(hc:c∈multibrotSet d)(hp:ExactPeriodicPoint d c x p)
    (hμ:cycleMultiplier d c x p≠0) {A B:ℝ}
    (hA:A∈landingAngles d hd c x)(hB:B∈landingAngles d hd c x)(hAB:A < B)(hB1:B < A+1)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hAM:∀k:ℕ,0 < k→(phaseAngle A)^(d^k)=phaseAngle A→p≤k)
    (hcU:c∈gapSector hd c x A B)
    (hMin:∀i:ℕ,∀s t:ℝ,s∈landingAngles d hd c (orbitPoint d c x i)→
      t∈landingAngles d hd c (orbitPoint d c x i)→s < t→t < s+1→B-A≤t-s)
    (hEx:∀i:ℕ,∀s∈landingAngles d hd c (orbitPoint d c x i),s∉Ioo A B)
    (hAvoid:∀i:ℕ,∀s∈landingAngles d hd c (orbitPoint d c x i),
      Disjoint (actualClosedRay hd c s (orbitPoint d c x i)) (gapSector hd c x A B)):
    Nat.card (actualLandedPhases d hd c x)=2:=by
  have hTwo:=actual_primitive_characteristic_two_phases hd hc hp hμ hA hB hAB hB1 hAP hAM hcU hMin hEx hAvoid
  let Θ:=actualLandedPhases d hd c x
  have hEq:Θ={phaseAngle A,phaseAngle B}:=by
    ext u
    simp only [mem_insert_iff,mem_singleton_iff]
    constructor
    · intro hu
      obtain ⟨t,ht⟩:=exists_real_angle hu.1
      have htL:t∈landingAngles d hd c x:=by
        change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle t)) (𝓝[>] 0) (𝓝 x)
        rw [ht];exact hu.2
      have hh:=hTwo t htL
      rwa [ht] at hh
    · rintro (rfl|rfl)
      · exact ⟨norm_phaseAngle A,hA⟩
      · exact ⟨norm_phaseAngle B,hB⟩
  change Nat.card Θ=2
  rw [Nat.card_coe_set_eq,hEq,ncard_pair (phaseAngle_ne_of_strict_turn hAB hB1)]

/-- Two distinct period-p rays at a repelling exact-period-p
orbit imply exactly two actual rays at every orbit point. This is
the primitive analogue of the verified satellite all-phase count. -/
theorem actual_primitive_orbit_phase_count {d p:ℕ}(hd:2≤d)
    {c x:ℂ}(hc:c∈multibrotSet d)(hp:ExactPeriodicPoint d c x p)
    (hμ:1 < ‖cycleMultiplier d c x p‖){A B:ℝ}
    (hA:A∈landingAngles d hd c x)(hB:B∈landingAngles d hd c x)(hAB:phaseAngle A≠phaseAngle B)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hAM:∀k:ℕ,0 < k→(phaseAngle A)^(d^k)=phaseAngle A→p≤k):
    ∀j:ℕ,Nat.card (actualLandedPhases d hd c (orbitPoint d c x j))=2:=by
  have hμ0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hμ).ne')
  obtain ⟨i,hi,a,b,_,_,haB,hb1,hA',hB',hAper,hBper,hAmin,hfix,hRep,hcU,hMin,hEx,hAvoid⟩:=
    actual_repelling_characteristic_sector hd hc hp hμ hp.1 hA hB hAB hAP hAM
  let y:=orbitPoint d c x i
  have hy:=exact_periodic_shift hp i
  have hμy:cycleMultiplier d c y p≠0:=by dsimp [y];rwa [cycleMultiplier_periodic_shift hp.periodic]
  have hCardY:=actual_primitive_characteristic_phase_count hd hc hy hμy hA' hB' haB hb1 hAper hAmin hcU hMin
    (fun j t ht=>(hEx j t ht).1) (fun j t ht=>(hEx j t ht).2)
  obtain ⟨e,_⟩:=actual_landed_phases_equiv_for_orbit hd hp.1 hc hp hμ0 hA hAP hAM hi.le
  have hCardX:=(Nat.card_congr e).trans hCardY
  intro j
  have hj:j%p < p:=Nat.mod_lt _ hp.1
  obtain ⟨e',_⟩:=actual_landed_phases_equiv_for_orbit hd hp.1 hc hp hμ0 hA hAP hAM hj.le
  rw [orbitPoint_mod_period hp.periodic j]
  exact (Nat.card_congr e').symm.trans hCardX

lemma exact_pair_of_card_two {Θ:Set ℂ}{u v:ℂ}
    (hCard:Nat.card Θ=2)(hu:u∈Θ)(hv:v∈Θ)(hne:u≠v):Θ={u,v}:=by
  have hF:Θ.Finite:=Set.finite_coe_iff.1 (Nat.finite_of_card_ne_zero (by rw [hCard];omega))
  have hSub:({u,v}:Set ℂ)⊆Θ:=by
    intro z hz
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact hu
    · exact hv
  have hCard':Θ.ncard=2:=by simpa only [Nat.card_coe_set_eq] using hCard
  exact (eq_of_subset_of_ncard_le hSub (by rw [hCard',ncard_pair hne]) hF).symm

/-- Complete primitive orbit portraits agree at two actual
repelling parameters if their same two primitive characteristic
endpoints land together. No transitive q-cycle argument is used. -/
theorem actual_primitive_full_orbit_angles_eq {d p:ℕ}(hd:2≤d)
    {a b x y:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (hx:ExactPeriodicPoint d a x p)(hy:ExactPeriodicPoint d b y p)
    (hRep:1 < ‖cycleMultiplier d a x p‖)(hRep':1 < ‖cycleMultiplier d b y p‖)
    {A B:ℝ}(hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hA':A∈landingAngles d hd b y)(hB':B∈landingAngles d hd b y)
    (hne:phaseAngle A≠phaseAngle B)(hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hAM:∀k:ℕ,0 < k→(phaseAngle A)^(d^k)=phaseAngle A→p≤k):
    ∀j:ℕ,landingAngles d hd a (orbitPoint d a x j)=landingAngles d hd b (orbitPoint d b y j):=by
  have hMu:cycleMultiplier d a x p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hRep).ne')
  have hCardA:=actual_primitive_orbit_phase_count hd ha hx hRep hA hB hne hAP hAM
  have hCardB:=actual_primitive_orbit_phase_count hd hb hy hRep' hA' hB' hne hAP hAM
  intro j
  let X:=actualLandedPhases d hd a (orbitPoint d a x j)
  let Y:=actualLandedPhases d hd b (orbitPoint d b y j)
  let u:ℂ:=(phaseAngle A)^(d^j)
  let v:ℂ:=(phaseAngle B)^(d^j)
  have huX:u∈X:=⟨by simp [u,norm_pow,norm_phaseAngle],image_ray_lands hd (globalChart d hd) ha (norm_phaseAngle A) j hA⟩
  have hvX:v∈X:=⟨by simp [v,norm_pow,norm_phaseAngle],image_ray_lands hd (globalChart d hd) ha (norm_phaseAngle B) j hB⟩
  have huY:u∈Y:=⟨by simp [u,norm_pow,norm_phaseAngle],image_ray_lands hd (globalChart d hd) hb (norm_phaseAngle A) j hA'⟩
  have hvY:v∈Y:=⟨by simp [v,norm_pow,norm_phaseAngle],image_ray_lands hd (globalChart d hd) hb (norm_phaseAngle B) j hB'⟩
  have hUV:u≠v:=fun he=>hne (landing_power_injective hd (globalChart d hd) ha
    (periodic_orbit_nonzero_multiplier hd hx.periodic hMu j)
    (norm_phaseAngle A) (norm_phaseAngle B) hA hB he)
  have hEq:X=Y:=(exact_pair_of_card_two (hCardA j) huX hvX hUV).trans
    (exact_pair_of_card_two (hCardB j) huY hvY hUV).symm
  ext t
  constructor
  · intro ht
    have h:phaseAngle t∈X:=⟨norm_phaseAngle t,ht⟩
    have h':phaseAngle t∈Y:=hEq ▸ h
    exact h'.2
  · intro ht
    have h:phaseAngle t∈Y:=⟨norm_phaseAngle t,ht⟩
    have h':phaseAngle t∈X:=hEq.symm ▸ h
    exact h'.2

end GeneralMultibrot.ActualPrimitivePortraitTwoPhases

open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualWakeFullMarkBranch GeneralMultibrot.ActualWakeHyperbolicSupport
open GeneralMultibrot.ActualWakeSatelliteCharacteristic GeneralMultibrot.ActualWakeNarrowCopyReturn
open GeneralMultibrot.ActualNarrowCopyReturn GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualNarrowSampleComponent
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.ParameterRaysCore GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPrimitivePortraitTwoPhases
namespace GeneralMultibrot.ActualPrimitiveFullWakeNarrowReturn
set_option maxHeartbeats 2200000

/-- Exact actual full characteristic marks throughout the true open
wake, even on other parabolic boundaries of the higher-period
component. -/
theorem actual_wake_primitive_characteristic_full {d p:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x r:ℂ}(ha:a∈multibrotSet d)(hx:ExactPeriodicPoint d a x p)
    (hRep:1 < ‖cycleMultiplier d a x p‖)
    {A B:ℝ}(hAB:A < B)(hB1:B < A+1)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hBP:(phaseAngle B)^(d^p)=phaseAngle B)
    (hAM:∀j:ℕ,0 < j→(phaseAngle A)^(d^j)=phaseAngle A→p≤j)
    (hMin:∀j:ℕ,∀α β,α∈landingAngles d hd a (orbitPoint d a x j)→
      β∈landingAngles d hd a (orbitPoint d a x j)→α < β→β < α+1→B-A≤β-α)
    (hEx:∀j:ℕ,∀α∈landingAngles d hd a (orbitPoint d a x j),α∉Ioo A B)
    (hrA:PeriodicLanded E r (phaseAngle A))(hrB:PeriodicLanded E r (phaseAngle B))
    (haW:a∈Wake E A B r (parameterStrip E (1,(A+B)/2)))
    (hW:let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d p⊆repellingColandingLocus d hd p (phaseAngle A) (phaseAngle B))
    {c:ℂ}(hc:c∈multibrotSet d)
    (hcW:c∈Wake E A B r (parameterStrip E (1,(A+B)/2))):
    ∃y:ℂ,ExactPeriodicPoint d c y p∧1 < ‖cycleMultiplier d c y p‖∧
      A∈landingAngles d hd c y∧B∈landingAngles d hd c y∧
      (∀j:ℕ,landingAngles d hd a (orbitPoint d a x j)=landingAngles d hd c (orbitPoint d c y j))∧
      c∈gapSector hd c y A B∧
      (∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),α∉Ioo A B)∧
      (∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),
        Disjoint (actualClosedRay hd c α (orbitPoint d c y j)) (gapSector hd c y A B)):=by
  have hn:0 < p:=hx.1
  let G:=Cut E A B r
  let U:=Wake E A B r (parameterStrip E (1,(A+B)/2))
  have hLine:CutTopology.Line (multibrotSet d) G r:=by
    unfold G Cut
    rw [completed_parameterRay_eq hd E,completed_parameterRay_eq hd E,strip_zero_phaseAngle,strip_zero_phaseAngle]
    exact actual_ray_pair_line hd E (norm_phaseAngle A) (norm_phaseAngle B) hrA.2.2 hrB.2.2
  have hUo:IsOpen U:=hLine.1.isOpen_compl.connectedComponentIn
  have hUc:IsPreconnected U:=isPreconnected_connectedComponentIn
  have hUT':U\parabolicReturnParameters d p⊆repellingColandingLocus d hd p (phaseAngle B) (phaseAngle A):=by
    intro z hz
    obtain ⟨hU,hV,b,hb,hm,hbA,hbB⟩:=hW hz
    exact ⟨hV,hU,b,hb,hm,hbB,hbA⟩
  have hAL':Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) a (phaseAngle A) p) (𝓝[>] 0) (𝓝 x):=by
    rw [show actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) a (phaseAngle A) p=
      rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle A) from by funext t;rw [actualPeriodicRay,dite_eq_left ha]]
    exact hA
  have hBL':Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) a (phaseAngle B) p) (𝓝[>] 0) (𝓝 x):=by
    rw [show actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) a (phaseAngle B) p=
      rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle B) from by funext t;rw [actualPeriodicRay,dite_eq_left ha]]
    exact hB
  obtain ⟨Y,hYa,hYx,hYs⟩:=actual_wake_full_mark_period_consistent hd E hE (norm_phaseAngle A) hn hAP
    hUo hUc hW haW hx hAL'
  obtain ⟨Z,hZa,hZx,hZs⟩:=actual_wake_full_mark_period_consistent hd E hE (norm_phaseAngle B) hn hBP
    hUo hUc hUT' haW hx hBL'
  have hCommon:EqOn Y Z U:=continuous_periodic_marks_agree hUo hUc hYa.continuousOn hZa.continuousOn
    (fun c hc=>(hYs c hc).1.periodic.2)
    (fun c hc=>(hZs c hc).1.periodic.2)
    (fun c hc=>by intro he;have h:=(hYs c hc).2.1;rw [he,norm_one] at h;exact (lt_irrefl _ h)) haW (hYx.trans hZx.symm)
  let y:=Y c
  have hy:ExactPeriodicPoint d c y p:=(hYs c hcW).1
  have hRepN:1 < ‖cycleMultiplier d c y p‖:=(hYs c hcW).2.1
  have hyA:A∈landingAngles d hd c y:=by
    have h:=(hYs c hcW).2.2
    rw [show actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c (phaseAngle A) p=
      rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle A) from by funext t;rw [actualPeriodicRay,dite_eq_left hc]] at h
    exact h
  have hyB:B∈landingAngles d hd c y:=by
    have h:=(hZs c hcW).2.2
    rw [←hCommon hcW,show actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c (phaseAngle B) p=
      rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle B) from by funext t;rw [actualPeriodicRay,dite_eq_left hc]] at h
    exact h
  have hμ:1 < ‖cycleMultiplier d c y p‖:=hRepN
  have hEqAngles:=actual_primitive_full_orbit_angles_eq hd ha hc hx hy hRep hμ hA hB hyA hyB
    (phaseAngle_ne_of_strict_turn hAB hB1) hAP hAM
  have hCMin(j:ℕ)(α β:ℝ)(hα:α∈landingAngles d hd c (orbitPoint d c y j))
      (hβ:β∈landingAngles d hd c (orbitPoint d c y j))(hαβ:α < β)(hβ1:β < α+1):B-A≤β-α:=
    hMin j α β ((hEqAngles j).symm ▸ hα) ((hEqAngles j).symm ▸ hβ) hαβ hβ1
  have hCEx(j:ℕ)(α:ℝ)(hα:α∈landingAngles d hd c (orbitPoint d c y j)):α∉Ioo A B:=
    hEx j α ((hEqAngles j).symm ▸ hα)
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hyA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hyB
  have hApproach:=actual_sector_isPreconnectedApproachAt hd hc hAB hB1 hAL hBL
  have hmu0:cycleMultiplier d c y p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hμ).ne')
  have hC:=shortest_gap_critical_value_and_exclusion hd hc hy hmu0 (i:=0) hy.1 hAB hB1
    (by rw [orbitPoint_zero];exact hyA) (by rw [orbitPoint_zero];exact hyB) hCMin hCEx (by simpa only [orbitPoint_zero] using hApproach)
  exact ⟨y,hy,hμ,hyA,hyB,hEqAngles,by simpa only [gapSector,orbitPoint_zero] using hC.1,hCEx,by simpa only [gapSector,orbitPoint_zero] using hC.2⟩

/-- Actual genuine return on the full survivor-copy locus, off the root. -/
theorem actual_wake_primitive_narrow_copy_full_returns {d p:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x r:ℂ}(ha:a∈multibrotSet d)(hx:ExactPeriodicPoint d a x p)
    (hRep:1 < ‖cycleMultiplier d a x p‖)
    {A B:ℝ}(hAB:A < B)(hB1:B < A+1)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hBP:(phaseAngle B)^(d^p)=phaseAngle B)
    (hAM:∀j:ℕ,0 < j→(phaseAngle A)^(d^j)=phaseAngle A→p≤j)
    (hMin:∀j:ℕ,∀α β,α∈landingAngles d hd a (orbitPoint d a x j)→
      β∈landingAngles d hd a (orbitPoint d a x j)→α < β→β < α+1→B-A≤β-α)
    (hEx:∀j:ℕ,∀α∈landingAngles d hd a (orbitPoint d a x j),α∉Ioo A B)
    (hrA:PeriodicLanded E r (phaseAngle A))(hrB:PeriodicLanded E r (phaseAngle B))
    (haW:a∈Wake E A B r (parameterStrip E (1,(A+B)/2)))
    (hW:let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d p⊆repellingColandingLocus d hd p (phaseAngle A) (phaseAngle B)):
    ∀c∈actualNarrowCopy hd E p A B r, c≠r→
      ∃ y:ℂ,ExactPeriodicPoint d c y p∧1 < ‖cycleMultiplier d c y p‖∧
      A∈landingAngles d hd c y∧B∈landingAngles d hd c y∧
      (∀j:ℕ,landingAngles d hd a (orbitPoint d a x j)=landingAngles d hd c (orbitPoint d c y j))∧
      c∈gapSector hd c y A B∧
      ∃ L:LittleReturn d c p,
        L.U=connectedComponentIn (((criticalIter d c)^[p])⁻¹' L.V) 0∧
        IsPreconnected L.V∧Bornology.IsBounded L.V∧IsPreconnected L.Vᶜ∧
        (∀z∈L.U,∀ i:ℕ,0 < i→i < p→(criticalIter d c)^[i] z≠0)∧
        (0:ℂ)∈littleFill L∧y∈criticalIter d c '' littleFill L∧
        c∈criticalIter d c '' littleFill L∧
        IsPreconnected (criticalIter d c '' littleFill L)∧
        IsPreconnected ((criticalIter d c '' littleFill L)\{y})∧
        (criticalIter d c '' littleFill L)⊆closure (gapSector hd c y A B):=by
  have hn:0 < p:=hx.1
  intro c hc hne
  obtain ⟨hcM,hcW,hOrb⟩:c∈multibrotSet d∧c∈Wake E A B r (parameterStrip E (1,(A+B)/2))∧
      (∀k:ℕ,criticalOrbit d c (p*k+1)∈closure (narrowPuzzle hd c p A B)):=⟨hc.1,hc.2.resolve_left hne⟩
  obtain ⟨y,hy,hyRep,hyA,hyB,hSame,hcS,hyEx,hyAvoid⟩:=
    actual_wake_primitive_characteristic_full hd E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx
      hrA hrB haW hW hcM hcW
  have hFix:(criticalIter d c)^[p] y=y:=hy.periodic.2
  have hRepN:1 < ‖cycleMultiplier d c y p‖:=hyRep
  let t:=narrowSample hd c p A B
  let F:=(criticalIter d c)^[p]
  let W:=connectedComponentIn (F⁻¹' (sectorBelow hd c A B 1 y)) t
  have ht: F t∈sectorBelow hd c A B 1 y:=actual_narrow_sample_in_raw_source hd hcM hAB hB1 hyA hyB hAP
  have hCon:y∈closure W:=actual_narrow_sample_contacts_mark hd hcM hAB hB1 one_pos hyA hyB hAP (a:=t)
    (mem_connectedComponentIn ht)
  have hEq:narrowPuzzle hd c p A B=W:=actual_narrow_puzzle_eq_raw_component hd hcM hAB hB1 hyA hyB hAP
  have hRec(k:ℕ):F^[k] c∈closure W:=by
    have he:F^[k] c=criticalOrbit d c (p*k+1):=by
      change ((criticalIter d c)^[p])^[k] c=(criticalIter d c)^[p*k+1] 0
      rw [←iterate_mul,iterate_succ_apply,criticalIter_zero (by omega:d>0)]
    rw [he,←hEq]
    exact hOrb k
  obtain ⟨L,hLU,hLc,hLb,hLf,hSkip,h0,hyL,hcL,hC,hC',hSide,_,_⟩:=
    actual_characteristic_return_from_marked_orbit_with_survivors hd hn hcM hAB hB1 one_pos hyA hyB hAP hAM
      hFix hRepN hcS hyEx hyAvoid hCon hRec
  exact ⟨y,hy,hyRep,hyA,hyB,hSame,hcS,L,hLU,hLc,hLb,hLf,hSkip,h0,hyL,hcL,hC,hC',hSide⟩

end GeneralMultibrot.ActualPrimitiveFullWakeNarrowReturn

open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowConnectivityComplete GeneralMultibrot.ActualNarrowExteriorChartAgreement
open GeneralMultibrot.ActualNarrowGateCore GeneralMultibrot.ActualPrimitiveFullWakeNarrowReturn
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.PreperiodicParameterLanding GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ActualCharacteristicParameterWake
namespace GeneralMultibrot.ActualPrimitiveNarrowConnected
set_option maxHeartbeats 2200000

/-- All true actual primitive narrow-copy points form one compact
connected parameter subset for every integer degree d≥2. This
uses the verified actual full old characteristic profile and
genuine parabolic primitive root, not a straightening map. -/
theorem actual_primitive_narrow_copy_connected {d p:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x r:ℂ}(ha:a∈multibrotSet d)(hx:ExactPeriodicPoint d a x p)
    (hRep:1 < ‖cycleMultiplier d a x p‖)
    {A B:ℝ}(hAB:A < B)(hB1:B < A+1)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hBP:(phaseAngle B)^(d^p)=phaseAngle B)
    (hAM:∀j:ℕ,0 < j→(phaseAngle A)^(d^j)=phaseAngle A→p≤j)
    (hMin:∀j:ℕ,∀α β,α∈landingAngles d hd a (orbitPoint d a x j)→
      β∈landingAngles d hd a (orbitPoint d a x j)→α < β→β < α+1→B-A≤β-α)
    (hEx:∀j:ℕ,∀α∈landingAngles d hd a (orbitPoint d a x j),α∉Ioo A B)
    (hrA:PeriodicLanded E r (phaseAngle A))(hrB:PeriodicLanded E r (phaseAngle B))
    (haW:a∈Wake E A B r (parameterStrip E (1,(A+B)/2)))
    (hW:let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d p⊆repellingColandingLocus d hd p (phaseAngle A) (phaseAngle B))
    (hRoot:∃N:ℕ,0 < N∧∃b:ℂ,orbitPoint d r b N=b∧cycleMultiplier d r b N=1):
    IsCompact (actualNarrowCopy hd E p A B r)∧IsConnected (actualNarrowCopy hd E p A B r):=by
  let E':=canonicalExteriorData d hd
  have hE':∀c,E'.chart c=parameterPhi d hd c:=canonicalExteriorData_eq d hd
  have hA':Tendsto (ParameterRaysCore.rayPt E' (phaseAngle A)) (𝓝[>]0) (𝓝 r):=by
    apply hrA.2.2.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact actual_exterior_ray_data_agree hd E E' hE hE' (norm_phaseAngle A) ht
  have hB':Tendsto (ParameterRaysCore.rayPt E' (phaseAngle B)) (𝓝[>]0) (𝓝 r):=by
    apply hrB.2.2.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact actual_exterior_ray_data_agree hd E E' hE hE' (norm_phaseAngle B) ht
  have hWake:Wake E A B r (parameterStrip E (1,(A+B)/2))=
      Wake E' A B r (parameterStrip E' (1,(A+B)/2)):=by
    unfold Wake Cut
    rw [actual_closed_ray_data_agree hd E E' hE hE' A r,
      actual_closed_ray_data_agree hd E E' hE hE' B r,
      actual_parameter_strip_data_agree hd E E' hE hE' (t:=1) (θ:=(A+B)/2) one_pos]
  have hn:0 < p:=hx.1
  have hGate:∀c∈multibrotSet d,c∈Wake E' A B r (parameterStrip E' (1,(A+B)/2))→
      ∃y:ℂ,∃P V:Set ℂ,Gate (n:=p) hd c y A B 1 P V∧1 < ‖cycleMultiplier d c y p‖:=by
    intro c hc hcW
    obtain ⟨y,hy,hyRep,hyA,hyB,hSame,hcS,hyEx,hyAvoid⟩:=
      actual_wake_primitive_characteristic_full hd E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx hrA hrB haW hW hc (hWake.symm ▸ hcW)
    have hFix:orbitPoint d c y p=y:=hy.periodic.2
    have hRepN:1 < ‖cycleMultiplier d c y p‖:=hyRep
    obtain ⟨P,V,G⟩:=actual_gate_exists hd hn hc hAB hB1 one_pos hyA hyB hAP hAM hFix hRepN hcS hyEx hyAvoid
    exact ⟨y,P,V,G,hRepN⟩
  have haW':a∈Wake E' A B r (parameterStrip E' (1,(A+B)/2)):=hWake ▸ haW
  obtain ⟨y,P,V,G₀,_⟩:=hGate a ha haW'
  have hφA:phaseAngle ((d:ℝ)^p*A)=phaseAngle A:=by rw [←Nat.cast_pow,phaseAngle_pow];exact hAP
  have hφB:phaseAngle ((d:ℝ)^p*B)=phaseAngle B:=by rw [←Nat.cast_pow,phaseAngle_pow];exact hBP
  obtain ⟨jA,hjA⟩:=phaseAngle_eq_iff.1 hφA
  obtain ⟨jB,hjB⟩:=phaseAngle_eq_iff.1 hφB
  have h:=actual_narrow_copy_connected_from_gate_profile hd G₀ hRoot hA' hB' haW' hGate hjA hjB
  rw [actual_narrow_locus_data_agree hd E E' hE hE' p A B r]
  exact h

end GeneralMultibrot.ActualPrimitiveNarrowConnected

namespace GeneralMultibrot.ActualPrimitiveNarrowConnected
open GeneralMultibrot.ActualCharacteristicParameterWakeGeneral

/-- Every actual nontrivial primitive repelling portrait determines
a genuine compact connected narrow-copy locus with its actual
parameter-ray root. The characteristic pair and parameter wake
are constructed rather than supplied as hypotheses. No claim is
made yet concerning its diameter or completeness as a tuning locus. -/
theorem actual_primitive_portrait_compact_connected_copy {d p:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x:ℂ}(ha:a∈multibrotSet d)(hx:ExactPeriodicPoint d a x p)
    (hRep:1 < ‖cycleMultiplier d a x p‖)
    {θ θ':ℝ}(hθ:θ∈landingAngles d hd a x)(hθ':θ'∈landingAngles d hd a x)
    (hneq:phaseAngle θ≠phaseAngle θ')
    (hθper:(phaseAngle θ)^(d^p)=phaseAngle θ)
    (hθmin:∀j:ℕ,0 < j→(phaseAngle θ)^(d^j)=phaseAngle θ→p≤j):
    ∃i < p,∃ A B:ℝ,∃ r∈multibrotSet d,
      A < B∧B < A+1∧
      A∈landingAngles d hd a (orbitPoint d a x i)∧
      B∈landingAngles d hd a (orbitPoint d a x i)∧
      PeriodicLanded E r (phaseAngle A)∧PeriodicLanded E r (phaseAngle B)∧
      a∈Wake E A B r (parameterStrip E (1,(A+B)/2))∧
      IsCompact (actualNarrowCopy hd E p A B r)∧IsConnected (actualNarrowCopy hd E p A B r):=by
  obtain ⟨i,hi,A,B,_,_,hAB,hB1,hA,hB,hAP,hBP,hAM,hFix,hMu,hcU,hMin,hEx,hAvoid⟩:=
    actual_repelling_characteristic_sector hd ha hx hRep hx.1 hθ hθ' hneq hθper hθmin
  let y:=orbitPoint d a x i
  have hy:ExactPeriodicPoint d a y p:=exact_periodic_shift hx i
  have hExcluded:∀j:ℕ,∀α∈landingAngles d hd a (orbitPoint d a y j),α∉Ioo A B:=
    fun j α hα=>(hEx j α hα).1
  obtain ⟨r,hr,hrP,hrA,hrB,haW,hW⟩:=
    actual_shortest_portrait_parameter_wake_general hd E hE ha hAB hB1 hx.1 hA hB hAP hBP hFix hMu hMin hExcluded
  obtain ⟨b,hb,hbMu⟩:=hrP
  have hRoot:∃N:ℕ,0 < N∧∃b:ℂ,orbitPoint d r b N=b∧cycleMultiplier d r b N=1:=
    ⟨p,hx.1,b,hb.2,hbMu⟩
  have hLA:PeriodicLanded E r (phaseAngle A):=⟨norm_phaseAngle A,⟨p,hx.1,hAP⟩,hrA⟩
  have hLB:PeriodicLanded E r (phaseAngle B):=⟨norm_phaseAngle B,⟨p,hx.1,hBP⟩,hrB⟩
  have hN:=actual_primitive_narrow_copy_connected hd E hE ha hy hMu hAB hB1 hA hB hAP hBP hAM hMin hExcluded hLA hLB haW hW hRoot
  exact ⟨i,hi,A,B,r,hr,hAB,hB1,hA,hB,hLA,hLB,haW,hN.1,hN.2⟩

end GeneralMultibrot.ActualPrimitiveNarrowConnected
