/-
Private general-degree Multibrot. There is at most one actual
repelling dividing FIXED point of a connected unicritical polynomial.
Real complete characteristic ray pairs and their complementary
critical gaps, not a count of formal fixed angles, prove uniqueness.
This closes the branch-selection canonicity in recursive satellite
or non-satellite critical itinerary classification.
-/
module
public import GeneralMultibrot.ActualFixedPointsCriticalGap
public import GeneralMultibrot.ActualFixedCharacteristicSectorDiagram
public import GeneralMultibrot.ActualCharacteristicSector
public import GeneralMultibrot.ActualFixedRayUniqueness
public import GeneralMultibrot.RepellingAccessFinish
public import GeneralMultibrot.ActualOldStarMarks
public import GeneralMultibrot.ActualOldCriticalGate

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.ActualFixedPointsCriticalGap GeneralMultibrot.ActualFixedCharacteristicSectorDiagram
open GeneralMultibrot.ActualCharacteristicSector GeneralMultibrot.ActualFixedRayUniqueness
open GeneralMultibrot.RepellingAccessibility GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualCharacteristicPath GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualCharacteristicGapWidth
noncomputable section
namespace GeneralMultibrot.ActualUniqueDividingFixedPoint
set_option maxHeartbeats 1800000

/-- A true repelling fixed point with actual distinct co-landing phases
has a genuine characteristic gap containing c, with an exact relative
phase period q≥2. -/
theorem actual_repelling_dividing_fixed_characteristic {d:ℕ} (hd:2≤d)
    {c x:ℂ} (hc:c∈multibrotSet d) (hFix:criticalIter d c x=x)
    (hRep:1<‖cycleMultiplier d c x 1‖)
    (hDiv:∃u∈actualLandedPhases d hd c x,∃v∈actualLandedPhases d hd c x,u≠v) :
    ∃ q:ℕ,2≤q ∧ ∃ A B:ℝ,NextGap (landingAngles d hd c x) A B ∧ B<A+1 ∧
      (phaseAngle A)^(d^q)=phaseAngle A ∧
      (∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→q≤k) ∧
      c∈gapSector hd c x A B := by
  classical
  have hp1:IsPeriodicPt (criticalIter d c) 1 x:=hFix
  have hp:ExactPeriodicPoint d c x 1:=⟨one_pos,le_antisymm (hp1.minimalPeriod_le one_pos) (hp1.minimalPeriod_pos one_pos)⟩
  obtain ⟨u,hu,hE,hLand⟩:=repelling_periodic_ray_accessible hd one_pos (globalChart d hd) hc hFix hRep
  let q:=Nat.find hE
  have hq:0<q:=(Nat.find_spec hE).1
  have huP:u^(d^q)=u:=(Nat.find_spec hE).2
  have huM:∀k:ℕ,0<k→u^(d^k)=u→q≤k:=fun k hk h=>Nat.find_min' hE ⟨hk,h⟩
  obtain ⟨v,hv,w,hw,hvw⟩:=hDiv
  have hOther:∃w∈actualLandedPhases d hd c x,w≠u:=by
    by_cases he:v=u
    · exact ⟨w,hw,fun h=>hvw (he.trans h.symm)⟩
    · exact ⟨v,hv,he⟩
  obtain ⟨v,hv,hvu⟩:=hOther
  obtain ⟨θ,hθeq⟩:=exists_real_angle hu
  obtain ⟨φ,hφeq⟩:=exists_real_angle hv.1
  have hθ:θ∈landingAngles d hd c x:=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle θ)) _ _
    rw [hθeq];exact hLand
  have hφ:φ∈landingAngles d hd c x:=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle φ)) _ _
    rw [hφeq];exact hv.2
  have hθφ:phaseAngle θ≠phaseAngle φ:=by rw [hθeq,hφeq];exact hvu.symm
  have hθP:(phaseAngle θ)^(d^q)=phaseAngle θ:=by rwa [hθeq]
  have hθM:∀k:ℕ,0<k→(phaseAngle θ)^(d^k)=phaseAngle θ→q≤k:=by rw [hθeq];exact huM
  obtain ⟨i,hi,A,B,_,_,hAB,hB1,hA,hB,hAP,hBP,hAM,_,_,hcS,_,hEx,_⟩:=
    actual_repelling_characteristic_sector hd hc hp hRep hq hθ hφ hθφ hθP hθM
  have hi0:i=0:=by omega
  subst i
  have hA':A∈landingAngles d hd c x:=hA
  have hB':B∈landingAngles d hd c x:=hB
  have hx0:x≠0:=by
    intro he
    rw [cycleMultiplier_one,he,zero_pow (by omega),mul_zero,norm_zero] at hRep
    linarith
  have hq2:2≤q:=by
    by_contra! h
    have he:q=1:=by omega
    have e:=one_fixed_landing_phase hd hc hx0 hA' hB'
      (by simpa only [he,pow_one] using hAP) (by simpa only [he,pow_one] using hBP)
    exact phaseAngle_ne_of_strict_turn hAB hB1 e
  have hG:NextGap (landingAngles d hd c x) A B:=
    ⟨hA',hB',hAB,hB1.le,fun t ht=>(hEx 0 t ht).1⟩
  exact ⟨q,hq2,A,B,hG,hB1,hAP,hAM,hcS⟩

/-- Two true repelling fixed characteristic dividers cannot differ:
each lies in the other one's critical gap, and the completed ray pair
of either one is wholly on the opposite side of the other. The common
critical value would force one divider onto the other's actual cut. -/
theorem actual_fixed_characteristic_dividers_equal {d p q:ℕ} (hd:2≤d) (hp:2≤p) (hq:2≤q)
    {c x y:ℂ} (hc:c∈multibrotSet d)
    (hx:criticalIter d c x=x) (hy:criticalIter d c y=y)
    (hRx:1<‖cycleMultiplier d c x 1‖) (hRy:1<‖cycleMultiplier d c y 1‖)
    {A B C D:ℝ}
    (hG:NextGap (landingAngles d hd c x) A B) (hB1:B<A+1)
    (hG':NextGap (landingAngles d hd c y) C D) (hD1:D<C+1)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p≤k)
    (hCP:(phaseAngle C)^(d^q)=phaseAngle C)
    (hCM:∀k:ℕ,0<k→(phaseAngle C)^(d^k)=phaseAngle C→q≤k)
    (hcS:c∈gapSector hd c x A B) (hcT:c∈gapSector hd c y C D) :
    x=y := by
  by_contra hNe
  obtain ⟨α,β,hCrit,_,hαβ,hBig,_,hβ,_,_,_,_,_⟩:=
    actual_fixed_portrait_sector_diagram hd hc hx hRx hG hB1 hcS
  obtain ⟨γ,δ,hCrit',_,hγδ,hBig',_,hδ,_,_,_,_,_⟩:=
    actual_fixed_portrait_sector_diagram hd hc hy hRy hG' hD1 hcT
  have hYout:y∉gapSector hd c x A B:=
    (actual_other_fixed_point_in_critical_gap hd hp hc hx hRx hy (Ne.symm hNe) hG hB1 hcS
      hAP hAM hCrit (by linarith) hBig hβ).2
  have hXout:x∉gapSector hd c y C D:=
    (actual_other_fixed_point_in_critical_gap hd hq hc hy hRy hx hNe hG' hD1 hcT
      hCP hCM hCrit' (by linarith) hBig' hδ).2
  let X:=actualClosedRay hd c A x∪actualClosedRay hd c B x
  let Y:=actualClosedRay hd c C y∪actualClosedRay hd c D y
  let S:=gapSector hd c x A B
  let S':=connectedComponentIn Xᶜ (physicalStrip hd c (1,(B+A+1)/2))
  let T:=gapSector hd c y C D
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x):=by
    simp only [physicalStrip_eq_angle_ray];exact hG.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 x):=by
    simp only [physicalStrip_eq_angle_ray];exact hG.2.1
  have hCL:Tendsto (fun t=>physicalStrip hd c (t,C)) (𝓝[>] 0) (𝓝 y):=by
    simp only [physicalStrip_eq_angle_ray];exact hG'.1
  have hDL:Tendsto (fun t=>physicalStrip hd c (t,D)) (𝓝[>] 0) (𝓝 y):=by
    simp only [physicalStrip_eq_angle_ray];exact hG'.2.1
  have hxLine:=actual_closed_pair_line hd hc hAL hBL
  have hyLine:=actual_closed_pair_line hd hc hCL hDL
  have hxK:x∈filledJuliaSet d c:=by
    change IsBounded (range fun j:ℕ=>(criticalIter d c)^[j] x)
    refine isBounded_iff_forall_norm_le.2 ⟨‖x‖,?_⟩
    rintro _ ⟨j,rfl⟩
    change ‖(criticalIter d c)^[j] x‖≤‖x‖
    rw [Function.iterate_fixed hx j]
  have hyK:y∈filledJuliaSet d c:=by
    change IsBounded (range fun j:ℕ=>(criticalIter d c)^[j] y)
    refine isBounded_iff_forall_norm_le.2 ⟨‖y‖,?_⟩
    rintro _ ⟨j,rfl⟩
    change ‖(criticalIter d c)^[j] y‖≤‖y‖
    rw [Function.iterate_fixed hy j]
  have hXsub:X⊆star d hd c x:=union_subset (ray_sub_star hd hG.1) (ray_sub_star hd hG.2.1)
  have hYsub:Y⊆star d hd c y:=union_subset (ray_sub_star hd hG'.1) (ray_sub_star hd hG'.2.1)
  have hDis:Disjoint X Y:=(star_disjoint hd hc hNe).mono hXsub hYsub
  have hyX:y∉X:=by
    intro h
    have e:y∈({x}:Set ℂ):=hxLine.2 ▸ (⟨hyK,h⟩ : y∈filledJuliaSet d c∩X)
    exact (Ne.symm hNe) e
  obtain ⟨_,_,hSS',hCov,_,_⟩:=dynamical_ray_pair_two_components hd hc hG.2.2.1 hB1 hAL hBL
  have hyS':y∈S':=(hCov.symm ▸ hyX : y∈S∪S').resolve_left hYout
  have hyC:y∈actualClosedRay hd c C y:=⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
  have hyD:y∈actualClosedRay hd c D y:=⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
  have hCY:IsPreconnected (actualClosedRay hd c C y):=isPreconnected_Ici.image _ (completedRay_continuous hd hc hCL).continuousOn
  have hDY:IsPreconnected (actualClosedRay hd c D y):=isPreconnected_Ici.image _ (completedRay_continuous hd hc hDL).continuousOn
  have hYc:IsPreconnected Y:=hCY.union y hyC hyD hDY
  have hYS':Y⊆S':=by
    have hs:Y⊆Xᶜ:=fun z hz hzX=>disjoint_left.1 hDis hzX hz
    have e:=hYc.subset_connectedComponentIn (show y∈Y from Or.inl hyC) hs
    have he:S'=connectedComponentIn Xᶜ y:=connectedComponentIn_eq hyS'
    exact he.symm ▸ e
  have hSY:S⊆Yᶜ:=fun z hz hyz=>disjoint_left.1 hSS' hz (hYS' hyz)
  have hST:S⊆T:=by
    have e:=isPreconnected_connectedComponentIn.subset_connectedComponentIn hcS hSY
    have he:T=connectedComponentIn Yᶜ c:=connectedComponentIn_eq hcT
    exact he.symm ▸ e
  have hxS:x∈closure S:=closure_mono inter_subset_left
    (actual_raw_sector_boundary_closure hd hc hG.2.2.1 hB1 one_pos hAL hBL).1
  rcases CutTopology.closure_comp hyLine.1 _ (closure_mono hST hxS) with h|h
  · exact hXout h
  · have e:x∈({y}:Set ℂ):=hyLine.2 ▸ (⟨hxK,h⟩ : x∈filledJuliaSet d c∩Y)
    exact hNe e

/-- At most one real repelling dividing fixed point for every d≥2,
given only the genuine actual co-landing phase pairs. -/
theorem actual_unique_repelling_dividing_fixed_point {d:ℕ} (hd:2≤d)
    {c x y:ℂ} (hc:c∈multibrotSet d)
    (hx:criticalIter d c x=x) (hy:criticalIter d c y=y)
    (hRx:1<‖cycleMultiplier d c x 1‖) (hRy:1<‖cycleMultiplier d c y 1‖)
    (hDivX:∃u∈actualLandedPhases d hd c x,∃v∈actualLandedPhases d hd c x,u≠v)
    (hDivY:∃u∈actualLandedPhases d hd c y,∃v∈actualLandedPhases d hd c y,u≠v) : x=y := by
  obtain ⟨p,hp,A,B,hG,hB1,hAP,hAM,hcS⟩:=
    actual_repelling_dividing_fixed_characteristic hd hc hx hRx hDivX
  obtain ⟨q,hq,C,D,hG',hD1,hCP,hCM,hcT⟩:=
    actual_repelling_dividing_fixed_characteristic hd hc hy hRy hDivY
  exact actual_fixed_characteristic_dividers_equal hd hp hq hc hx hy hRx hRy hG hB1 hG' hD1 hAP hAM hCP hCM hcS hcT

end GeneralMultibrot.ActualUniqueDividingFixedPoint
