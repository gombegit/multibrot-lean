/- Exact physical comparison of the closed attached-return puzzle
criterion of Dudko Definition 5.2.1 with the original compact
narrow survivor locus. This is a locus-identification theorem;
it does not import or assert the tuning-homeomorphism theorem. -/
module
public import GeneralMultibrot.ActualPrimitiveAllCopyReturns
public import GeneralMultibrot.ActualRegularAttachmentSides
public import GeneralMultibrot.ActualPrimitiveCharacteristicZeroSeparation
public import GeneralMultibrot.ActualCharacteristicParameterWakeGeneral
public import GeneralMultibrot.ActualOrbitPortraitUnlink
public import GeneralMultibrot.ActualCoLandingPeriod
public import GeneralMultibrot.ActualShortestPortraitSector
public import GeneralMultibrot.ActualPrimitivePortraitTwoPhases
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualPrimitiveAllCopyReturns
open GeneralMultibrot.ActualPrimitivePortraitTwoPhases GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualWakeNarrowCopyReturn
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualNarrowSampleComponent
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualRegularAttachmentSides
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualSatelliteClosedLimb GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPrimitiveCharacteristicZeroSeparation GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualCharacteristicParameterWakeGeneral
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualPrimitiveFullWakeNarrowReturn
open GeneralMultibrot.ActualTubeSheetSelection (physical_turn)
namespace GeneralMultibrot.ActualPrimitiveDHAttachedLocus
set_option maxHeartbeats 3500000

/-- The true characteristic vertex is not one of the first p critical
values. This remains true for a later-preperiodic critical orbit.
The primitive physical phase disjointness is essential. -/
theorem actual_primitive_attached_vertex_regular {d p:ℕ}(hd:2≤d)(hp:2≤p)
    {c y:ℂ}(R:MarkedReturnData d p c)
    (hy:y∈criticalIter d c ''littleFill R.L)(hne:y≠c)
    (hDis:∀i<p,∀j<p,i≠j→Disjoint
      ((criticalIter d c)^[i] ''littleFill R.L)
      ((criticalIter d c)^[j] ''littleFill R.L)):
    y∉criticalValueSet d c p:=by
  apply not_mem_criticalValueSet_iff.2
  intro j hj0 hjp he
  by_cases hj1:j=1
  · subst j
    exact hne (he.trans (criticalOrbit_one_of_pos (by omega:d>0) c))
  have hy1:y∈(criticalIter d c)^[1] ''littleFill R.L:=by simpa using hy
  by_cases hj:j<p
  · have hjY:y∈(criticalIter d c)^[j] ''littleFill R.L:=⟨0,R.zero,he.symm⟩
    exact disjoint_left.1 (hDis 1 (by omega) j hj (Ne.symm hj1)) hy1 hjY
  · have hjp':j=p:=by omega
    subst j
    have hY0:y∈littleFill R.L:=by
      rw[he]
      exact littleFill_return_invariant R.L R.zero
    have hy0:y∈(criticalIter d c)^[0] ''littleFill R.L:=by simpa using hY0
    exact disjoint_left.1 (hDis 1 (by omega) 0 (by omega) (by omega)) hy1 hy0

/-- The physical attached raw component is genuinely inside the
original truncated characteristic sector. The two original boundary
rays are invariant under the full return, so that entire component
cannot cross either one. -/
theorem actual_narrow_source_inside_characteristic_sector {d p:ℕ}(hd:2≤d)
    {c y:ℂ}(hc:c∈multibrotSet d){A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)(hBP:(phaseAngle B)^(d^p)=phaseAngle B)
    (hFix:(criticalIter d c)^[p] y=y):
    narrowPuzzle hd c p A B⊆sectorBelow hd c A B 1 y:=by
  let F:=(criticalIter d c)^[p]
  let G:=actualClosedRay hd c A y∪actualClosedRay hd c B y
  let U:=gapSector hd c y A B
  let S:=sectorBelow hd c A B 1 y
  let z:=narrowSample hd c p A B
  let W:=connectedComponentIn (F⁻¹' S) z
  let D:ℝ:=(d:ℝ)^p
  have hD:0<D:=by dsimp[D];positivity
  have hD1:1≤D:=by dsimp[D];exact one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
  have hEq:narrowPuzzle hd c p A B=W:=actual_narrow_puzzle_eq_raw_component hd hc hAB hB1 hA hB hAP
  have hzF:z∈F⁻¹' S:=actual_narrow_sample_in_raw_source hd hc hAB hB1 hA hB hAP
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 y):=by simpa only [physicalStrip_eq_angle_ray,landingAngles,mem_ofPred_eq] using hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 y):=by simpa only [physicalStrip_eq_angle_ray,landingAngles,mem_ofPred_eq] using hB
  obtain ⟨_,_,_,_,hLeft,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hzU:z∈U:=by
    apply hLeft
    refine ⟨(1/(2*D),A+(B-A)/(2*D)),⟨?_,?_⟩,rfl⟩
    · change (0:ℝ)<1/(2*D)
      exact div_pos one_pos (mul_pos (by norm_num) hD)
    · change A<A+(B-A)/(2*D)∧A+(B-A)/(2*D)<B
      have hDelta:0<(B-A)/(2*D):=div_pos (sub_pos.mpr hAB) (by positivity)
      have hDelta':(B-A)/(2*D)<B-A:=(div_lt_iff₀ (by positivity)).2 (by
        nlinarith [show 0<(B-A)*D by positivity, mul_nonneg (sub_nonneg.mpr hD1) (sub_nonneg.mpr hAB.le)])
      exact ⟨by linarith,by linarith⟩
  have hRay(u:ℝ)(hP:(phaseAngle u)^(d^p)=phaseAngle u):
      MapsTo F (actualClosedRay hd c u y) (actualClosedRay hd c u y):=by
    rintro _ ⟨t,ht,rfl⟩
    rcases ht.eq_or_lt with ht|ht
    · subst t
      exact ⟨0,le_rfl,by simp[completedRay,extendLanding,F,hFix]⟩
    · refine ⟨D*t,(mul_pos hD ht).le,?_⟩
      have hPhase:phaseAngle (D*u)=phaseAngle u:=by
        rw[show D=(d^p:ℕ) by simp[D],phaseAngle_pow];exact hP
      obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 hPhase
      rw[show completedRay hd c u y t=physicalStrip hd c (t,u) by simp[completedRay,extendLanding,ht]]
      rw[show completedRay hd c u y (D*t)=physicalStrip hd c (D*t,u) by simp[completedRay,extendLanding,mul_pos hD ht]]
      rw[show F=(criticalIter d c)^[p] by rfl,physicalStrip_iterate hd hc ht p]
      change physicalStrip hd c (D*t,u)=physicalStrip hd c (D*t,D*u)
      rw[hk,physical_turn hd c (D*t) u k]
  have hGMaps:MapsTo F G G:=by
    intro w hw;rcases hw with hw|hw
    · exact Or.inl (hRay A hAP hw)
    · exact Or.inr (hRay B hBP hw)
  have hWG:W⊆Gᶜ:=by
    intro w hw hG
    exact connectedComponentIn_subset _ _ (connectedComponentIn_subset _ _ hw).1 (hGMaps hG)
  have hWside:W⊆U:=by
    have hh:W⊆connectedComponentIn Gᶜ z:=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hzF) hWG
    change W⊆connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
    have hzU':z∈connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2)):=hzU
    rw[connectedComponentIn_eq hzU']
    exact hh
  rw[hEq]
  intro w hw
  refine ⟨hWside hw,?_⟩
  have hwPre:w∈F⁻¹' S:=connectedComponentIn_subset _ _ hw
  have hwS:F w∈S:=hwPre
  have hGreen:greenPotential d c (F w)=D*greenPotential d c w:=greenPotential_iterate d hd c w p
  have hGl:greenPotential d c (F w)<1:=hwS.2
  have hG0:0≤greenPotential d c w:=greenPotential_nonneg d hd c w
  change greenPotential d c w<1
  linarith [mul_le_mul_of_nonneg_right hD1 hG0]

/-- The original closed DH return domain already excludes every
noninitial orbit vertex. Thus the regularity used to identify its
attached component is a consequence, not an extra assumption in
Dudko's criterion. -/
theorem actual_DH_vertex_regular_from_first_return {d p:ℕ}(hd:2≤d)(hp:2≤p)
    {c y:ℂ}(hc:c∈multibrotSet d)(hy:ExactPeriodicPoint d c y p)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)(hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    (hcS:c∈gapSector hd c y A B)
    (hAvoid:∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),
      Disjoint (actualClosedRay hd c α (orbitPoint d c y j)) (gapSector hd c y A B))
    (hFirst:criticalOrbit d c (p+1)∈closure (gapSector hd c y A B)):
    y∉criticalValueSet d c p:=by
  let G:=actualClosedRay hd c A y∪actualClosedRay hd c B y
  let U:=gapSector hd c y A B
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 y):=by simpa only [physicalStrip_eq_angle_ray,landingAngles,mem_ofPred_eq] using hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 y):=by simpa only [physicalStrip_eq_angle_ray,landingAngles,mem_ofPred_eq] using hB
  have hPair:=actual_closed_pair_line hd hc hAL hBL
  have hyG:y∈G:=Or.inl ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩
  apply not_mem_criticalValueSet_iff.2
  intro j hj0 hjp he
  by_cases hj:j=1
  · subst j
    have e:y=c:=he.trans (criticalOrbit_one_of_pos (by omega:d>0) c)
    have hcG:c∈G:=e ▸ hyG
    exact connectedComponentIn_subset _ _ hcS hcG
  let k:=p+1-j
  have hk:0<k:=by dsimp[k];omega
  have hk':k<p:=by dsimp[k];omega
  have hOrb:criticalOrbit d c (p+1)=orbitPoint d c y k:=by
    change (criticalIter d c)^[p+1] 0=(criticalIter d c)^[k] y
    rw[show p+1=k+j by dsimp[k];omega,iterate_add_apply]
    change (criticalIter d c)^[k] (criticalOrbit d c j)=(criticalIter d c)^[k] y
    rw[←he]
  have hCl:orbitPoint d c y k∈closure U:=hOrb ▸ hFirst
  have hNe:orbitPoint d c y k≠y:=by
    intro h
    have hm:Function.minimalPeriod (criticalIter d c) y≤k:=
      (show IsPeriodicPt (criticalIter d c) k y from h).minimalPeriod_le hk
    rw[hy.2] at hm
    omega
  rcases CutTopology.closure_comp hPair.1 _ hCl with hU|hG
  · have hL:=phase_lands_iterate hd hc hA k
    have hRay:orbitPoint d c y k∈actualClosedRay hd c ((d:ℝ)^k*A) (orbitPoint d c y k):=
      ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩
    exact disjoint_left.1 (hAvoid k _ hL) hRay hU
  · have hFK:orbitPoint d c y k∈filledJuliaSet d c:=by
      rw[←hOrb]
      exact ActualCriticalPairPuzzleItinerary.criticalOrbit_in_filled_of_connected hd hc _
    exact hNe (mem_singleton_iff.1 (hPair.2 ▸ ⟨hFK,hG⟩))

/-- Dudko's criterion is formulated using an attached component, not
an independent selection of the raw digit or a separately chosen mark.
The fixed original full ray pattern is kept in this set. -/
def actualDHAttached {d p:ℕ}(hd:2≤d)
    (a x:ℂ)(A B:ℝ):Set ℂ:=
  {c | c∈multibrotSet d∧
    ∃ y:ℂ,ExactPeriodicPoint d c y p∧1<‖cycleMultiplier d c y p‖∧
      A∈landingAngles d hd c y∧B∈landingAngles d hd c y∧
      (∀j:ℕ,landingAngles d hd a (orbitPoint d a x j)=landingAngles d hd c (orbitPoint d c y j))∧
      c∈gapSector hd c y A B∧(0:ℂ)∉gapSector hd c y A B∧
      ∃ z:ℂ,let U:=connectedComponentIn (((criticalIter d c)^[p])⁻¹'
        sectorBelow hd c A B 1 y) z
      U⊆sectorBelow hd c A B 1 y∧y∈closure U∧∀k:ℕ,((criticalIter d c)^[p])^[k] c∈closure U}

/-- The literal closed DH characteristic return locus in the original
wake equals the actual punctured narrow copy. Consequently its closure
equals the entire compact connected narrow copy, once it is nontrivial.
The root needs no repelling or local analytic chart assumption. -/
theorem actual_DH_attached_in_wake_eq_narrow_puncture {d p:ℕ}(hd:2≤d)(hp:2≤p)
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
    actualDHAttached (p:=p) hd a x A B=actualNarrowCopy hd E p A B r\{r}:=by
  ext c;constructor
  · rintro ⟨hcM,y,hy,hyRep,hyA,hyB,hSame,hcS,hZero,z,hUS,hContact,hSurvive⟩
    have hMin' (j:ℕ)(α β:ℝ)(hα:α∈landingAngles d hd c (orbitPoint d c y j))
        (hβ:β∈landingAngles d hd c (orbitPoint d c y j))(hαβ:α<β)(hβ1:β<α+1):B-A≤β-α:=
      hMin j α β ((hSame j).symm ▸ hα) ((hSame j).symm ▸ hβ) hαβ hβ1
    have hEx' (j:ℕ)(α:ℝ)(hα:α∈landingAngles d hd c (orbitPoint d c y j)):α∉Ioo A B:=
      hEx j α ((hSame j).symm ▸ hα)
    obtain ⟨r',hr',hrP',hrA',hrB',hcW',_⟩:=
      actual_shortest_portrait_parameter_wake_general hd E hE hcM hAB hB1 hy.1 hyA hyB hAP hBP
        hy.periodic.2 hyRep hMin' hEx'
    have hrEq:r'=r:=tendsto_nhds_unique hrA' hrA.2.2
    have hcW:c∈Wake E A B r (parameterStrip E (1,(A+B)/2)):=hrEq ▸ hcW'

    let U:=connectedComponentIn (((criticalIter d c)^[p])⁻¹' sectorBelow hd c A B 1 y) z
    obtain ⟨v,hv,hvRep,hvA,hvB,hSame',hcS',_,hAvoid⟩:=
      actual_wake_primitive_characteristic_full hd E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx
        hrA hrB haW hW hcM hcW
    have hev:y=v:=tendsto_nhds_unique hyA hvA
    have hAvoid':∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),
      Disjoint (actualClosedRay hd c α (orbitPoint d c y j)) (gapSector hd c y A B):=hev.symm ▸ hAvoid
    have hFirst:criticalOrbit d c (p+1)∈closure (gapSector hd c y A B):=by
      have hh:=closure_mono (hUS.trans inter_subset_left) (hSurvive 1)
      rw[iterate_one] at hh
      change (criticalIter d c)^[p] c∈_ at hh
      change (criticalIter d c)^[p+1] 0∈_
      rw[iterate_succ_apply,criticalIter_zero (by omega:d>0)]
      exact hh
    have hReg:=actual_DH_vertex_regular_from_first_return hd hp hcM hy hAB hB1 hyA hyB hcS hAvoid' hFirst
    have hSample:narrowSample hd c p A B∈U:=
      (actual_narrow_sample_iff_mark_contact hd hcM hAB hB1 one_pos hyA hyB hAP hy.periodic.2 hReg (a:=z)).2 hContact
    have hU:narrowPuzzle hd c p A B=U:=by
      rw[actual_narrow_puzzle_eq_raw_component hd hcM hAB hB1 hyA hyB hAP]
      exact (connectedComponentIn_eq hSample).symm
    have hcNe:c≠r:=by
      intro he
      subst c
      have hCut:r∈Cut E A B r:=Or.inl ⟨0,le_rfl,by simp[completedParameterRay,extendLanding]⟩
      exact connectedComponentIn_subset _ _ hcW hCut
    refine ⟨⟨hcM,Or.inr ⟨hcW,?_⟩⟩,hcNe⟩
    intro k
    have hIter:((criticalIter d c)^[p])^[k] c=criticalOrbit d c (p*k+1):=by
      change ((criticalIter d c)^[p])^[k] c=(criticalIter d c)^[p*k+1] 0
      rw[←iterate_mul,iterate_succ_apply,criticalIter_zero (by omega:d>0)]
    rw[←hIter,hU]
    exact hSurvive k
  · rintro ⟨hc,hcNe⟩
    have hcW:= (hc.2.resolve_left hcNe).1
    obtain ⟨y,hy,hyRep,hyA,hyB,hSame,R,hyR,hcR,hDis⟩:=
      actual_wake_primitive_narrow_copy_disjoint_returns hd hp E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx
        hrA hrB haW hW c hc hcNe
    obtain ⟨y',hy',hyRep',hyA',hyB',hSame',hcS',_,_⟩:=
      actual_wake_primitive_characteristic_full hd E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx
        hrA hrB haW hW hc.1 hcW
    have hyy:y=y':=tendsto_nhds_unique hyA hyA'
    have hcS:c∈gapSector hd c y A B:=hyy.symm ▸ hcS'
    have hne:y≠c:=by
      intro he
      have hyCut:y∈actualClosedRay hd c A y∪actualClosedRay hd c B y:=
        Or.inl ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩
      exact connectedComponentIn_subset _ _ hcS (by simpa only [he] using hyCut)
    have hReg:=actual_primitive_attached_vertex_regular hd hp R hyR hne hDis
    let z:=narrowSample hd c p A B
    let U:=connectedComponentIn (((criticalIter d c)^[p])⁻¹' sectorBelow hd c A B 1 y) z
    have hU:narrowPuzzle hd c p A B=U:=
      actual_narrow_puzzle_eq_raw_component hd hc.1 hAB hB1 hyA hyB hAP
    have hz: z∈U:=mem_connectedComponentIn (actual_narrow_sample_in_raw_source hd hc.1 hAB hB1 hyA hyB hAP)
    have hContact:y∈closure U:=(actual_narrow_sample_iff_mark_contact hd hc.1 hAB hB1 one_pos hyA hyB hAP hy.periodic.2 hReg (a:=z)).1 hz
    have hUS:U⊆sectorBelow hd c A B 1 y:=by
      rw[←hU]
      exact actual_narrow_source_inside_characteristic_sector hd hc.1 hAB hB1 hyA hyB hAP hBP hy.periodic.2
    have hy0:y≠0:=by
      intro he
      have hμ:cycleMultiplier d c y p=0:=(cycleMultiplier_eq_zero_iff hd c y p).2
        ⟨0,hy.1,by simpa only[orbitPoint_zero] using he⟩
      rw[hμ,norm_zero] at hyRep
      norm_num at hyRep
    have hMin0(α β:ℝ)(hα:α∈landingAngles d hd c y)(hβ:β∈landingAngles d hd c y)
        (hαβ:α<β)(hβ1:β<α+1):B-A≤β-α:=by
      have e:=hSame 0
      rw[orbitPoint_zero,orbitPoint_zero] at e
      have hα':α∈landingAngles d hd a x:=e.symm ▸ hα
      have hβ':β∈landingAngles d hd a x:=e.symm ▸ hβ
      exact hMin 0 α β (by simpa only[orbitPoint_zero] using hα') (by simpa only[orbitPoint_zero] using hβ') hαβ hβ1
    have hWidth:=shortest_actual_gap_lt_inv_degree hd hc.1 hy0 hAB hB1 hyA hyB hMin0
    have hZero:=actual_short_characteristic_sector_excludes_zero hd hc.1 hy0 hAB hWidth hyA hyB
    refine ⟨hc.1,y,hy,hyRep,hyA,hyB,hSame,hcS,hZero,z,hUS,hContact,?_⟩
    intro k
    have hIter:((criticalIter d c)^[p])^[k] c=criticalOrbit d c (p*k+1):=by
      change ((criticalIter d c)^[p])^[k] c=(criticalIter d c)^[p*k+1] 0
      rw[←iterate_mul,iterate_succ_apply,criticalIter_zero (by omega:d>0)]
    rw[hIter]
    change criticalOrbit d c (p*k+1) ∈ closure U
    rw [←hU]
    exact (hc.2.resolve_left hcNe).2 k

theorem closure_actual_DH_of_puncture_eq {N DH:Set ℂ}{r:ℂ}
    (hN:IsClosed N)(hNc:IsPreconnected N)(hr:r∈N)
    (hNe:(N\{r}).Nonempty)(hEq:DH=N\{r}):closure DH=N:=by
  rw[hEq]
  apply Subset.antisymm (closure_minimal sdiff_subset hN)
  intro c hc
  by_cases h:c=r
  · subst c;exact closure_puncture_of_connected_nontrivial hNc hr hNe
  · exact subset_closure ⟨hc,h⟩

end GeneralMultibrot.ActualPrimitiveDHAttachedLocus
