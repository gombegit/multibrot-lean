/-
Full genuine satellite copy return without excluding any interior
parabolic-return parameters. The marked repelling branch and both
co-landing phases extend over the whole actual open wake (separate
fixed-height maximum-modulus proof). Actual source sample survivor
locus then gives the real LittleReturn everywhere off its attachment.
-/
module
public import GeneralMultibrot.ActualWakeFullMarkBranch
public import GeneralMultibrot.ActualWakeNarrowCopyReturn

@[expose] public section
noncomputable section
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
namespace GeneralMultibrot.ActualFullWakeNarrowReturn
set_option maxHeartbeats 2200000

/-- Exact actual full characteristic marks throughout the true open
wake, even on other parabolic boundaries of the higher-period
component. -/
theorem actual_wake_satellite_characteristic_full {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x r:ℂ}(ha:a∈multibrotSet d)(hx:ExactPeriodicPoint d a x p)
    (hRep:1<‖cycleMultiplier d a x p‖)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hBP:(phaseAngle B)^(d^(p*q))=phaseAngle B)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j)
    (hMin:∀j:ℕ,∀α β,α∈landingAngles d hd a (orbitPoint d a x j)→
      β∈landingAngles d hd a (orbitPoint d a x j)→α<β→β<α+1→B-A≤β-α)
    (hEx:∀j:ℕ,∀α∈landingAngles d hd a (orbitPoint d a x j),α∉Ioo A B)
    (hrA:PeriodicLanded E r (phaseAngle A))(hrB:PeriodicLanded E r (phaseAngle B))
    (haW:a∈Wake E A B r (parameterStrip E (1,(A+B)/2)))
    (hW:let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d (p*q)⊆repellingColandingLocus d hd (p*q) (phaseAngle A) (phaseAngle B))
    {c:ℂ}(hc:c∈multibrotSet d)
    (hcW:c∈Wake E A B r (parameterStrip E (1,(A+B)/2))):
    ∃y:ℂ,ExactPeriodicPoint d c y p∧1<‖cycleMultiplier d c y p‖∧
      A∈landingAngles d hd c y∧B∈landingAngles d hd c y∧
      (∀j:ℕ,landingAngles d hd a (orbitPoint d a x j)=landingAngles d hd c (orbitPoint d c y j))∧
      c∈gapSector hd c y A B∧
      (∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),α∉Ioo A B)∧
      (∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),
        Disjoint (actualClosedRay hd c α (orbitPoint d c y j)) (gapSector hd c y A B)):=by
  have hn:0<p*q:=Nat.mul_pos hx.1 (by omega)
  let G:=Cut E A B r
  let U:=Wake E A B r (parameterStrip E (1,(A+B)/2))
  have hLine:CutTopology.Line (multibrotSet d) G r:=by
    unfold G Cut
    rw [completed_parameterRay_eq hd E,completed_parameterRay_eq hd E,strip_zero_phaseAngle,strip_zero_phaseAngle]
    exact actual_ray_pair_line hd E (norm_phaseAngle A) (norm_phaseAngle B) hrA.2.2 hrB.2.2
  have hUo:IsOpen U:=hLine.1.isOpen_compl.connectedComponentIn
  have hUc:IsPreconnected U:=isPreconnected_connectedComponentIn
  have hUT':U\parabolicReturnParameters d (p*q)⊆repellingColandingLocus d hd (p*q) (phaseAngle B) (phaseAngle A):=by
    intro z hz
    obtain ⟨hU,hV,b,hb,hm,hbA,hbB⟩:=hW hz
    exact ⟨hV,hU,b,hb,hm,hbB,hbA⟩
  have hAL':Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) a (phaseAngle A) (p*q)) (𝓝[>] 0) (𝓝 x):=by
    rw [show actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) a (phaseAngle A) (p*q)=
      rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle A) from by funext t;rw [actualPeriodicRay,dite_eq_left ha]]
    exact hA
  have hBL':Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) a (phaseAngle B) (p*q)) (𝓝[>] 0) (𝓝 x):=by
    rw [show actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) a (phaseAngle B) (p*q)=
      rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle B) from by funext t;rw [actualPeriodicRay,dite_eq_left ha]]
    exact hB
  obtain ⟨Y,hYa,hYx,hYs⟩:=actual_wake_full_mark_period_consistent hd E hE (norm_phaseAngle A) hn hAP
    hUo hUc hW haW hx hAL'
  obtain ⟨Z,hZa,hZx,hZs⟩:=actual_wake_full_mark_period_consistent hd E hE (norm_phaseAngle B) hn hBP
    hUo hUc hUT' haW hx hBL'
  have hCommon:EqOn Y Z U:=continuous_periodic_marks_agree hUo hUc hYa.continuousOn hZa.continuousOn
    (fun c hc=>(show IsPeriodicPt (criticalIter d c) p (Y c) from (hYs c hc).1.periodic.2).mul_const q)
    (fun c hc=>(show IsPeriodicPt (criticalIter d c) p (Z c) from (hZs c hc).1.periodic.2).mul_const q)
    (fun c hc=>by intro he;have h:=(hYs c hc).2.1;rw [he,norm_one] at h;exact (lt_irrefl _ h)) haW (hYx.trans hZx.symm)
  let y:=Y c
  have hy:ExactPeriodicPoint d c y p:=(hYs c hcW).1
  have hRepN:1<‖cycleMultiplier d c y (p*q)‖:=(hYs c hcW).2.1
  have hyA:A∈landingAngles d hd c y:=by
    have h:=(hYs c hcW).2.2
    rw [show actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c (phaseAngle A) (p*q)=
      rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle A) from by funext t;rw [actualPeriodicRay,dite_eq_left hc]] at h
    exact h
  have hyB:B∈landingAngles d hd c y:=by
    have h:=(hZs c hcW).2.2
    rw [←hCommon hcW,show actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c (phaseAngle B) (p*q)=
      rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle B) from by funext t;rw [actualPeriodicRay,dite_eq_left hc]] at h
    exact h
  have hμ:1<‖cycleMultiplier d c y p‖:=by
    rw [cycleMultiplier_multiple hy.periodic,norm_pow] at hRepN
    by_contra! h
    exact (not_le_of_gt hRepN) (pow_le_one₀ (norm_nonneg _) h)
  have hEqAngles:=actual_satellite_full_orbit_angles_eq hd hq ha hc hx hy hRep hμ hA hB hyA hyB
    (phaseAngle_ne_of_strict_turn hAB hB1) hAP hAM
  have hCMin(j:ℕ)(α β:ℝ)(hα:α∈landingAngles d hd c (orbitPoint d c y j))
      (hβ:β∈landingAngles d hd c (orbitPoint d c y j))(hαβ:α<β)(hβ1:β<α+1):B-A≤β-α:=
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
theorem actual_wake_narrow_copy_full_returns {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x r:ℂ}(ha:a∈multibrotSet d)(hx:ExactPeriodicPoint d a x p)
    (hRep:1<‖cycleMultiplier d a x p‖)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hBP:(phaseAngle B)^(d^(p*q))=phaseAngle B)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j)
    (hMin:∀j:ℕ,∀α β,α∈landingAngles d hd a (orbitPoint d a x j)→
      β∈landingAngles d hd a (orbitPoint d a x j)→α<β→β<α+1→B-A≤β-α)
    (hEx:∀j:ℕ,∀α∈landingAngles d hd a (orbitPoint d a x j),α∉Ioo A B)
    (hrA:PeriodicLanded E r (phaseAngle A))(hrB:PeriodicLanded E r (phaseAngle B))
    (haW:a∈Wake E A B r (parameterStrip E (1,(A+B)/2)))
    (hW:let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d (p*q)⊆repellingColandingLocus d hd (p*q) (phaseAngle A) (phaseAngle B)):
    ∀c∈actualNarrowCopy hd E (p*q) A B r, c≠r→
      ∃ y:ℂ,ExactPeriodicPoint d c y p∧1<‖cycleMultiplier d c y p‖∧
      A∈landingAngles d hd c y∧B∈landingAngles d hd c y∧
      (∀j:ℕ,landingAngles d hd a (orbitPoint d a x j)=landingAngles d hd c (orbitPoint d c y j))∧
      c∈gapSector hd c y A B∧
      ∃ L:LittleReturn d c (p*q),
        L.U=connectedComponentIn (((criticalIter d c)^[p*q])⁻¹' L.V) 0∧
        IsPreconnected L.V∧Bornology.IsBounded L.V∧IsPreconnected L.Vᶜ∧
        (∀z∈L.U,∀ i:ℕ,0 < i→i<p*q→(criticalIter d c)^[i] z≠0)∧
        (0:ℂ)∈littleFill L∧y∈criticalIter d c '' littleFill L∧
        c∈criticalIter d c '' littleFill L∧
        IsPreconnected (criticalIter d c '' littleFill L)∧
        IsPreconnected ((criticalIter d c '' littleFill L)\{y})∧
        (criticalIter d c '' littleFill L)⊆closure (gapSector hd c y A B):=by
  have hn:0<p*q:=Nat.mul_pos hx.1 (by omega)
  intro c hc hne
  obtain ⟨hcM,hcW,hOrb⟩:c∈multibrotSet d∧c∈Wake E A B r (parameterStrip E (1,(A+B)/2))∧
      (∀k:ℕ,criticalOrbit d c (p*q*k+1)∈closure (narrowPuzzle hd c (p*q) A B)):=⟨hc.1,hc.2.resolve_left hne⟩
  obtain ⟨y,hy,hyRep,hyA,hyB,hSame,hcS,hyEx,hyAvoid⟩:=
    actual_wake_satellite_characteristic_full hd hq E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx
      hrA hrB haW hW hcM hcW
  have hFix:(criticalIter d c)^[p*q] y=y:=(show IsPeriodicPt (criticalIter d c) p y from hy.periodic.2).mul_const q
  have hRepN:1<‖cycleMultiplier d c y (p*q)‖:=by
    rw [cycleMultiplier_multiple hy.periodic,norm_pow]
    exact one_lt_pow₀ hyRep (by omega:q≠0)
  let t:=narrowSample hd c (p*q) A B
  let F:=(criticalIter d c)^[p*q]
  let W:=connectedComponentIn (F⁻¹' (sectorBelow hd c A B 1 y)) t
  have ht: F t∈sectorBelow hd c A B 1 y:=actual_narrow_sample_in_raw_source hd hcM hAB hB1 hyA hyB hAP
  have hCon:y∈closure W:=actual_narrow_sample_contacts_mark hd hcM hAB hB1 one_pos hyA hyB hAP (a:=t)
    (mem_connectedComponentIn ht)
  have hEq:narrowPuzzle hd c (p*q) A B=W:=actual_narrow_puzzle_eq_raw_component hd hcM hAB hB1 hyA hyB hAP
  have hRec(k:ℕ):F^[k] c∈closure W:=by
    have he:F^[k] c=criticalOrbit d c (p*q*k+1):=by
      change ((criticalIter d c)^[p*q])^[k] c=(criticalIter d c)^[p*q*k+1] 0
      rw [←iterate_mul,iterate_succ_apply,criticalIter_zero (by omega:d>0)]
    rw [he,←hEq]
    exact hOrb k
  obtain ⟨L,hLU,hLc,hLb,hLf,hSkip,h0,hyL,hcL,hC,hC',hSide,_,_⟩:=
    actual_characteristic_return_from_marked_orbit_with_survivors hd hn hcM hAB hB1 one_pos hyA hyB hAP hAM
      hFix hRepN hcS hyEx hyAvoid hCon hRec
  exact ⟨y,hy,hyRep,hyA,hyB,hSame,hcS,L,hLU,hLc,hLb,hLf,hSkip,h0,hyL,hcL,hC,hC',hSide⟩

end GeneralMultibrot.ActualFullWakeNarrowReturn
