/-
Actual local renormalizable parameter locus near the marked satellite
root. The survivor copy is distinct from the full wake. Its nearby
points away from the root have the true marked characteristic sector,
genuine LittleReturn and all physical capture fields, from the actual
periodic portrait and arbitrary marked-source recurrence theorem.
-/
module
public import GeneralMultibrot.ActualWakeSatelliteCharacteristic
public import GeneralMultibrot.ActualNarrowCopyReturn

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualWakeSatelliteCharacteristic GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualNarrowCopyReturn GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualNarrowSampleComponent GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualRepellingColandingLocus GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualTubeSheetSelection
namespace GeneralMultibrot.ActualWakeNarrowCopyReturn
set_option maxHeartbeats 2200000

theorem actual_narrow_sample_in_raw_source {d n:ℕ}(hd:2≤d){c y:ℂ}(hc:c∈multibrotSet d)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)(hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A):
    (criticalIter d c)^[n] (narrowSample hd c n A B)∈sectorBelow hd c A B 1 y:=by
  let D:ℝ:=(d:ℝ)^n
  have hD:0<D:=by dsimp [D];positivity
  have hDA:phaseAngle (D*A)=phaseAngle A:=by
    rw [show D=(d^n:ℕ) by simp [D],phaseAngle_pow];exact hAP
  obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 hDA
  have hEq:(criticalIter d c)^[n] (narrowSample hd c n A B)=physicalStrip hd c (1/2,(A+B)/2):=by
    change (criticalIter d c)^[n] (physicalStrip hd c (1/(2*D),A+(B-A)/(2*D)))=_
    rw [physicalStrip_iterate hd hc (by positivity : 0<1/(2*D)) n]
    change physicalStrip hd c (D*(1/(2*D)),D*(A+(B-A)/(2*D)))=_
    have ht:D*(1/(2*D))=1/2:=by field_simp
    have ha:D*(A+(B-A)/(2*D))=(A+B)/2+(j:ℝ):=by
      calc
        D*(A+(B-A)/(2*D))=D*A+(B-A)/2:=by rw [mul_add];congr 1;field_simp
        _=(A+B)/2+(j:ℝ):=by rw [hj];ring
    rw [ht,ha,physical_turn hd c (1/2) ((A+B)/2) j]
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hB
  obtain ⟨_,_,_,_,hLeft,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  rw [hEq]
  refine ⟨hLeft ⟨(1/2,(A+B)/2),⟨by norm_num,by constructor <;> linarith⟩,rfl⟩,?_⟩
  change greenPotential d c (physicalStrip hd c (1/2,(A+B)/2))<1
  rw [physicalStrip_green hd hc (by norm_num:0<(1/2:ℝ))];norm_num

/-- True nearby marked returns exist on the actual survivor copy,
not on arbitrary wake parameters. The neighborhood removes the
finite multiplier-one return parameters other than the attached
root. No compactness or connectedness of the copy is assumed. -/
theorem actual_wake_narrow_copy_local_returns {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x r:ℂ}(ha:a∈multibrotSet d)(hx:ExactPeriodicPoint d a x p)
    (hRep:1<‖cycleMultiplier d a x p‖)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j)
    (hMin:∀j:ℕ,∀α β,α∈landingAngles d hd a (orbitPoint d a x j)→
      β∈landingAngles d hd a (orbitPoint d a x j)→α<β→β<α+1→B-A≤β-α)
    (hEx:∀j:ℕ,∀α∈landingAngles d hd a (orbitPoint d a x j),α∉Ioo A B)
    (hrA:PeriodicLanded E r (phaseAngle A))(hrB:PeriodicLanded E r (phaseAngle B))
    (haW:a∈connectedComponentIn (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
      (parameterStrip E (1,(A+B)/2))\parabolicReturnParameters d (p*q))
    (hW:let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d (p*q)⊆repellingColandingLocus d hd (p*q) (phaseAngle A) (phaseAngle B)):
    ∃ε>0,∀c∈actualNarrowCopy hd E (p*q) A B r, c∈ball r ε→c≠r→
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
  let S:=parabolicReturnParameters d (p*q)
  have hN:(S\{r})ᶜ∈𝓝 r:=(parabolicReturnParameters_finite hd hn).sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨ε,hε,hball⟩:=Metric.mem_nhds_iff.1 hN
  refine ⟨ε,hε,?_⟩
  intro c hc hcB hne
  obtain ⟨hcM,hcW,hOrb⟩:c∈multibrotSet d∧c∈Wake E A B r (parameterStrip E (1,(A+B)/2))∧
      (∀k:ℕ,criticalOrbit d c (p*q*k+1)∈closure (narrowPuzzle hd c (p*q) A B)):=⟨hc.1,hc.2.resolve_left hne⟩
  have hcNo:c∉S:=fun h=>hball hcB ⟨h,hne⟩
  obtain ⟨y,hy,hyRep,hyA,hyB,hSame,hcS,hyEx,hyAvoid⟩:=
    actual_wake_satellite_characteristic_off_parabolic hd hq E hE ha hx hRep hAB hB1 hA hB hAP hAM hMin hEx
      hrA hrB haW hW hcM ⟨hcW,hcNo⟩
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

end GeneralMultibrot.ActualWakeNarrowCopyReturn
