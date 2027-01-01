/-
Private degree-general Multibrot. The actual candidate small-copy
locus is root plus all genuine narrow-return survivor parameters in
the physical characteristic wake. This is not the entire wake.
Membership of a finite-cut indistinguishable repelling pair follows
from actual common marked dynamics and finite critical itineraries;
source nested LittleReturns enter this locus.
-/
module
public import GeneralMultibrot.ActualNarrowPuzzlePhaseTransport
public import GeneralMultibrot.ActualRepellingInfiniteRawSatelliteMarks
public import GeneralMultibrot.ActualPairedSatellitePortraitLink

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualNarrowSampleComponent
open GeneralMultibrot.ActualNarrowPuzzlePhaseTransport GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualRawPhaseCapture GeneralMultibrot.ActualHybridMarkedAccess
open GeneralMultibrot.ActualRepellingInfiniteRawSatelliteMarks
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualCharacteristicParameterWakeGeneral GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ActualPairedSatellitePortraitLink GeneralMultibrot.ActualSatellitePortraitWakeRoot
open GeneralMultibrot.ActualCharacteristicSector GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualCharacteristicCenterRealization GeneralMultibrot.UnboundedActualDelayChain
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.ActualOldGateArc
noncomputable section
namespace GeneralMultibrot.ActualNarrowCopyLocus
set_option maxHeartbeats 2200000

def actualNarrowCopy {d:ℕ}(hd:2≤d)(E:ExteriorData d)(n:ℕ)(A B:ℝ)(r:ℂ):Set ℂ:=
  {c|c∈multibrotSet d∧(c=r∨c∈Wake E A B r (parameterStrip E (1,(A+B)/2))∧
     ∀k:ℕ,criticalOrbit d c (n*k+1)∈closure (narrowPuzzle hd c n A B))}

/-- Source actual little filled critical-value phase with a genuine
characteristic marked vertex is contained in the marked return source
closure, and every critical value return lies in the OPEN narrow
puzzle (all-repelling infinite critical orbit excludes its boundary). -/
theorem actual_satellite_return_implies_narrow_recurrence {d n:ℕ}(hd:2≤d)(hn:0<n)
    {c q:ℂ}(hc:c∈RepellingInfinite d)
    (L:LittleReturn d c n)(hU:L.U=connectedComponentIn (((criticalIter d c)^[n])⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V)(hVb:Bornology.IsBounded L.V)(hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀ i : ℕ, 0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L)(hq:q∈criticalIter d c '' littleFill L)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c q)(hB:B∈landingAngles d hd c q)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)
    (hFix:(criticalIter d c)^[n] q=q)
    (hcS:c∈gapSector hd c q A B):
    criticalIter d c '' littleFill L⊆closure (narrowPuzzle hd c n A B) ∧
    ∀k:ℕ,criticalOrbit d c (n*k+1)∈narrowPuzzle hd c n A B:=by
  let f:=criticalIter d c
  let F:=f^[n]
  let K:=littleFill L
  let C:=f '' K
  let V:=sectorBelow hd c A B 1 q
  let W:=connectedComponentIn (F⁻¹' V) c
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 q):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 q):=by simp only [physicalStrip_eq_angle_ray];exact hB
  have hcC:c∈C:=⟨0,h0,criticalIter_zero (by omega:d>0) c⟩
  have hNC:=actual_marked_phase_noncut_of_actual_return hd hn hc.1 L hU hVc hVb hVf hSkip h0 hq hA hAP
  have hK:K⊆filledJuliaSet d c:=fun z hz=>littleCycle_subset_filled hn L
    (mem_littleCycle.2 ⟨0,hn,z,hz,by simp⟩)
  have hCG:C⊆filledJuliaSet d c:=by
    rintro _ ⟨z,hz,rfl⟩
    have e:=hK hz
    rw [←preimage_filledJuliaSet hd c] at e
    exact e
  have hCcon:IsPreconnected C:=(actual_littleFill_connected hd hn L hU hVb hVf hSkip h0).isPreconnected.image _
    (return_continuous d c 1).continuousOn
  have hcV:c∈V:=⟨hcS,by change greenPotential d c c<1;rw [greenPotential_zero_of_mem_filled hd (hCG hcC)];norm_num⟩
  have hTr:=actual_little_phase_truncated_incidence hd hc.1 hAB hB1 one_pos hAL hBL hcC hCG hNC hcV
  have hNo:∀i:ℕ,criticalOrbit d c i≠q:=critical_orbit_cannot_meet_preperiodic hc (m:=0) hn (by simpa [orbitPoint] using hFix)
  have hRet:MapsTo F C C:=by
    rintro _ ⟨z,hz,rfl⟩
    rw [show F (f z)=f (F z) from by dsimp [F];rw [←iterate_succ_apply,iterate_succ_apply']]
    exact mem_image_of_mem f (littleFill_return_invariant L hz)
  have hCOrbit(k:ℕ):F^[k] c∈C:=(hRet.iterate k) hcC
  have hIter(k:ℕ):F^[k] c=criticalOrbit d c (n*k+1):=by
    change (f^[n])^[k] c=f^[n*k+1] 0
    rw [←iterate_mul,iterate_succ_apply,show f 0=c from criticalIter_zero (by omega:d>0) c]
  have hCV(k:ℕ):F^[k] c∈V:=hTr.1 ⟨hCOrbit k,by rw [hIter];exact hNo _⟩
  have hReg:q∉criticalValueSet d c n:=not_mem_criticalValueSet_iff.2 (fun i _ _=>(hNo i).symm)
  have hCW:C⊆closure W:=actual_phase_captured_in_raw_strip hd hc.1 hAB hB1 one_pos hAL hBL hReg hCcon hcC
    (fun z hz=>hRet hz) hTr.2 (by simpa using hCV 1)
  have hSample:narrowSample hd c n A B∈W:=
    (actual_narrow_sample_iff_mark_contact hd hc.1 hAB hB1 one_pos hA hB hAP hFix hReg (a:=c)).2 (hCW hq)
  have hW:narrowPuzzle hd c n A B=W:=by
    rw [actual_narrow_puzzle_eq_raw_component hd hc.1 hAB hB1 hA hB hAP]
    exact (connectedComponentIn_eq hSample).symm
  have hVo:IsOpen V:=((actual_truncated_sector_jordan_domain hd hc.1 one_pos hAB hB1 hAL hBL)).isOpen
  have hCl:closure W⊆W∪(F⁻¹' V)ᶜ:=by
    simpa [F,W] using CutTopology.closure_comp (hVo.preimage (return_continuous d c n)).isClosed_compl c
  rw [hW]
  refine ⟨hCW,?_⟩
  intro k
  rw [←hIter]
  have h:=hCl (hCW (hCOrbit k))
  refine h.resolve_right ?_
  intro he
  exact he (show F^[k] c∈F⁻¹' V from by change F (F^[k] c)∈V; rw [←iterate_succ_apply' F k c];exact hCV (k+1))

/-- Both actual repelling infinite-orbit members of a finite-cut
indistinguishable pair belong to the same marked copy survivor locus
once one satisfies the true narrow recurrence. Unlike wake membership,
this retains the full actual d^n pulled phase graph. -/
theorem actual_paired_narrow_copy_mem {d n:ℕ}(hd:2≤d)(hn:0<n)
    (E:ExteriorData d){a b r:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)(hBP:(phaseAngle B)^(d^n)=phaseAngle B)
    (hrP:r∈parabolicReturnParameters d n)
    (hrA:PeriodicLanded E r (phaseAngle A))(hrB:PeriodicLanded E r (phaseAngle B))
    (haW:a∈Wake E A B r (parameterStrip E (1,(A+B)/2)))
    (hOrb:∀k:ℕ,criticalOrbit d a (n*k+1)∈narrowPuzzle hd a n A B):
    a∈actualNarrowCopy hd E n A B r ∧ b∈actualNarrowCopy hd E n A B r:=by
  let G:=Cut E A B r
  have hLine:CutTopology.Line (multibrotSet d) G r:=by
    unfold G Cut
    rw [completed_parameterRay_eq hd E,completed_parameterRay_eq hd E,strip_zero_phaseAngle,strip_zero_phaseAngle]
    exact actual_ray_pair_line hd E (norm_phaseAngle A) (norm_phaseAngle B) hrA.2.2 hrB.2.2
  have haOff:a∉G:=connectedComponentIn_subset _ _ haW
  have hbOff:b∉G:=by
    intro h
    have he:b∈multibrotSet d∩G:=⟨hb.1,h⟩
    rw [hLine.2] at he
    rw [mem_singleton_iff.1 he] at hb
    obtain ⟨w,hw,hμ⟩:=hrP
    have hs:=hb.2.1 w n hw
    rw [hμ,norm_one] at hs
    exact (lt_irrefl _ hs)
  have hbW:b∈Wake E A B r (parameterStrip E (1,(A+B)/2)):=by
    change b∈connectedComponentIn Gᶜ _
    have haW':a∈connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2)):=haW
    rw [connectedComponentIn_eq haW']
    have hfin:(multibrotSet d∩G).Finite:=by rw [hLine.2];exact finite_singleton r
    exact hCut G hLine.1 hfin haOff hbOff
  refine ⟨⟨ha.1,Or.inr ⟨haW,fun k=>subset_closure (hOrb k)⟩⟩,⟨hb.1,Or.inr ⟨hbW,?_⟩⟩⟩
  intro k
  exact subset_closure ((actual_narrow_critical_orbit_common hd hn ha hb hCut hAB hB1 hAP hBP (n*k+1)).1 (hOrb k))

/-- Genuine one-stage satellite physical link at a true dynamical
little return, with both actual source parameters in its narrow
survivor locus. It does not yet assert compactness/connectedness of
that locus, or a tuned composition across different levels. -/
theorem actual_paired_satellite_link_with_narrow_copy {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b x:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (hx:ExactPeriodicPoint d a x p)
    (L:LittleReturn d a (p*q))(hU:L.U=connectedComponentIn (((criticalIter d a)^[p*q])⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V)(hVb:Bornology.IsBounded L.V)(hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀ i : ℕ, 0 < i → i < p*q → (criticalIter d a)^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L)(hxK:x∈littleFill L)
    {θ φ:ℝ}(hθ:θ∈landingAngles d hd a x)(hφ:φ∈landingAngles d hd a x)
    (hne:phaseAngle θ≠phaseAngle φ)
    (hPer:(phaseAngle θ)^(d^(p*q))=phaseAngle θ)
    (hMin:∀j:ℕ,0<j→(phaseAngle θ)^(d^j)=phaseAngle θ→p*q≤j):
    ∃ u v r z:ℂ,∃ A B:ℝ,Link d p q u v∧A<B∧B-A<1/2∧
      PeriodicLanded E r (phaseAngle A)∧PeriodicLanded E r (phaseAngle B)∧
      ExactPeriodicPoint d r z p∧IsPrimitiveRoot (cycleMultiplier d r z p) q∧
      r∈closure (connectedComponentIn (hyperbolicLocus d) u)∧
      r∈closure (connectedComponentIn (hyperbolicLocus d) v)∧
      (phaseAngle A)^(d^(p*q))=phaseAngle A∧
      (phaseAngle B)^(d^(p*q))=phaseAngle B∧
      (∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j)∧
      a∈actualNarrowCopy hd E (p*q) A B r∧b∈actualNarrowCopy hd E (p*q) A B r∧
      ∃i<p,A∈landingAngles d hd a (orbitPoint d a x i)∧B∈landingAngles d hd a (orbitPoint d a x i)∧
        orbitPoint d a x i∈criticalIter d a '' littleFill L:=by
  have hn:0<p*q:=Nat.mul_pos hx.1 (by omega)
  have hRep:1<‖cycleMultiplier d a x p‖:=ha.2.1 x p hx.periodic
  obtain ⟨i,hi,A,B,_,_,hAB,hB1,hA,hB,hAP,hBP,hAM,hFix,hRepN,hcU,hSm,hEx,hAvoid⟩:=
    actual_repelling_characteristic_sector hd ha.1 hx hRep hn hθ hφ hne hPer hMin
  let y:=orbitPoint d a x i
  have hy:ExactPeriodicPoint d a y p:=exact_periodic_shift hx i
  have hyNe:y≠0:=by
    intro h
    have hμ0:(cycleMultiplier d a y p)=0:=(cycleMultiplier_eq_zero_iff hd a y p).2
      ⟨0,hx.1,by simpa using h⟩
    have hm:=ha.2.1 y p hy.periodic
    rw [hμ0,norm_zero] at hm;linarith
  have hShort:B-A<1/2:=(shortest_actual_gap_lt_inv_degree hd ha.1 hyNe hAB hB1 hA hB
    (fun α β hα hβ hlt h1=>hSm 0 α β (by simpa using hα) (by simpa using hβ) hlt h1)).trans_le
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd))
  have hyC:y∈criticalIter d a '' littleFill L:=actual_global_characteristic_mark_in_little_value_phase
    hd ha.1 hx hn L hU hVb hVf hSkip h0 hxK hi hA hB hcU hAvoid
  have hRec:=actual_satellite_return_implies_narrow_recurrence hd hn ha L hU hVc hVb hVf hSkip h0 hyC
    hAB hB1 hA hB hAP hFix hcU
  obtain ⟨r,hrM,hrP,hrA,hrB,haW,hAll⟩:=
    actual_shortest_portrait_parameter_wake_general hd E hE ha.1 hAB hB1 hn hA hB hAP hBP hFix hRepN hSm
      (fun j α hα=>(hEx j α hα).1)
  have hAL:PeriodicLanded E r (phaseAngle A):=⟨norm_phaseAngle A,⟨p*q,hn,hAP⟩,hrA⟩
  have hBL:PeriodicLanded E r (phaseAngle B):=⟨norm_phaseAngle B,⟨p*q,hn,hBP⟩,hrB⟩
  obtain ⟨u,v,z,hLink,hz,hPrim,hru,hrv,_,_,_⟩:=
    actual_satellite_portrait_parameter_link hd hq E hE ha hy hAB hShort hA hAP hAM hrP hAL hBL haW hAll
  obtain ⟨haC,hbC⟩:=actual_paired_narrow_copy_mem hd hn E ha hb hCut hAB hB1 hAP hBP hrP hAL hBL haW hRec.2
  exact ⟨u,v,r,z,A,B,hLink,hAB,hShort,hAL,hBL,hz,hPrim,hru,hrv,hAP,hBP,hAM,haC,hbC,i,hi,hA,hB,hyC⟩

end GeneralMultibrot.ActualNarrowCopyLocus
