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
public import GeneralMultibrot.ActualNarrowCopyLocus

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
open GeneralMultibrot.ActualNarrowCopyLocus
namespace GeneralMultibrot.ActualPrimitiveRawSurvivorFromTrappedReturn
set_option maxHeartbeats 2200000

/-- Source actual little filled critical-value phase with a genuine
characteristic marked vertex is contained in the marked return source
closure, and every critical value return lies in the OPEN narrow
puzzle (the actual critical orbit does not meet the periodic mark). -/
theorem actual_trapped_return_implies_narrow_recurrence {d n:ℕ}(hd:2≤d)(hn:0<n)
    {c q:ℂ}(hc:c∈multibrotSet d)(hNo:∀i:ℕ,criticalOrbit d c i≠q)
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
  have hNC:=actual_marked_phase_noncut_of_actual_return hd hn hc L hU hVc hVb hVf hSkip h0 hq hA hAP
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
  have hTr:=actual_little_phase_truncated_incidence hd hc hAB hB1 one_pos hAL hBL hcC hCG hNC hcV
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
  have hCW:C⊆closure W:=actual_phase_captured_in_raw_strip hd hc hAB hB1 one_pos hAL hBL hReg hCcon hcC
    (fun z hz=>hRet hz) hTr.2 (by simpa using hCV 1)
  have hSample:narrowSample hd c n A B∈W:=
    (actual_narrow_sample_iff_mark_contact hd hc hAB hB1 one_pos hA hB hAP hFix hReg (a:=c)).2 (hCW hq)
  have hW:narrowPuzzle hd c n A B=W:=by
    rw [actual_narrow_puzzle_eq_raw_component hd hc hAB hB1 hA hB hAP]
    exact (connectedComponentIn_eq hSample).symm
  have hVo:IsOpen V:=((actual_truncated_sector_jordan_domain hd hc one_pos hAB hB1 hAL hBL)).isOpen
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


/-- A genuinely injective critical orbit cannot meet a periodic
marked point, with no assumption on other cycles or multipliers. -/
theorem actual_injective_critical_orbit_avoids_periodic {d n:ℕ}
    {c q:ℂ}(hn:0<n)(hInj:Injective (criticalOrbit d c))
    (hFix:(criticalIter d c)^[n] q=q):
    ∀i:ℕ,criticalOrbit d c i≠q:=by
  intro i hi
  have he:criticalOrbit d c (n+i)=criticalOrbit d c i:=by
    change (criticalIter d c)^[n+i] 0=(criticalIter d c)^[i] 0
    rw[iterate_add_apply,show (criticalIter d c)^[i] 0=q from hi,hFix]
  have hEq:=hInj he
  omega
end GeneralMultibrot.ActualPrimitiveRawSurvivorFromTrappedReturn
