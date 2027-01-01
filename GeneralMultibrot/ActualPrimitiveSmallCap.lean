/-
A trapped actual primitive principal-return branch can be recreated
at an arbitrarily small positive cap inside the genuine old hybrid
chart, without changing its return time, depth, or trapped orbit.
This is essential for the actual lift, not a model-domain assumption.
-/
module
public import GeneralMultibrot.ActualPrimitiveLiftTrackedReturn

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualPrimitiveNestCutAvoidance GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualPairedPrimitiveNest GeneralMultibrot.ActualLiftSatelliteModelSurvivors
open GeneralMultibrot.ActualUniqueDividingFixedPoint GeneralMultibrot.ActualCharacteristicValueRecurrence
open GeneralMultibrot.ActualPrimitiveFirstKingdomCompact GeneralMultibrot.ActualSatelliteTwoSidedChild
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualPrimitiveLiftTrackedReturn
namespace GeneralMultibrot.ActualPrimitiveSmallCap
set_option maxHeartbeats 4000000

theorem actual_central_piece_mono_height {d n:ℕ} (hd:2≤d) {c b:ℂ} {R S:ℝ} (hRS:R≤S):
    centralPiece hd c b R n⊆centralPiece hd c b S n:=by
  apply connectedComponentIn_mono
  intro z hz
  exact ⟨hz.1.trans_le (div_le_div_of_nonneg_right hRS (by positivity)),hz.2⟩

theorem actual_fixed_central_piece_antitone {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈multibrotSet d) (hb:ExactPeriodicPoint d c b 1) {R:ℝ} (hR:0 < R):
    Antitone (centralPiece hd c b R):=by
  have hFwd:MapsTo (fun u:ℂ=>u^d) (actualLandedPhases d hd c b) (actualLandedPhases d hd c b):=by
    intro u hu
    have e:=image_ray_lands hd (globalChart d hd) hc hu.1 1 hu.2
    rw [pow_one,hb.periodic.2] at e
    exact ⟨by simp [norm_pow,hu.1],e⟩
  apply antitone_nat_of_succ_le
  intro n
  exact connectedComponentIn_mono _ (actual_depth_puzzle_region_nested hd c hFwd hR n)

theorem actual_central_critical_membership_any_height {d n j:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1) {R S:ℝ} (hR:0 < R) (hS:0 < S):
    criticalOrbit d c j∈centralPiece hd c b R n↔criticalOrbit d c j∈centralPiece hd c b S n:=by
  simpa only [centralPiece,criticalOrbit_zero] using
    actual_normalized_critical_puzzle_height hd hc hb n 0 j
      (show 0 < R/(d:ℝ)^n by positivity) (show 0 < S/(d:ℝ)^n by positivity)

/-- Any true dividing fixed portrait has the first iterate in a
different gap from the zero-containing gap. In particular no true
central piece has first positive return one. -/
theorem actual_critical_value_outside_all_central_pieces {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    {R:ℝ} (hR:0 < R) (n:ℕ):
    criticalOrbit d c 1∉centralPiece hd c b R n:=by
  have hRep:=hc.2.1 b 1 hb.periodic
  have hFix:criticalIter d c b=b:=hb.periodic.2
  obtain ⟨q,hq,A,B,hG,hB1,hAP,hAM,hcS⟩:=
    actual_repelling_dividing_fixed_characteristic hd hc.1 hFix hRep hDiv
  obtain ⟨C,D,hCD,hD1,h0,hC,hD,_⟩:=
    actual_characteristic_to_critical_bijective hd hq hc.1 hFix hRep hG hB1 hcS hAP hAM
  have hNe:phaseAngle A≠phaseAngle C:=by
    intro he
    have hAf:(phaseAngle A)^(d^1)=phaseAngle A:=by simpa only [pow_one,he] using hC
    exact (show ¬q≤1 by omega) (hAM 1 one_pos hAf)
  have hOpp:=other_adjacent_gap_in_opposite_side hd hc.1 hG hB1 hCD hD1 hNe
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hG.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hG.2.1
  have hDis:Disjoint (gapSector hd c b A B)
      (connectedComponentIn (actualClosedRay hd c A b∪actualClosedRay hd c B b)ᶜ
        (physicalStrip hd c (1,(B+A+1)/2))):=
    (dynamical_ray_pair_two_components hd hc.1 hG.2.2.1 hB1 hAL hBL).2.2.1
  have hΘ0:pulledPhases d 0 (actualLandedPhases d hd c b)=actualLandedPhases d hd c b:=by
    ext u
    simp only [pulledPhases,mem_setOf_eq,pow_zero,pow_one]
    exact ⟨fun h=>h.2,fun h=>⟨h.1,h⟩⟩
  have h0Eq:centralPiece hd c b R 0=sectorBelow hd c C D R b:=by
    rw [centralPiece,hΘ0,pow_zero,div_one]
    exact actual_central_depth_zero_eq_critical_gap hd hc.1 hR hCD hD1 h0
  intro hz
  have hZ:=actual_fixed_central_piece_antitone hd hc.1 hb hR (Nat.zero_le n) hz
  rw [criticalOrbit_one_of_pos (by omega:0 < d),h0Eq] at hZ
  exact disjoint_left.1 hDis hcS (hOpp hZ.1)

theorem actual_fixed_central_piece_nice {d n:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1) {R:ℝ} (hR:0 < R):
    ∀k:ℕ,Disjoint ((criticalIter d c)^[k] '' frontier (centralPiece hd c b R n)) (centralPiece hd c b R n):=by
  have hFwd:MapsTo (fun u:ℂ=>u^d) (actualLandedPhases d hd c b) (actualLandedPhases d hd c b):=by
    intro u hu
    have e:=image_ray_lands hd (globalChart d hd) hc.1 hu.1 1 hu.2
    rw [pow_one,hb.periodic.2] at e
    exact ⟨by simp [norm_pow,hu.1],e⟩
  exact actual_puzzle_component_nice hd hc.1 (actual_fixed_full_portrait_finite hd hc hb)
    hFwd (fun u hu=>⟨b,hu.2⟩) hR n 0

/-- Recreate the actual branch with all finite intermediate model images
inside the old chart. Trapping and return minimality are independent
of the positive cap height. -/
theorem actual_trapped_primitive_branch_small_cap {d n k s:ℕ} (hd:2≤d) (hs:0 < s)
    {c:ℂ} {T:TrackedReturn d hd c n} (C:ModelChart T) {b:ℂ}
    (hb:ExactPeriodicPoint d C.a b 1)
    {R:ℝ} (hR:0 < R)
    (hAvoid:Disjoint (closure (centralPiece hd C.a b R (k+1)))
      (completeRaySet hd C.a (pulledPhases d k (actualLandedPhases d hd C.a b))))
    (hRet:criticalOrbit d C.a s∈centralPiece hd C.a b R (k+1))
    (hFirst:∀i:ℕ,0 < i→i < s→criticalOrbit d C.a i∉centralPiece hd C.a b R (k+1))
    (hTrap:∀j:ℕ,criticalOrbit d C.a (s*j)∈centralPiece hd C.a b R (k+1+s)):
    ∃R'>0, R'≤R∧∃N:LittleReturn d C.a s,
      N.V=centralPiece hd C.a b R' (k+1)∧N.U=centralPiece hd C.a b R' (k+1+s)∧
      N.U=connectedComponentIn (((criticalIter d C.a)^[s]) ⁻¹' N.V) 0∧
      (0:ℂ)∈littleFill N∧IsPreconnected N.V∧Bornology.IsBounded N.V∧IsPreconnected N.Vᶜ∧
      (∀z∈N.U,∀i:ℕ,0 < i→i < s→(criticalIter d C.a)^[i] z≠0)∧
      (∀j≤s,((criticalIter d C.a)^[j]) '' N.V⊆C.J '' C.V0)∧
      (∀i < s,∀j < s,i≠j → Disjoint ((criticalIter d C.a)^[i] '' littleFill N)
        ((criticalIter d C.a)^[j] '' littleFill N)):=by
  have hChart:IsOpen (C.J '' C.V0):=C.OpenJ C.V0 C.Vo (C.VU.trans (subset_closure.trans T.L.closureIn))
  have hK:filledJuliaSet d C.a⊆C.J '' C.V0:=C.Img ▸ image_mono C.KV
  obtain ⟨H,hH,hCap⟩:=actual_small_model_cap_all_images (m:=s) hd hChart hK
  let R':=min R (H/(d:ℝ))
  have hR':0 < R':=lt_min hR (by positivity)
  have hRS:R'≤R:=min_le_left _ _
  have hShield:Disjoint (closure (centralPiece hd C.a b R' (k+1)))
      (completeRaySet hd C.a (pulledPhases d k (actualLandedPhases d hd C.a b))):=
    hAvoid.mono_left (closure_mono (actual_central_piece_mono_height hd hRS))
  have hRet':criticalOrbit d C.a s∈centralPiece hd C.a b R' (k+1):=
    (actual_central_critical_membership_any_height hd C.ha hb hR hR').1 hRet
  have hFirst'(i:ℕ)(hi:0 < i)(his:i < s):criticalOrbit d C.a i∉centralPiece hd C.a b R' (k+1):=
    fun hh=>hFirst i hi his ((actual_central_critical_membership_any_height hd C.ha hb hR hR').2 hh)
  obtain ⟨N,hNV,hNU,hEq,hNConn,hNB,hNF,hSkip,_⟩:=
    actual_primitive_central_first_return_branch hd hs C.ha hb hR' hShield hRet' hFirst'
  have hN0:(0:ℂ)∈littleFill N:=by
    change ∀j:ℕ,((criticalIter d C.a)^[s])^[j] 0∈N.U
    intro j
    rw [←iterate_mul,hNU]
    exact (actual_central_critical_membership_any_height hd C.ha hb hR hR').1 (hTrap j)
  have hGreen:N.V⊆{z:ℂ|greenPotential d C.a z < H/(d:ℝ)}:=by
    intro z hz
    rw [hNV] at hz
    have hG:greenPotential d C.a z < R'/(d:ℝ)^(k+1):=(connectedComponentIn_subset _ _ hz).1
    have hD:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
    exact hG.trans_le ((div_le_self hR'.le (one_le_pow₀ hD)).trans (min_le_right _ _))
  have h0U:0∈N.U:=littleFill_subset_U N hN0
  have hNice:∀k:ℕ,Disjoint ((criticalIter d C.a)^[k] '' frontier N.V) N.V:=by
    rw [hNV]
    exact actual_fixed_central_piece_nice hd C.ha hb hR'
  have hPrim:=actual_primitive_first_return_little_phases_disjoint hd hs N hEq hNB h0U hNice
    (fun i hi his=>by rw [hNV];exact hFirst' i hi his)
  exact ⟨R',hR',hRS,N,hNV,hNU,hEq,hN0,hNConn,hNB,hNF,hSkip,hCap N.V hGreen,hPrim⟩

end GeneralMultibrot.ActualPrimitiveSmallCap
