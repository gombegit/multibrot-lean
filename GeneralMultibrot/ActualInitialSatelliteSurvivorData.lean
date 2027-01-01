/-
Private general-degree Multibrot. Initial global satellite-return
survivor criterion and actual marked-intersection data. Together
with later chart survivor characterizations they permit transfer of
any future periodic mark through a finite sequence of real ancestors.
-/
module
public import GeneralMultibrot.ActualSatelliteMarkedIntersections
public import GeneralMultibrot.ActualSatelliteSurvivorsCap

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualSatelliteMarkedIntersections GeneralMultibrot.ActualSatelliteSurvivorsCap
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualFixedPortraitTransitive
noncomputable section
namespace GeneralMultibrot.ActualInitialSatelliteSurvivorData
set_option maxHeartbeats 1900000

/-- Exact direct satellite-child membership in the current genuine
polynomial model, without any old LittleReturn or straightening
chart. A point's q-return value orbit must stay in the true open
characteristic gap; only avoidance of its actual marked divider is
needed for the forward direction. -/
theorem actual_satellite_survivor_characterization {d q:ℕ} (hd:2≤d) (hcq:0<q)
    {c b:ℂ} (hc:c∈multibrotSet d) (L:LittleReturn d c q)
    {A B:ℝ} (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b)
    (hChildClosed:criticalIter d c '' littleFill L⊆closure (gapSector hd c b A B))
    (hChildExact:littleFill L=(criticalIter d c) ⁻¹' (criticalIter d c '' littleFill L))
    (hSurvivor:∀w∈filledJuliaSet d c,
      (∀j:ℕ,((criticalIter d c)^[q])^[j] w∈gapSector hd c b A B)→w∈criticalIter d c '' littleFill L)
    {z:ℂ} (hz:z∈filledJuliaSet d c)
    (hAvoid:∀j:ℕ,((criticalIter d c)^[q])^[j] (criticalIter d c z)≠b) :
    z∈littleFill L ↔ ∀j:ℕ,((criticalIter d c)^[q])^[j] (criticalIter d c z)∈gapSector hd c b A B := by
  let f:=criticalIter d c
  let F:=f^[q]
  let K:=littleFill L
  let T:=gapSector hd c b A B
  let K1:=f '' K
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hB
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have hK1K:K1⊆filledJuliaSet d c:=by
    rintro _ ⟨w,hw,rfl⟩
    have e:w∈filledJuliaSet d c:=littleCycle_subset_filled hcq L (mem_littleCycle.2 ⟨0,hcq,w,hw,rfl⟩)
    rw [←preimage_filledJuliaSet hd c] at e
    exact e
  have hK1Inv:MapsTo F K1 K1:=by
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨F w,littleFill_return_invariant L hw,?_⟩
    change f (f^[q] w)=f^[q] (f w)
    rw [←iterate_succ_apply' f q w,iterate_succ_apply f q w]
  constructor
  · intro h j
    have hVal:F^[j] (f z)∈K1:=(hK1Inv.iterate j) (mem_image_of_mem f h)
    have hCl:F^[j] (f z)∈closure T:=hChildClosed hVal
    rcases CutTopology.closure_comp hLine.1 _ hCl with hIn|hCut
    · exact hIn
    · have e:F^[j] (f z)∈({b}:Set ℂ):=hLine.2 ▸
        (show F^[j] (f z)∈filledJuliaSet d c∩(actualClosedRay hd c A b∪actualClosedRay hd c B b) from
          ⟨hK1K hVal,hCut⟩)
      exact (hAvoid j e).elim
  · intro h
    have hVal:f z∈filledJuliaSet d c:=by
      rw [←preimage_filledJuliaSet hd c] at hz
      exact hz
    have e:f z∈K1:=hSurvivor _ hVal h
    rw [hChildExact]
    exact e

/-- Actual initial satellite phase intersection invariant, specialized
to a genuine first satellite q-return. The generic propagation proof
is instantiated at period one with the entire actual filled Julia. -/
theorem actual_initial_satellite_marked_intersections {d q:ℕ} (hd:2≤d) (hq:2≤q)
    {c b:ℂ} (hc:c∈multibrotSet d) (hFix:criticalIter d c b=b)
    (hRep:1<‖cycleMultiplier d c b 1‖)
    (L:LittleReturn d c q)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[q]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀i:ℕ, 0 < i → i < q → (criticalIter d c)^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L) (hb:b∈littleFill L)
    {A:ℝ} (hA:A∈landingAngles d hd c b)
    (hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→q≤k) :
    markedIntersectionInvariant hd c q (littleFill L) := by
  have hp1:IsPeriodicPt (criticalIter d c) 1 b:=hFix
  have hp:ExactPeriodicPoint d c b 1:=⟨one_pos,le_antisymm (hp1.minimalPeriod_le one_pos) (hp1.minimalPeriod_pos one_pos)⟩
  obtain ⟨hKInv,hMod,hOld⟩:=actual_global_initial_marked_parent hd c
  have hSub:littleFill L⊆filledJuliaSet d c:=by
    intro z hz
    have hq0:0<q:=by omega
    exact littleCycle_subset_filled hq0 L (mem_littleCycle.2 ⟨0,hq0,z,hz,rfl⟩)
  let L' : LittleReturn d c (1*q) :=
    { U:=L.U,V:=L.V,Uopen:=L.Uopen,Vopen:=L.Vopen,compactClosure:=L.compactClosure,
      closureIn:=L.closureIn,
      maps:=by simpa only [Nat.one_mul] using L.maps,
      frontierAvoid:=by simpa only [Nat.one_mul] using L.frontierAvoid,
      noncritical:=by simpa only [Nat.one_mul] using L.noncritical }
  have he:littleFill L'=littleFill L:=by
    ext z
    simp only [mem_littleFill,Nat.one_mul,L']
  have hU':L'.U=connectedComponentIn (((criticalIter d c)^[1*q]) ⁻¹' L'.V) 0:=by
    simpa only [Nat.one_mul] using hU
  have hSkip':∀z∈L'.U,∀i:ℕ, 0 < i → i < 1*q →(criticalIter d c)^[i] z≠0:=by
    simpa only [Nat.one_mul] using hSkip
  have e:=actual_satellite_marked_intersections (p:=1) hd hq hc hp hRep
    (show filledJuliaSet d c⊆filledJuliaSet d c from subset_rfl) hKInv hMod hOld
    L' hU' hVc hVb hVf hSkip' (he.symm ▸ h0) (he.symm ▸ hb) (he.symm ▸ hSub) hA
    (by simpa only [Nat.one_mul] using hAP) (by simpa only [Nat.one_mul] using hAM)
  simpa only [Nat.one_mul,he] using e

/-- Initial actual fixed-portrait satellite recurrence with same true
source geometry, exact arbitrary-small cap, AND the common higher-mark
survivor membership and actual shared phase-access invariant. -/
theorem actual_initial_satellite_return_marked_survivors {d q:ℕ} (hd:2≤d) (hq:2≤q)
    {c b:ℂ} (hc:c∈multibrotSet d) (hFix:criticalIter d c b=b)
    (hRep:1<‖cycleMultiplier d c b 1‖)
    {A B H:ℝ} (hH:0<H) (hG:NextGap (landingAngles d hd c b) A B)
    (hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hAM:∀ k:ℕ, 0<k→(phaseAngle A)^(d^k)=phaseAngle A→q≤k)
    (hOrb:∀j:ℕ,((criticalIter d c)^[q])^[j] c∈gapSector hd c b A B) :
    ∃ L : LittleReturn d c q,
      L.U=connectedComponentIn (((criticalIter d c)^[q]) ⁻¹' L.V) 0 ∧
      IsPreconnected L.V ∧ Bornology.IsBounded L.V ∧ IsPreconnected L.Vᶜ ∧
      (∀ z∈L.U,∀ i:ℕ, 0 < i → i < q → (criticalIter d c)^[i] z≠0) ∧
      (0:ℂ)∈littleFill L ∧ b∈littleFill L ∧
      markedIntersectionInvariant hd c q (littleFill L) ∧
      L.V⊆{z:ℂ|greenPotential d c z<H/(d:ℝ)} ∧
      (∀z∈filledJuliaSet d c, (∀j:ℕ,((criticalIter d c)^[q])^[j] (criticalIter d c z)≠b)→
        (z∈littleFill L ↔ ∀j:ℕ,((criticalIter d c)^[q])^[j] (criticalIter d c z)∈gapSector hd c b A B)) := by
  obtain ⟨L,hLsub,hLVc,hLVb,hLVf,hSkip,h0,hb1,hc1,hCon,hNC,hClosed,hExact,hSurv,hCap⟩:=
    actual_fixed_satellite_return_with_value_survivors_cap hd hq hc hFix hRep hH hG hB1 hAP hAM hOrb
  have hb:b∈littleFill L:=by
    rw [hExact]
    change criticalIter d c b∈criticalIter d c '' littleFill L
    rwa [hFix]
  have hMarks:=actual_initial_satellite_marked_intersections hd hq hc hFix hRep L
    hLsub hLVc hLVb hLVf hSkip h0 hb hG.1 hAP hAM
  exact ⟨L,hLsub,hLVc,hLVb,hLVf,hSkip,h0,hb,hMarks,hCap,fun z hz hAvoid=>
    actual_satellite_survivor_characterization hd (by omega) hc L hG.1 hG.2.1 hClosed hExact hSurv hz hAvoid⟩

end GeneralMultibrot.ActualInitialSatelliteSurvivorData
