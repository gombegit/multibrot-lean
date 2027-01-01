/-
Actual first landing to the base first child W0 extends
univalently to V0. An actual noncentral excursion returning to
W0 adds at most one degree-d factor. These are the true
dynamical inputs for KL §2.6 Lemma 2.15 (P1).
-/
module
public import GeneralMultibrot.ActualKLAllDynastyTelescopes

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualKLFiberTelescope
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualCommonFirstKingdomItinerary
open GeneralMultibrot.ActualPrimitiveNestCutAvoidance GeneralMultibrot.ActualShieldedGPLBranches
open GeneralMultibrot.ActualGenericPuzzleJordan GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualPuzzleDomainMapping GeneralMultibrot.ActualCriticalPairPuzzleItinerary
open GeneralMultibrot.ActualCommonYoccozItinerary GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualValuePhaseRawCore GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
namespace GeneralMultibrot.ActualKLBaseLandingExtension
set_option maxHeartbeats 6000000

theorem actual_central_piece_base_properties {d l:ℕ} (hd:2≤d)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R):
    let V:=centralPiece hd c b R l
    IsOpen V∧IsPreconnected V∧Bornology.IsBounded V∧IsPreconnected Vᶜ∧(0:ℂ)∈V:=by
  have hFin:=ActualRelativeFirstKingdom.actual_fixed_full_portrait_finite hd hc hb
  have hLand(u:ℂ)(hu:u∈pulledPhases d l (actualLandedPhases d hd c b)):∃z,
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 z):=
    pulled_initial_portrait_lands hd hc.1 hu
  have hProps:=actual_puzzle_region_open_bounded hd hc.1 (pulledPhases_finite hd hFin)
    (fun u hu=>hu.1) hLand (R/(d:ℝ)^l)
  exact ⟨hProps.1.connectedComponentIn,isPreconnected_connectedComponentIn,
    hProps.2.subset (connectedComponentIn_subset _ _),
    actual_puzzle_component_full hd hc.1 (pulledPhases_finite hd hFin) (fun u hu=>hu.1) hLand (by positivity) 0,
    mem_connectedComponentIn (by simpa only [criticalOrbit_zero] using
      (actual_criticalOrbit_avoids_fixed_depth_cut hd hc hb.periodic.2 hR 0 l))⟩

/-- A genuine inverse component of any central finite puzzle
piece is an actual higher-depth component. -/
theorem actual_inverse_central_piece_at_depth {d l m:ℕ} (hd:2≤d)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (a:ℂ) (hRet:(criticalIter d c)^[m] a∈centralPiece hd c b R l):
    connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' centralPiece hd c b R l) a=
      connectedComponentIn (puzzleRegion hd c (pulledPhases d (l+m) (actualLandedPhases d hd c b)) (R/(d:ℝ)^(l+m))) a:=by
  let B:=puzzleRegion hd c (pulledPhases d l (actualLandedPhases d hd c b)) (R/(d:ℝ)^l)
  have hEq:centralPiece hd c b R l=connectedComponentIn B ((criticalIter d c)^[m] a):=connectedComponentIn_eq hRet
  rw [hEq]
  exact actual_depth_component_iterate_preimage hd hc.1 (A:=actualLandedPhases d hd c b)
    (fun u hu=>hu.1) R l m (connectedComponentIn_subset _ _ hRet)

/-- True first landing at W (first child of V) admits a
biholomorphic extension onto V. The proof detects any possible
critical point in an intermediate component, then shows the
marked orbit would have entered W too early. -/
theorem actual_first_landing_to_child_extends_univalently {d l r m:ℕ} (hd:2≤d) (hr:0 < r)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R)
    (hFirst:∀i:ℕ,0 < i→i < r→criticalOrbit d c i∉centralPiece hd c b R l)
    {a:ℂ} (hHit:(criticalIter d c)^[m] a∈centralPiece hd c b R (l+r))
    (hBefore:∀i<m,(criticalIter d c)^[i] a∉centralPiece hd c b R (l+r)):
    let V:=centralPiece hd c b R l
    let P:=connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' V) a
    BijOn ((criticalIter d c)^[m]) P V∧
    FiberBound ((criticalIter d c)^[m]) P V 1∧
    (∀D:Set ℂ,IsCompact D→D⊆V→IsCompact (P∩((criticalIter d c)^[m]) ⁻¹' D)):=by
  let f:=criticalIter d c
  let V:=centralPiece hd c b R l
  let W:=centralPiece hd c b R (l+r)
  let P:=connectedComponentIn (f^[m] ⁻¹' V) a
  have hAnti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  have hRet:f^[m] a∈V:=hAnti (by omega) hHit
  obtain ⟨hVo,hVc,hVb,hVf,_⟩:=actual_central_piece_base_properties (l:=l) hd hc hb hR
  have hImg(i:ℕ)(hi:i≤m):f^[i] '' P=connectedComponentIn (f^[m-i] ⁻¹' V) (f^[i] a):=
    phase_image_component hd c hi hVo hVb hRet
  have hSkip:∀z∈P,∀i<m,f^[i] z≠0:=by
    intro z hz i hi hzero
    let j:=m-i
    have hj:0 < j:=by dsimp [j];omega
    let Q:=connectedComponentIn (f^[j] ⁻¹' V) (f^[i] a)
    have h0:0∈Q:=by
      change (0:ℂ)∈connectedComponentIn (f^[m-i] ⁻¹' V) (f^[i] a)
      rw [←hImg i hi.le]
      exact ⟨z,hz,hzero⟩
    have hQ:Q=connectedComponentIn (f^[j] ⁻¹' V) 0:=connectedComponentIn_eq h0
    have hRet0:criticalOrbit d c j∈V:=(connectedComponentIn_subset _ _ : Q⊆f^[j] ⁻¹' V) h0
    have hJR:r≤j:=by
      by_contra! hlt
      exact hFirst j hj hlt hRet0
    have hA:f^[i] a∈Q:=by
      apply mem_connectedComponentIn
      change f^[j] (f^[i] a)∈V
      rw [←iterate_add_apply,show j+i=m by dsimp [j];omega]
      exact hRet
    have hDepth:Q=centralPiece hd c b R (l+j):=hQ.trans
      (actual_inverse_central_piece_at_depth hd hc hb 0 hRet0)
    exact hBefore i hi (hAnti (by omega) (hDepth ▸ hA))
  have hInj:=actual_full_noncritical_iterate_inj hd c hVo hVb hVf hRet hSkip
  have hImage:f^[m] '' P=V:=by
    have he:=hImg m le_rfl
    have hC:connectedComponentIn V (f^[m] a)=V:=subset_antisymm (connectedComponentIn_subset _ _)
      (hVc.subset_connectedComponentIn hRet subset_rfl)
    simpa only [Nat.sub_self,iterate_zero,id_eq,preimage_id,hC] using he
  have hMap:MapsTo (f^[m]) P V:=fun z hz=>hImage ▸ mem_image_of_mem _ hz
  have hSur:SurjOn (f^[m]) P V:=fun w hw=>hImage.symm ▸ hw
  refine ⟨⟨hMap,hInj,hSur⟩,?_,fun D hD hDV=>component_preimage_compact hd c hVo hVb hD hDV⟩
  intro w hw
  exact ⟨⟨fun _=>⟨0,by decide⟩,fun x y he=>Subtype.ext (hInj x.2.1 y.2.1 (x.2.2.trans y.2.2.symm))⟩⟩

/-- A complete true first-return excursion starting in W and
returning to W extends onto V with at most d actual inverse
labels. The part after the initial central V-return is the
already verified univalent landing extension. -/
theorem actual_base_child_return_extension_bound {d n r m:ℕ} (hd:2≤d) (hr:0 < r) (hm:0 < m)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    {R:ℝ} (hR:0 < R)
    (hShield:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (hRet0:criticalOrbit d c r∈centralPiece hd c b R (n+1))
    (hFirst:∀i:ℕ,0 < i→i < r→criticalOrbit d c i∉centralPiece hd c b R (n+1))
    {a:ℂ} (ha:a∈centralPiece hd c b R (n+1+r))
    (hHit:(criticalIter d c)^[m] a∈centralPiece hd c b R (n+1+r))
    (hBefore:∀i:ℕ,0 < i→i < m→(criticalIter d c)^[i] a∉centralPiece hd c b R (n+1+r)):
    let V:=centralPiece hd c b R (n+1)
    let P:=connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' V) a
    P⊆centralPiece hd c b R (n+1+r)∧
    FiberBound ((criticalIter d c)^[m]) P V d:=by
  let f:=criticalIter d c
  let V:=centralPiece hd c b R (n+1)
  let W:=centralPiece hd c b R (n+1+r)
  let P:=connectedComponentIn (f^[m] ⁻¹' V) a
  have hAnti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  have hWV:W⊆V:=hAnti (by omega)
  obtain ⟨hVo,hVc,hVb,hVf,h0V⟩:=actual_central_piece_base_properties (l:=n+1) hd hc hb hR
  have hRet:f^[m] a∈V:=hWV hHit
  have hWEq:connectedComponentIn (f^[r] ⁻¹' V) 0=W:=
    actual_inverse_central_piece_at_depth hd hc hb 0 hRet0
  obtain ⟨_,_,_,_,_,hImg,hInter,_,_,_⟩:=
    actual_shielded_first_return_branch hd hr hc hb hDiv hR hShield h0V hRet0 hFirst
  have hRW:r≤m:=by
    by_contra! hlt
    exact hInter a (hWEq.symm ▸ ha) m hm hlt (subset_closure hRet)
  have hNext:f^[r] a∈V:=by
    change (criticalIter d c)^[r] a∈centralPiece hd c b R (n+1)
    rw [←hImg]
    exact ⟨a,hWEq.symm ▸ ha,rfl⟩
  let j:=m-r
  let Q:=connectedComponentIn (f^[j] ⁻¹' V) (f^[r] a)
  have hHit':f^[j] (f^[r] a)∈W:=by
    rw [←iterate_add_apply,show j+r=m by dsimp [j];omega]
    exact hHit
  have hBefore'(i:ℕ)(hi:i<j):f^[i] (f^[r] a)∉W:=by
    rw [←iterate_add_apply]
    exact hBefore (i+r) (by omega) (by dsimp [j] at hi;omega)
  have hLand:=actual_first_landing_to_child_extends_univalently hd hr hc hb hR hFirst hHit' hBefore'
  have hQPhase:f^[r] '' P=Q:=phase_image_component hd c hRW hVo hVb hRet
  have hQEq:Q=connectedComponentIn (puzzleRegion hd c (pulledPhases d (n+1+j) (actualLandedPhases d hd c b))
       (R/(d:ℝ)^(n+1+j))) (f^[r] a):=actual_inverse_central_piece_at_depth hd hc hb _ (hWV hHit')
  have hQSub:Q⊆V:=by
    let B(i:ℕ):=puzzleRegion hd c (pulledPhases d i (actualLandedPhases d hd c b)) (R/(d:ℝ)^i)
    have hFwd:=actual_fixed_portrait_forward hd hc.1 hb.periodic.2
    have hAntB:Antitone B:=antitone_nat_of_succ_le (actual_depth_puzzle_region_nested hd c hFwd hR)
    rw [hQEq]
    apply (connectedComponentIn_mono (f^[r] a) (hAntB (by omega : n+1≤n+1+j))).trans
    exact (connectedComponentIn_eq hNext).symm.subset
  have hPMap:MapsTo (f^[r]) P Q:=fun z hz=>hQPhase ▸ mem_image_of_mem _ hz
  have hPSub:P⊆W:=by
    have hPre:P⊆f^[r] ⁻¹' V:=fun z hz=>hQSub (hPMap hz)
    have hCC:(connectedComponentIn (f^[r] ⁻¹' V) a)=W:=by
      rw [←hWEq]
      exact (connectedComponentIn_eq (hWEq.symm ▸ ha)).symm
    rw [←hCC]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hRet) hPre
  have hBoundW:= (actual_shielded_child_all_fiber_bound hd hr hc hb hR hShield hRet0
    (fun i hi hir h=>hFirst i hi hir (hAnti (by omega) h))).2
  have hBoundP:FiberBound (f^[r]) P Q d:=hBoundW.mapsTo_mono hPSub hQSub
  have hBoundQ:FiberBound (f^[j]) Q V 1:=hLand.2.1
  have hB:=hBoundP.comp hPMap hBoundQ
  refine ⟨hPSub,?_⟩
  have he:j+r=m:=by dsimp [j];omega
  simpa only [←iterate_add,he,one_mul,f] using hB

end GeneralMultibrot.ActualKLBaseLandingExtension
