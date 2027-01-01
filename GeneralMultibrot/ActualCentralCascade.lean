/-
Exact actual preimages under a sole-critical degree-d return, and
central cascade depths. This supplies the first/second (unspoiled)
child distinction for KL modified principal nests.
-/
module
public import GeneralMultibrot.ActualGenericPuzzleJordan

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualReturnDegree GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualCommonFirstKingdomItinerary GeneralMultibrot.ActualCriticalPairPuzzleItinerary
open GeneralMultibrot.ActualGenericPuzzleJordan GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualPrimitiveNestCutAvoidance
open GeneralMultibrot.ActualPairedPrimitiveNest GeneralMultibrot.ActualFavoriteChild
namespace GeneralMultibrot.ActualCentralCascade
set_option maxHeartbeats 4000000

/-- For a genuine sole-critical return branch, the preimage within
its actual source of any open connected target containing the
critical value is the entire marked inverse component. -/
theorem actual_return_critical_target_full_preimage {d r:ℕ} (hd:2≤d) (hr:0 < r)
    {c:ℂ} (L:LittleReturn d c r)
    (hEq:L.U=connectedComponentIn (((criticalIter d c)^[r]) ⁻¹' L.V) 0)
    (hVb:Bornology.IsBounded L.V) (hVF:IsPreconnected L.Vᶜ)
    (h0:(0:ℂ)∈L.U)
    (hSkip:∀z∈L.U,∀i:ℕ,0 < i→i < r→(criticalIter d c)^[i] z≠0)
    {W:Set ℂ} (hWo:IsOpen W) (hWc:IsPreconnected W) (hWV:W⊆L.V)
    (hHit:criticalOrbit d c r∈W):
    L.U∩((criticalIter d c)^[r]) ⁻¹' W=
      connectedComponentIn (((criticalIter d c)^[r]) ⁻¹' W) 0:=by
  let F:=(criticalIter d c)^[r]
  have hUnique:∀z∈L.U,F z=F 0→z=0:=by
    intro z hz he
    exact critical_return_fiber_unique hd c hr L.Vopen hVb hVF (L.maps h0) (hEq ▸ hSkip) z (hEq ▸ hz) he
  have hC:IsPreconnected (L.U∩F ⁻¹' W):=
    proper_preimage_connected_of_one_fiber (return_continuous d c r) (iterate_isOpenMap hd c r) L.Uopen
      (fun D hD hDV=>return_preimage_compact L hD hDV) h0 hUnique hWo hWc hWV hHit
  refine subset_antisymm (hC.subset_connectedComponentIn ⟨h0,hHit⟩ inter_subset_right) ?_
  exact subset_inter (hEq.symm ▸ connectedComponentIn_mono _ (preimage_mono hWV)) (connectedComponentIn_subset _ _)

/-- A central cascade of true successive visits to the first child
forces actual deeper central pullbacks, not just equal orbit levels. -/
theorem actual_central_cascade_prefix {d n r k:ℕ} (hd:2≤d) (hr:0 < r)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R)
    (hShield:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (hRet:criticalOrbit d c r∈centralPiece hd c b R (n+1))
    (hFirst:∀i:ℕ,0 < i→i < r→criticalOrbit d c i∉centralPiece hd c b R (n+1))
    (hCentral:∀j < k,criticalOrbit d c (r*j)∈centralPiece hd c b R (n+1+r)):
    ∀l:ℕ,0 < l→∀j:ℕ,j+l≤k→criticalOrbit d c (r*j)∈centralPiece hd c b R (n+1+r*l):=by
  let D:=n+1
  let f:=criticalIter d c
  let Y:=centralPiece hd c b R
  have hAnti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  obtain ⟨L,hLV,hLU,hEq,hVC,hVB,hVF,hSkip,_⟩:=
    actual_primitive_central_first_return_branch hd hr hc hb hR hShield hRet hFirst
  have h0U:(0:ℂ)∈L.U:=by
    rw [hLU]
    exact mem_connectedComponentIn (by simpa only [criticalOrbit_zero] using
      actual_criticalOrbit_avoids_fixed_depth_cut hd hc hb.periodic.2 hR 0 (D+r))
  intro l hl
  induction l,hl using Nat.le_induction with
  | base =>
    intro j hj
    change criticalOrbit d c (r*j)∈centralPiece hd c b R (n+1+r*1)
    simpa only [mul_one] using hCentral j (by omega)
  | succ l hl ih =>
    intro j hj
    let W:=Y (D+r*l)
    have hHit:criticalOrbit d c r∈W:=by
      simpa only [mul_one] using ih 1 (by omega)
    have hWopen:IsOpen W:=by
      let Θ:=actualLandedPhases d hd c b
      have hFin:Θ.Finite:=ActualRelativeFirstKingdom.actual_fixed_full_portrait_finite hd hc hb
      have hLand(u:ℂ)(hu:u∈pulledPhases d (D+r*l) Θ):∃z:ℂ,Tendsto
          (DynamicalRays.rayPt (fun p=>ActualDynamicalBoettcher.globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 z):=
        ActualCommonYoccozItinerary.pulled_initial_portrait_lands hd hc.1 hu
      exact (ActualPuzzleDomainMapping.actual_puzzle_region_open_bounded hd hc.1 (pulledPhases_finite hd hFin)
        (fun _ hu=>hu.1) hLand (R/(d:ℝ)^(D+r*l))).1.connectedComponentIn
    have hWV:W⊆L.V:=by rw [hLV];exact hAnti (by dsimp [D];omega)
    have hPre:=actual_return_critical_target_full_preimage hd hr L hEq hVB hVF h0U hSkip hWopen
      isPreconnected_connectedComponentIn hWV hHit
    have hzU:criticalOrbit d c (r*j)∈L.U:=by rw [hLU];exact hCentral j (by omega)
    have hzW:f^[r] (criticalOrbit d c (r*j))∈W:=by
      have e:=ih (j+1) (by omega)
      change f^[r] (f^[r*j] 0)∈W
      rw [←iterate_add_apply,Nat.add_comm r (r*j),←Nat.mul_succ]
      exact e
    have hMem:criticalOrbit d c (r*j)∈connectedComponentIn (f^[r] ⁻¹' W) 0:=hPre ▸ ⟨hzU,hzW⟩
    have hDepth:connectedComponentIn (f^[r] ⁻¹' W) 0=Y (D+r*(l+1)):=by
      let B:=puzzleRegion hd c (pulledPhases d (D+r*l) (actualLandedPhases d hd c b)) (R/(d:ℝ)^(D+r*l))
      have hC:W=connectedComponentIn B (criticalOrbit d c r):=connectedComponentIn_eq hHit
      rw [hC]
      have e:=actual_depth_component_iterate_preimage hd hc.1 (A:=actualLandedPhases d hd c b)
        (fun u hu=>hu.1) R (D+r*l) r (z:=0) (connectedComponentIn_subset _ _ hHit)
      simpa only [Y,centralPiece,B,criticalOrbit,Nat.mul_succ,Nat.add_assoc] using e
    rw [hDepth] at hMem
    exact hMem

end GeneralMultibrot.ActualCentralCascade
