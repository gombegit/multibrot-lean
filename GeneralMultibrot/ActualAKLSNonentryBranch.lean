/- Genuine univalent arbitrarily long inverse branches for any
actual orbit which avoids one fixed central puzzle piece through
the whole interval. This is the finite-degree first step of the
AKLS nonentry-set measure-zero argument; it uses true physical
puzzle cells and not an unproved hyperbolicity assertion. -/
module
public import GeneralMultibrot.ActualAKLSLandingModulus
public import GeneralMultibrot.ActualReturnDegree
public import GeneralMultibrot.ActualCommonFirstKingdomItinerary

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualGenericPuzzleJordan
open GeneralMultibrot.ActualAKLSLandingModulus GeneralMultibrot.ActualCommonFirstKingdomItinerary
open GeneralMultibrot.ActualReturnDegree GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualCommonYoccozItinerary
namespace GeneralMultibrot.ActualAKLSNonentryBranch
set_option maxHeartbeats 4500000

/-- Every finite pullback of a depth-n target cell along a true
orbit avoiding the central cell for all earlier times is
univalent and onto that actual target. -/
theorem actual_nonentry_iterate_bijective {d:ℕ}(hd:2≤d){c b:ℂ}
    (hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    {R:ℝ}(hR:0<R)(n:ℕ):
    let f:=criticalIter d c
    let A:=actualLandedPhases d hd c b
    let B(i:ℕ):=puzzleRegion hd c (pulledPhases d i A) (R/(d:ℝ)^i)
    ∀(j:ℕ)(x:ℂ),f^[j] x∈B n→
      (∀i<j,f^[i] x∉centralPiece hd c b R n)→
      BijOn (f^[j]) (fixedDepthCell hd c b R (n+j) x)
        (fixedDepthCell hd c b R n (f^[j] x)):=by
  let f:=criticalIter d c
  let A:=actualLandedPhases d hd c b
  let B(i:ℕ):=puzzleRegion hd c (pulledPhases d i A) (R/(d:ℝ)^i)
  have hNorm:∀u∈A,‖u‖=1:=fun _ hu=>hu.1
  have hFin:A.Finite:=ActualRelativeFirstKingdom.actual_fixed_full_portrait_finite hd hc hb
  have hBland(i:ℕ)(u:ℂ)(hu:u∈pulledPhases d i A):
    ∃z:ℂ,Tendsto (DynamicalRays.rayPt (fun p=>ActualDynamicalBoettcher.globalChi d hd p.1 p.2) c u)
      (𝓝[>] 0) (𝓝 z):=pulled_initial_portrait_lands hd hc.1 hu
  have hFull(i:ℕ)(z:ℂ):IsPreconnected (fixedDepthCell hd c b R i z)ᶜ:=
    actual_puzzle_component_full hd hc.1 (pulledPhases_finite hd hFin) (fun _ hu=>hu.1)
      (hBland i) (by positivity) z
  change ∀(j:ℕ)(x:ℂ),f^[j] x∈B n→(∀i<j,f^[i] x∉centralPiece hd c b R n)→
    BijOn (f^[j]) (fixedDepthCell hd c b R (n+j) x) (fixedDepthCell hd c b R n (f^[j] x))
  intro j
  induction j with
  | zero =>
    intro x _ _
    simp only [iterate_zero,id_eq,Nat.add_zero]
    exact bijOn_id _
  | succ j ih =>
    intro x hHit hAvoid
    let y:=f x
    have hHit':f^[j] y∈B n:=by simpa only [y,iterate_succ_apply] using hHit
    have hY:y∈B (n+j):=by
      change y∈puzzleRegion hd c (pulledPhases d (n+j) A) (R/(d:ℝ)^(n+j))
      rw [←actual_depth_region_iterate_preimage hd hc.1 hNorm R n j]
      exact hHit'
    let C:=fixedDepthCell hd c b R (n+j) y
    let D:=fixedDepthCell hd c b R (n+(j+1)) x
    have hyC:y∈C:=mem_connectedComponentIn hY
    have hEq:D=connectedComponentIn (f⁻¹' C) x:=by
      have h:=actual_depth_component_iterate_preimage hd hc.1 hNorm R (n+j) 1 (z:=x)
        (by simpa only [iterate_one] using hY)
      simpa only [D,C,y,iterate_one,Nat.add_assoc] using h.symm
    have hxD:x∈D:=by
      rw [hEq]
      exact mem_connectedComponentIn hyC
    have hNo0:(0:ℂ)∉D:=by
      intro h0
      have hAnti:=fixed_depth_cell_anti hd hc.1 hb hR x
      have h0n:0∈fixedDepthCell hd c b R n x:=hAnti (by omega) h0
      have hxn:x∈fixedDepthCell hd c b R n x:=hAnti (by omega) hxD
      have hEq':fixedDepthCell hd c b R n x=centralPiece hd c b R n:=connectedComponentIn_eq h0n
      apply hAvoid 0 (by omega)
      simpa only [iterate_zero,id_eq,hEq'] using hxn
    have hCJ:TauCeti.IsJordanDomain C:=actual_puzzle_components_jordan hd hc hb hDiv (by positivity) hY
    have hcv:c∉C:=by
      intro hcC
      have hPre:=critical_preimage_connected hd c hCJ.isOpen hCJ.isConnected.isPreconnected hcC
      have hSub:f⁻¹' C⊆connectedComponentIn (f⁻¹' C) x:=hPre.subset_connectedComponentIn hyC subset_rfl
      have h0pre:(0:ℂ)∈f⁻¹' C:=by
        change f 0∈C
        simpa [f,criticalIter,zero_pow (by omega:d≠0)] using hcC
      exact hNo0 (hEq.symm ▸ hSub h0pre)
    have hOne:BijOn f D C:=by
      rw [hEq]
      exact noncritical_component_bijective hd c hCJ.isOpen hCJ.isConnected.isPreconnected
        hCJ.isBounded (hFull _ _) hcv hyC
    have hTail:BijOn (f^[j]) C (fixedDepthCell hd c b R n (f^[j] y)):=
      ih y hHit' (fun i hi=>by simpa only [y,←iterate_succ_apply] using hAvoid (i+1) (by omega))
    simpa only [D,C,y,iterate_succ,comp_apply] using hTail.comp hOne

end GeneralMultibrot.ActualAKLSNonentryBranch
