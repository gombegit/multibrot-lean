/-
Actual normalized modulus of every true Jordan ring, and the
KL §2.7 castle-to-king quantitative collar lower bound.
-/
module
public import GeneralMultibrot.ActualJordanRingPolynomial
public import GeneralMultibrot.ActualKLPhysicalPackingFull

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualJordanRingPolynomial
open GeneralMultibrot.ActualCentralCascade GeneralMultibrot.ActualKLConformalTail
open GeneralMultibrot.ActualKLKingBuffers GeneralMultibrot.ActualKLBaseLandingExtension
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualGenericPuzzleJordan
open GeneralMultibrot.ActualPairedPrimitiveNest GeneralMultibrot.ActualPrimitiveNestCutAvoidance
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualKLDynastyNest GeneralMultibrot.ActualPairedModifiedNest
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualPairedFavoriteNest
open GeneralMultibrot.ActualKLPhysicalPackingFull GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary
namespace GeneralMultibrot.ActualKLRingModuli
set_option maxHeartbeats 6000000

/-- A total numerical modulus wrapper, used ONLY on genuine rings.
Its value at malformed arguments never enters the conclusions. -/
def physicalMod (U V:Set ℂ):ℝ:=by
  classical
  exact if h:TauCeti.IsJordanDomain U∧TauCeti.IsJordanDomain V∧closure V⊆U then
    jordanRingHeight h.1 h.2.1 h.2.2 else 0

theorem physicalMod_eq {U V:Set ℂ} (hU:TauCeti.IsJordanDomain U)
    (hV:TauCeti.IsJordanDomain V) (hNest:closure V⊆U):
    physicalMod U V=jordanRingHeight hU hV hNest:=by
  classical
  unfold physicalMod
  exact dif_pos ⟨hU,hV,hNest⟩

theorem physicalMod_pos {U V:Set ℂ} (hU:TauCeti.IsJordanDomain U)
    (hV:TauCeti.IsJordanDomain V) (hNest:closure V⊆U):0 < physicalMod U V:=by
  rw [physicalMod_eq hU hV hNest]
  exact jordanRingHeight_pos hU hV hNest

theorem physicalMod_outer_mono {U U' V:Set ℂ} (hU:TauCeti.IsJordanDomain U)
    (hU':TauCeti.IsJordanDomain U') (hV:TauCeti.IsJordanDomain V)
    (hNest:closure V⊆U) (hSub:U⊆U'):
    physicalMod U V≤physicalMod U' V:=by
  rw [physicalMod_eq hU hV hNest,physicalMod_eq hU' hV (hNest.trans hSub)]
  exact jordan_ring_height_outer_mono hU hU' hV hNest (hNest.trans hSub) hSub

theorem actual_central_piece_jordan {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    {R:ℝ} (hR:0 < R) (l:ℕ):TauCeti.IsJordanDomain (centralPiece hd c b R l):=by
  apply actual_puzzle_components_jordan hd hc hb hDiv (by positivity)
  simpa only [criticalOrbit_zero] using actual_criticalOrbit_avoids_fixed_depth_cut hd hc hb.periodic.2 hR 0 l

theorem actual_conformal_iterate_physical_mod {d t:ℕ} {c:ℂ} {U V U' V':Set ℂ}
    (hU:TauCeti.IsJordanDomain U) (hV:TauCeti.IsJordanDomain V) (hNest:closure V⊆U)
    (hU':TauCeti.IsJordanDomain U') (hV':TauCeti.IsJordanDomain V') (hNest':closure V'⊆U')
    (hBij:BijOn (criticalIter d c)^[t] (U\closure V) (U'\closure V'))
    (hMapK:MapsTo (criticalIter d c)^[t] (closure V) (closure V'))
    (hDer:∀z∈U\closure V,deriv ((criticalIter d c)^[t]) z≠0):
    physicalMod U V=physicalMod U' V':=by
  rw [physicalMod_eq hU hV hNest,physicalMod_eq hU' hV' hNest']
  exact actual_conformal_iterate_ring_height hU hV hNest hU' hV' hNest' hBij hMapK hDer

/-- True nested castle and king buffer from §2.2, §2.7. The
buffer `Lhat.U` is an honest degree-d pullback of V; its annulus
maps with exact degree d onto V\closure W. Its compact physical
inclusion in the castle gives the correct lower (not upper) bound. -/
theorem actual_kl_castle_to_king_mod_ge {d n r k t:ℕ} (hd:2≤d) (hr:2≤r)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    {R:ℝ} (hR:0 < R)
    (hShield:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (hRet:criticalOrbit d c r∈centralPiece hd c b R (n+1))
    (hFirst:∀i:ℕ,0 < i→i < r→criticalOrbit d c i∉centralPiece hd c b R (n+1))
    (hk:0 < k) (ht:r*k < t)
    (hCentral:∀j < k,criticalOrbit d c (r*j)∈centralPiece hd c b R (n+1+r))
    (hExitV:criticalOrbit d c (r*k)∈centralPiece hd c b R (n+1))
    (hExit:criticalOrbit d c (r*k)∉centralPiece hd c b R (n+1+r))
    (hLater:∀i:ℕ,r*k < i→i < t→criticalOrbit d c i∉centralPiece hd c b R (n+1+r))
    (hHit:criticalOrbit d c t∈centralPiece hd c b R (n+1+r)):
    let Y:=centralPiece hd c b R
    closure (Y (n+1+r+t))⊆Y (n+1+r*k)∧
    physicalMod (Y (n+1)) (Y (n+1+r)) ≤ (d:ℝ)*physicalMod (Y (n+1+r*k)) (Y (n+1+r+t)):=by
  let Y:=centralPiece hd c b R
  obtain ⟨s,hs,hsT,hsFirst,LDelta,Lhat,LA,hDV,hHV,hAV,hDU,hHU,hAU,hComp,hSub,hANest,hANestD,hDImg,hHImg,hAImg,hDDeg,hHDeg,hADeg⟩:=
    actual_kl_king_apartment_and_buffer hd hr hc hb hR hShield hRet hFirst hk ht hCentral hExitV hExit hLater hHit
  have hJ(l:ℕ):TauCeti.IsJordanDomain (Y l):=actual_central_piece_jordan hd hc hb hDiv hR l
  have hHV':Lhat.V=Y (n+1):=hHV.trans hDV
  have hHJ:TauCeti.IsJordanDomain Lhat.U:=hHU.symm ▸ hJ _
  have hAJ:TauCeti.IsJordanDomain LA.U:=hAU.symm ▸ hJ _
  have hHVJ:TauCeti.IsJordanDomain Lhat.V:=hHV'.symm ▸ hJ _
  have hAVJ:TauCeti.IsJordanDomain LA.V:=hAV.symm ▸ hJ _
  obtain ⟨LW,hWV,hWU,hWImg,hWSkip,hWDeg⟩:=
    actual_kl_cascade_branch hd (show 0 < r by omega) hc hb hR hShield hRet hFirst hCentral (show 0<k from hk)
  have hWNest:closure (Y (n+1+r))⊆Y (n+1):=by
    simpa only [hWV,hWU,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_one,
      show n+r+1=n+1+r by omega] using LW.closureIn
  have hVNest:closure LA.V⊆Lhat.V:=by rwa [hAV,hHV']
  have h0A:(0:ℂ)∈LA.U:=hAU.symm ▸(actual_central_piece_base_properties hd hc hb hR).2.2.2.2
  have h0H:(0:ℂ)∈Lhat.U:=hHU.symm ▸(actual_central_piece_base_properties hd hc hb hR).2.2.2.2
  have hEqH:Lhat.U=connectedComponentIn (((criticalIter d c)^[t]) ⁻¹' Lhat.V) 0:=by
    have hRetH:((criticalIter d c)^[t]) 0∈Y (n+1):=hHV' ▸ Lhat.maps h0H
    rw [hHU,hHV']
    exact (actual_inverse_central_piece_at_depth hd hc hb 0 hRetH).symm
  have hEqA:LA.U=connectedComponentIn (((criticalIter d c)^[t]) ⁻¹' LA.V) 0:=by
    rw [hAU,hAV]
    exact (actual_inverse_central_piece_at_depth hd hc hb 0 hHit).symm
  have hVProp:=actual_central_piece_base_properties (l:=n+1) hd hc hb hR
  have hPre:LA.U=Lhat.U∩((criticalIter d c)^[t]) ⁻¹' LA.V:=by
    rw [hEqA]
    exact (actual_return_critical_target_full_preimage hd (by omega) Lhat hEqH
      (hHV'.symm ▸ hVProp.2.2.1) (hHV'.symm ▸ hVProp.2.2.2.1) h0H
      (actual_little_return_no_intermediate_critical hd hc Lhat) LA.Vopen
      hAVJ.isConnected.isPreconnected (subset_closure.trans hVNest) (LA.maps h0A)).symm
  have hE:=actual_nested_little_ring_height_degree hd Lhat LA hHJ hAJ hHVJ hAVJ hANest hVNest h0A hPre hHDeg
  have hE':(d:ℝ)*physicalMod Lhat.U LA.U=physicalMod Lhat.V LA.V:=by
    rwa [physicalMod_eq hHJ hAJ hANest,physicalMod_eq hHVJ hAVJ hVNest]
  have hHCastle:Lhat.U⊆Y (n+1+r*k):=hSub.trans (subset_closure.trans hComp)
  have hM:=physicalMod_outer_mono hHJ (hJ (n+1+r*k)) hAJ hANest hHCastle
  rw [hAU,hHV',hAV] at hE'
  rw [hAU] at hM
  have hD:(0:ℝ)≤(d:ℝ):=by positivity
  refine ⟨hAU ▸ (hANest.trans hHCastle),?_⟩
  calc
    physicalMod (Y (n+1)) (Y (n+1+r))=(d:ℝ)*physicalMod Lhat.U (Y (n+1+r+t)):=hE'.symm
    _≤(d:ℝ)*physicalMod (Y (n+1+r*k)) (Y (n+1+r+t)):=mul_le_mul_of_nonneg_left hM hD

end GeneralMultibrot.ActualKLRingModuli
