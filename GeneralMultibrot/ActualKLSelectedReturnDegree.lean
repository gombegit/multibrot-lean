/-
KL P1: exact degree bound for the actual selected returning
critical orbit. The true Vn→V0 initial prefix has ≤d^(2n)
fibers, first landing to W0 adds no degree, and every further
consecutive W0-return adds no more than d. All domains are
actual critical puzzle pullback components.
-/
module
public import GeneralMultibrot.ActualKLBaseLandingExtension

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualKLBaseLandingExtension
open GeneralMultibrot.ActualKLFiberTelescope GeneralMultibrot.ActualKLAllDynastyTelescopes
open GeneralMultibrot.ActualKLDynastyNest GeneralMultibrot.ActualPairedModifiedNest
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualCommonYoccozItinerary
namespace GeneralMultibrot.ActualKLSelectedReturnDegree
set_option maxHeartbeats 6000000

theorem actual_central_prefix_phase_image {d D L q:ℕ} (hd:2 ≤ d)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R) (hq:q ≤ L)
    (hRet:criticalOrbit d c L∈centralPiece hd c b R D):
    (criticalIter d c)^[q] '' centralPiece hd c b R (D+L)=
      connectedComponentIn (((criticalIter d c)^[L-q]) ⁻¹' centralPiece hd c b R D) (criticalOrbit d c q):=by
  have hProp:=actual_central_piece_base_properties (l:=D) hd hc hb hR
  have hEq:connectedComponentIn (((criticalIter d c)^[L]) ⁻¹' centralPiece hd c b R D) 0=centralPiece hd c b R (D+L):=
    actual_inverse_central_piece_at_depth hd hc hb 0 hRet
  rw [←hEq]
  exact phase_image_component hd c hq hProp.1 hProp.2.2.1 hRet

theorem actual_kl_initial_prefix_to_base {d n:ℕ} (hd:2 ≤ d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    {V W:ℕ→PrincipalState C R R'} {r k t:ℕ→ℕ}
    (h:∀i:ℕ,PairedKLDynastyStep (V i) (W i) (V (i+1)) (r i) (k i) (t i)) (j:ℕ):
    ∃p:ℕ,(V j).1=(V 0).1+p∧
      MapsTo ((criticalIter d C.Ca.a)^[p])
        (centralPiece hd C.Ca.a (C.Ca.J C.x) R ((V j).1+1))
        (centralPiece hd C.Ca.a (C.Ca.J C.x) R ((V 0).1+1))∧
      FiberBound ((criticalIter d C.Ca.a)^[p])
        (centralPiece hd C.Ca.a (C.Ca.J C.x) R ((V j).1+1))
        (centralPiece hd C.Ca.a (C.Ca.J C.x) R ((V 0).1+1)) (d^(2*j)):=by
  obtain ⟨depth,enlargement,time,hdp,he0,henl,htim,hE,hD,hExtD,hHit,hExt⟩:=
    actual_kl_dynasty_enlargement_chain hd h
  obtain ⟨travel,h0,hStep,hBound⟩:=actual_kl_telescope_fiber_bound hd (V 0).2.ha (V 0).2.hx (V 0).2.hR
    depth enlargement time hE hD hExtD hHit hExt
  have hDepth(i:ℕ):depth i=depth 0+travel i:=by
    induction i with
    | zero => rw [h0,Nat.add_zero]
    | succ i ih => rw [hD i,hStep i,ih,Nat.add_assoc]
  have hD0:depth 0=(V 0).1+1:=(hdp 0).1
  have hDj:depth (2*j)=(V j).1+1:=(hdp j).1
  have hEq:(V j).1=(V 0).1+travel (2*j):=by
    have e:=hDepth (2*j)
    rw [hDj,hD0] at e
    omega
  have hSource:enlargement 0+travel (2*j)=(V j).1+1:=by rw [he0,hEq];omega
  have hh:=hBound (2*j)
  rw [hSource,he0] at hh
  exact ⟨travel (2*j),hEq,hh.2.2.1,hh.2.2.2⟩

/-- A finite or infinite initial list of genuine consecutive
W0 visits after the initial prefix. This theorem is applied
only to finite prefixes; it requires no future recurrence. -/
theorem actual_kl_selected_return_degree {d n r p L:ℕ} (hd:2 ≤ d) (hr:0 < r)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    {R:ℝ} (hR:0 < R)
    (hShield:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (hRet0:criticalOrbit d c r∈centralPiece hd c b R (n+1))
    (hFirst:∀i:ℕ,0 < i→i < r→criticalOrbit d c i∉centralPiece hd c b R (n+1))
    (hPrefixMap:MapsTo ((criticalIter d c)^[p]) (centralPiece hd c b R (n+1+p)) (centralPiece hd c b R (n+1)))
    (hPrefix:FiberBound ((criticalIter d c)^[p])
      (centralPiece hd c b R (n+1+p)) (centralPiece hd c b R (n+1)) (d^L))
    (ell:ℕ→ℕ) (J:ℕ)
    (h0:p ≤ ell 0)
    (hBefore:∀i:ℕ,p ≤ i→i < ell 0→criticalOrbit d c i∉centralPiece hd c b R (n+1+r))
    (hHit:∀j ≤ J,criticalOrbit d c (ell j)∈centralPiece hd c b R (n+1+r))
    (hInc:∀j < J,ell j < ell (j+1))
    (hConsecutive:∀j < J,∀i:ℕ,ell j < i→i < ell (j+1)→criticalOrbit d c i∉centralPiece hd c b R (n+1+r)):
    ∀j ≤ J,FiberBound ((criticalIter d c)^[ell j])
      (centralPiece hd c b R (n+1+ell j)) (centralPiece hd c b R (n+1)) (d^(L+j)):=by
  let f:=criticalIter d c
  let D:=n+1
  let Y:=centralPiece hd c b R
  let V:=Y D
  let W:=Y (D+r)
  have hAnti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  have hWV:W⊆V:=hAnti (by omega)
  have hRet(j:ℕ)(hj:j ≤ J):criticalOrbit d c (ell j)∈V:=hWV (hHit j hj)
  intro j hj
  induction j with
  | zero =>
    let m:=ell 0-p
    let P:=Y (D+ell 0)
    let Q:=connectedComponentIn (f^[m] ⁻¹' V) (criticalOrbit d c p)
    have hPHit:f^[m] (criticalOrbit d c p)∈W:=by
      change f^[m] (f^[p] 0)∈W
      rw [←iterate_add_apply,show m+p=ell 0 by dsimp [m];omega]
      exact hHit 0 (by omega)
    have hPBefore(i:ℕ)(hi:i < m):f^[i] (criticalOrbit d c p)∉W:=by
      change f^[i] (f^[p] 0)∉W
      rw [←iterate_add_apply]
      exact hBefore (i+p) (by omega) (by dsimp [m] at hi;omega)
    have hLanding:=actual_first_landing_to_child_extends_univalently hd hr hc hb hR hFirst hPHit hPBefore
    have hImg:f^[p] '' P=Q:=actual_central_prefix_phase_image hd hc hb hR h0 (hRet 0 (by omega))
    have hQSub:Q⊆V:=by
      have hZero:(0:ℂ)∈Y (D+p):=mem_connectedComponentIn (by
        simpa only [criticalOrbit_zero] using (actual_criticalOrbit_avoids_fixed_depth_cut hd hc hb.periodic.2 hR 0 (D+p)))
      have hMark:criticalOrbit d c p∈V:=hPrefixMap hZero
      let B(v:ℕ):=puzzleRegion hd c (pulledPhases d v (actualLandedPhases d hd c b)) (R/(d:ℝ)^v)
      have hQEq:Q=connectedComponentIn (B (D+m)) (criticalOrbit d c p):=
        actual_inverse_central_piece_at_depth hd hc hb _ (hWV hPHit)
      have hAntB:Antitone B:=antitone_nat_of_succ_le
        (actual_depth_puzzle_region_nested hd c (actual_fixed_portrait_forward hd hc.1 hb.periodic.2) hR)
      rw [hQEq]
      exact (connectedComponentIn_mono _ (hAntB (by omega:D ≤ D+m))).trans (connectedComponentIn_eq hMark).symm.subset
    have hPSub:P⊆Y (D+p):=hAnti (by omega)
    have hMap:MapsTo (f^[p]) P Q:=fun z hz=>hImg ▸ mem_image_of_mem _ hz
    have hFirstBound:FiberBound (f^[p]) P Q (d^L):=hPrefix.mapsTo_mono hPSub hQSub
    have hB:=hFirstBound.comp hMap hLanding.2.1
    simpa only [←iterate_add,show m+p=ell 0 by dsimp [m];omega,one_mul,Nat.add_zero,f,P,V,D] using hB
  | succ j ih =>
    have hj':j < J:=by omega
    let m:=ell (j+1)-ell j
    let P:=Y (D+ell (j+1))
    let Q:=connectedComponentIn (f^[m] ⁻¹' V) (criticalOrbit d c (ell j))
    have hm:0 < m:=by dsimp [m];have:=hInc j hj';omega
    have hPHit:f^[m] (criticalOrbit d c (ell j))∈W:=by
      change f^[m] (f^[ell j] 0)∈W
      rw [←iterate_add_apply,show m+ell j=ell (j+1) by dsimp [m];have:=hInc j hj';omega]
      exact hHit (j+1) hj
    have hPBefore(i:ℕ)(hi:0 < i)(him:i < m):f^[i] (criticalOrbit d c (ell j))∉W:=by
      change f^[i] (f^[ell j] 0)∉W
      rw [←iterate_add_apply]
      exact hConsecutive j hj' (i+ell j) (by omega) (by dsimp [m] at him;omega)
    have hExc:=actual_base_child_return_extension_bound hd hr hm hc hb hDiv hR hShield hRet0 hFirst
      (hHit j (by omega)) hPHit hPBefore
    have hImg:f^[ell j] '' P=Q:=actual_central_prefix_phase_image hd hc hb hR (hInc j hj').le (hRet (j+1) hj)
    have hPSub:P⊆Y (D+ell j):=hAnti (by have:=hInc j hj';omega)
    have hMap:MapsTo (f^[ell j]) P Q:=fun z hz=>hImg ▸ mem_image_of_mem _ hz
    have hFirstBound:FiberBound (f^[ell j]) P Q (d^(L+j)):=(ih (by omega)).mapsTo_mono hPSub (hExc.1.trans hWV)
    have hB:=hFirstBound.comp hMap hExc.2
    simpa only [←iterate_add,show m+ell j=ell (j+1) by dsimp [m];have:=hInc j hj';omega,
      pow_succ,Nat.add_succ,Nat.mul_comm,f,P,V,D] using hB

end GeneralMultibrot.ActualKLSelectedReturnDegree
