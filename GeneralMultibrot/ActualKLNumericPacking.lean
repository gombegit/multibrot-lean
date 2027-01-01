/-
True P1-P4 numerical and proper-map packing for the actual KL
dynasty. No analytic Covering or Quasi-Additivity assumption.
-/
module
public import GeneralMultibrot.ActualKLRingModuli

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Finset
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualJordanRingPolynomial
open GeneralMultibrot.ActualKLRingModuli GeneralMultibrot.ActualKLPhysicalPackingFull
open GeneralMultibrot.ActualKLKingBuffers GeneralMultibrot.ActualKLBaseLandingExtension
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualGenericPuzzleJordan
open GeneralMultibrot.ActualPairedPrimitiveNest GeneralMultibrot.ActualPrimitiveNestCutAvoidance
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualKLDynastyNest GeneralMultibrot.ActualPairedModifiedNest
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualPairedFavoriteNest
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualKLSelectedReturnDegree GeneralMultibrot.ActualKLFiberTelescope
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualValuePhaseRawCore
open GeneralMultibrot.ActualCommonFirstKingdomItinerary
namespace GeneralMultibrot.ActualKLNumericPacking
set_option maxHeartbeats 12000000

/-- Any true central piece mapped forward by no more than its
depth is a whole inverse component of its physical image. -/
theorem actual_central_piece_own_image_component {d m e:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    {R:ℝ} (hR:0 < R) (he:e≤m):
    let U:=centralPiece hd c b R m
    let B:=(criticalIter d c)^[e] '' U
    TauCeti.IsJordanDomain B∧U=connectedComponentIn (((criticalIter d c)^[e]) ⁻¹' B) 0∧
      ∀D:Set ℂ,IsCompact D→D⊆B→IsCompact (U∩((criticalIter d c)^[e]) ⁻¹' D):=by
  let U:=centralPiece hd c b R m
  let f:=criticalIter d c
  let l:=m-e
  let Θ:=actualLandedPhases d hd c b
  let Ω:=puzzleRegion hd c (pulledPhases d l Θ) (R/(d:ℝ)^l)
  let B:=connectedComponentIn Ω (f^[e] 0)
  have hEq:l+e=m:=Nat.sub_add_cancel he
  have hIn:f^[e] 0∈Ω:=actual_criticalOrbit_avoids_fixed_depth_cut hd hc hb.periodic.2 hR e l
  have hBJ:TauCeti.IsJordanDomain B:=actual_puzzle_components_jordan hd hc hb hDiv (by positivity) hIn
  have hUE:U=connectedComponentIn (f^[e] ⁻¹' B) 0:=by
    have hp:=actual_depth_component_iterate_preimage hd hc.1 (A:=Θ) (fun u hu=>hu.1) R l e (z:=0) hIn
    simpa only [U,centralPiece,B,Ω,hEq,Θ,f] using hp.symm
  have hBI:f^[e] '' U=B:=by
    rw [hUE,phase_image_component hd c (le_rfl:e≤e) hBJ.isOpen hBJ.isBounded (mem_connectedComponentIn hIn)]
    simpa only [Nat.sub_self,iterate_zero,id_eq,preimage_id] using
      hBJ.isConnected.isPreconnected.connectedComponentIn (mem_connectedComponentIn hIn)
  refine ⟨hBI.symm ▸ hBJ,?_,?_⟩
  · change U=connectedComponentIn (f^[e] ⁻¹' (f^[e] '' U)) 0
    rw [hBI]
    exact hUE
  · intro D hD hDB
    change IsCompact (U∩f^[e] ⁻¹' D)
    rw [hUE]
    exact component_preimage_compact hd c hBJ.isOpen hBJ.isBounded hD (hBI ▸ hDB)

/-- All actual first-child moduli are honest positive ring
heights (compact nesting is derived from the actual branches). -/
theorem actual_kl_first_child_mod_pos {d n:ℕ} (hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    {V W A:PrincipalState C R R'} {r k t:ℕ}
    (h:PairedKLDynastyStep V W A r k t):
    let Y:=centralPiece hd C.Ca.a (C.Ca.J C.x) R
    TauCeti.IsJordanDomain (Y (V.1+1))∧TauCeti.IsJordanDomain (Y (W.1+1))∧
      closure (Y (W.1+1))⊆Y (V.1+1)∧
      0 < physicalMod (Y (V.1+1)) (Y (W.1+1)):=by
  let Y:=centralPiece hd C.Ca.a (C.Ca.J C.x) R
  have hj(l:ℕ):TauCeti.IsJordanDomain (Y l):=actual_central_piece_jordan hd V.2.ha V.2.hx C.hDivA V.2.hR l
  obtain ⟨_,_,La,Lb,hV,_,hW,_⟩:=h.2.2.2.2.1
  have hn:closure (Y (W.1+1))⊆Y (V.1+1):=by simpa only [hV,hW] using La.closureIn
  exact ⟨hj _,hj _,hn,physicalMod_pos (hj _) (hj _) hn⟩

theorem actual_paired_kl_castle_mod {d n:ℕ} (hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    {V W A:PrincipalState C R R'} {r k t:ℕ}
    (h:PairedKLDynastyStep V W A r k t):
    let Y:=centralPiece hd C.Ca.a (C.Ca.J C.x) R
    closure (Y (A.1+1))⊆Y (V.1+r*k+1)∧
      physicalMod (Y (V.1+1)) (Y (W.1+1))≤(d:ℝ)*physicalMod (Y (V.1+r*k+1)) (Y (A.1+1)):=by
  let Y:=centralPiece hd C.Ca.a (C.Ca.J C.x) R
  have hOne:W.1=V.1+r:=h.2.2.2.2.1.1
  have hTwo:A.1=W.1+t:=h.2.2.2.2.2.1.1
  have he:W.1+1=V.1+1+r:=by omega
  have he':A.1+1=V.1+1+r+t:=by omega
  have hRet:=h.2.2.2.1.1
  have hFirst:=fun i hi hir=>(h.2.2.2.1.2.2 i hi hir).1
  have hCentral:∀j<k,criticalOrbit d C.Ca.a (r*j)∈Y (V.1+1+r):=
    fun j hj=>he ▸ (h.2.2.2.2.2.2.1 j hj).1
  have hExit:criticalOrbit d C.Ca.a (r*k)∉Y (V.1+1+r):=
    fun hp=>h.2.2.2.2.2.2.2.2.2.1 (he.symm ▸ hp)
  have hLater:∀i:ℕ,r*k < i→i < t→criticalOrbit d C.Ca.a i∉Y (V.1+1+r):=
    fun i hi hit hp=>(h.2.2.2.2.2.2.2.2.2.2.2 i hi hit).1 (he.symm ▸ hp)
  have hHit:criticalOrbit d C.Ca.a t∈Y (V.1+1+r):=he ▸ h.2.2.2.2.2.1.2.1.2.1
  have hExitV:=h.2.2.2.2.2.2.2.1
  have hh:=actual_kl_castle_to_king_mod_ge hd h.1 V.2.ha V.2.hx C.hDivA V.2.hR V.2.avoidA
    hRet hFirst h.2.1 h.2.2.1 hCentral hExitV hExit hLater hHit
  simpa only [he,he',show V.1+1+r*k=V.1+r*k+1 by omega,Y] using hh

structure ActualNumericPacking (d m q:ℕ) (c:ℂ) (V0 B Vq Wq:Set ℂ) (mu:ℕ→ℝ) where
  ell:ℕ→ℕ
  J:Finset ℕ
  source:ℕ→Set ℂ
  middle:Set ℂ
  inner:ℕ→Set ℂ
  outer:ℕ→Set ℂ
  subsetRange:J⊆range (m+1)
  many:m+1≤2*J.card
  Jv0:TauCeti.IsJordanDomain V0
  Jb:TauCeti.IsJordanDomain B
  Jvq:TauCeti.IsJordanDomain Vq
  Jwq:TauCeti.IsJordanDomain Wq
  baseNest:closure B⊆V0
  finalNest:closure Wq⊆Vq
  modFinal:physicalMod Vq Wq=mu q
  modBase:physicalMod V0 B=mu 0
  Jmid:TauCeti.IsJordanDomain middle
  midNest:closure Wq⊆middle
  earlier:ℕ
  earlier_lt:earlier<q
  geometry:∀j∈J,TauCeti.IsJordanDomain (source j)∧TauCeti.IsJordanDomain (inner j)∧TauCeti.IsJordanDomain (outer j)∧
    closure middle⊆source j∧source j⊆Vq∧closure (inner j)⊆outer j∧closure (outer j)⊆B∧
    ((criticalIter d c)^[ell j] '' source j=V0)∧((criticalIter d c)^[ell j] '' middle=outer j)∧
    ((criticalIter d c)^[ell j] '' Wq=inner j)∧
    FiberBound ((criticalIter d c)^[ell j]) (source j) V0 (d^(2*q+m))∧
    FiberBound ((criticalIter d c)^[ell j]) middle (outer j) (d^5)∧
    (∀D:Set ℂ,IsCompact D→D⊆V0→IsCompact (source j∩((criticalIter d c)^[ell j]) ⁻¹' D))∧
    (∀D:Set ℂ,IsCompact D→D⊆outer j→IsCompact (middle∩((criticalIter d c)^[ell j]) ⁻¹' D))∧
    (∀D:Set ℂ,IsCompact D→D⊆inner j→IsCompact (Wq∩((criticalIter d c)^[ell j]) ⁻¹' D))∧
    physicalMod (source j) Wq≤mu q∧mu earlier≤(d:ℝ)*physicalMod (outer j) (inner j)
  disjoint:∀i∈J,∀j∈J,i≠j→Disjoint (closure (outer i)) (closure (outer j))

theorem actual_kl_numeric_packing {d n:ℕ} (hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    {V W:ℕ→PrincipalState C R R'} {r k t:ℕ→ℕ}
    (h:∀i:ℕ,PairedKLDynastyStep (V i) (W i) (V (i+1)) (r i) (k i) (t i))
    {q m:ℕ} (hq:5≤q) (hm:m<2^(q-5)):
    let Y:=centralPiece hd C.Ca.a (C.Ca.J C.x) R
    let mu:=fun i:ℕ=>physicalMod (Y ((V i).1+1)) (Y ((W i).1+1))
    Nonempty (ActualNumericPacking d m q C.Ca.a (Y ((V 0).1+1)) (Y ((W 0).1+1))
      (Y ((V q).1+1)) (Y ((W q).1+1)) mu):=by
  let Y:=centralPiece hd C.Ca.a (C.Ca.J C.x) R
  let mu:=fun i:ℕ=>physicalMod (Y ((V i).1+1)) (Y ((W i).1+1))
  let f:=criticalIter d C.Ca.a
  let V0:=Y ((V 0).1+1)
  let B:=Y ((W 0).1+1)
  let Vq:=Y ((V q).1+1)
  let Wq:=Y ((W q).1+1)
  have hJ(i:ℕ):TauCeti.IsJordanDomain (Y i):=actual_central_piece_jordan hd (V 0).2.ha (V 0).2.hx C.hDivA (V 0).2.hR i
  obtain ⟨ell,J,e0,T,PDepth,innerDepth,hRange,hMany,hPDepth,hInnerDepth,hParity,hShield,hMidNest,hGeo,hDis⟩:=
    actual_kl_physical_packing_full hd h hq hm
  obtain ⟨u,hu,hType⟩:=hParity
  let F:=Y PDepth
  let P:=fun j:ℕ=>Y ((V 0).1+1+ell j)
  let I:=fun j:ℕ=>f^[ell j] '' Wq
  let O:=fun j:ℕ=>f^[ell j] '' F
  have hTI:T≤(W q).1+1:=by
    rcases hType with hh|hh
    · have:=hh.1
      omega
    · have:=hh.1
      omega
  have hTarNest:closure (Y innerDepth)⊆Y (e0+1)∧mu u≤(d:ℝ)*physicalMod (Y (e0+1)) (Y innerDepth):=by
    rcases hType with ⟨hIn,hOut⟩|⟨hIn,hOut⟩
    · rw [hIn,hOut]
      have hp:=actual_kl_first_child_mod_pos hd (h u)
      refine ⟨hp.2.2.1,?_⟩
      change mu u≤(d:ℝ)*mu u
      exact le_mul_of_one_le_left hp.2.2.2.le (by exact_mod_cast (show 1≤d by omega))
    · rw [hIn,hOut]
      exact actual_paired_kl_castle_mod hd (h u)
  refine ⟨⟨ell,J,P,F,I,O,hRange,hMany,hJ _,hJ _,hJ _,hJ _,
    (actual_kl_first_child_mod_pos hd (h 0)).2.2.1,(actual_kl_first_child_mod_pos hd (h q)).2.2.1,
    rfl,rfl,hJ _,hMidNest,u,hu,?_,hDis⟩⟩
  intro j hj
  obtain ⟨hjT,hPnest,hPVq,hMapP,hDegP,hDegO,hJI,hJO,hIONest,hOB,hBij,hMapK,hAnn,hDer⟩:=hGeo j hj
  have hProperP:=actual_central_piece_own_image_component hd (V 0).2.ha (V 0).2.hx C.hDivA (V 0).2.hR
    (show ell j≤(V 0).1+1+ell j by omega)
  have hProperF:=actual_central_piece_own_image_component hd (V 0).2.ha (V 0).2.hx C.hDivA (V 0).2.hR
    (show ell j≤PDepth by omega)
  have hProperWq:=actual_central_piece_own_image_component hd (V 0).2.ha (V 0).2.hx C.hDivA (V 0).2.hR
    (hjT.trans hTI)
  have hPp:∀D:Set ℂ,IsCompact D→D⊆V0→IsCompact (P j∩f^[ell j] ⁻¹' D):=by
    simpa only [hMapP,P,V0,Y,f] using hProperP.2.2
  have hM:physicalMod (O j) (I j)=physicalMod (Y (e0+1)) (Y innerDepth):=
    actual_conformal_iterate_physical_mod hJO hJI hIONest (hJ _) (hJ _) hTarNest.1 hAnn
      (fun z hz=>hMapK ▸ mem_image_of_mem _ hz) (fun z hz=>hDer z hz.1)
  refine ⟨hJ _,hJI,hJO,hPnest,hPVq,hIONest,hOB,hMapP,rfl,rfl,hDegP,hDegO,hPp,hProperF.2.2,hProperWq.2.2,?_,?_⟩
  · exact physicalMod_outer_mono (hJ _) (hJ _) (hJ _) (hMidNest.trans (subset_closure.trans hPnest)) hPVq
  · rw [hM]
    exact hTarNest.2

end GeneralMultibrot.ActualKLNumericPacking
