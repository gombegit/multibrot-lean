/-
Actual KL §2.7 finite packing geometry (P1, P2, P3 and strict
pairwise closed buffers). Every time, source and target is
obtained from the physical literal KL dynasty. Analytic
conformal collar invariance is handled by a separate regular
tail theorem; the QA/Covering Lemma is not assumed here.
-/
module
public import GeneralMultibrot.ActualKLPackingDomains
public import GeneralMultibrot.ActualKLOrbitWindow
public import GeneralMultibrot.ActualKLFiveBlockSelection
public import GeneralMultibrot.ActualKLEnlargementGeometry
public import GeneralMultibrot.ActualKLExtendedLittleReturnPair
public import GeneralMultibrot.ActualKLConformalTail

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Finset
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualKLPackingDomains
open GeneralMultibrot.ActualKLSelectedReturnDegree GeneralMultibrot.ActualKLFiberTelescope
open GeneralMultibrot.ActualKLRelativeTravelTimes
open GeneralMultibrot.ActualKLAllDynastyTelescopes GeneralMultibrot.ActualKLOrbitWindow
open GeneralMultibrot.ActualKLFiveBlockSelection GeneralMultibrot.ActualKLStrictBufferPacking
open GeneralMultibrot.ActualKLEnlargementGeometry GeneralMultibrot.ActualKLBaseLandingExtension
open GeneralMultibrot.ActualKLExtendedLittleReturnPair GeneralMultibrot.ActualKLConformalTail
open GeneralMultibrot.ActualKLDynastyNest GeneralMultibrot.ActualPairedModifiedNest
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.ActualPrimitiveNestCutAvoidance
open GeneralMultibrot.ActualPairedFavoriteNest GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualKLPhysicalPackingFull
set_option maxHeartbeats 12000000

/-- The genuine packing data on actual first-return pieces. -/
theorem actual_kl_physical_packing_full {d n:ℕ} (hd:2 ≤ d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    {V W:ℕ→PrincipalState C R R'} {r k t:ℕ→ℕ}
    (h:∀i:ℕ,PairedKLDynastyStep (V i) (W i) (V (i+1)) (r i) (k i) (t i))
    {q m:ℕ} (hq:5 ≤ q) (hm:m < 2^(q-5)):
    let Y:=centralPiece hd C.Ca.a (C.Ca.J C.x) R
    let B:=Y ((W 0).1+1)
    let V0:=Y ((V 0).1+1)
    let Vq:=Y ((V q).1+1)
    let Wq:=Y ((W q).1+1)
    let f:=criticalIter d C.Ca.a
    ∃ell:ℕ→ℕ,∃J:Finset ℕ,∃e0 T PDepth innerDepth:ℕ,
      J⊆range (m+1)∧m+1 ≤ 2*J.card∧
      let bufferSource:=Y PDepth
      let bigSource:=fun j:ℕ=>Y ((V 0).1+1+ell j)
      let inner:=fun j:ℕ=>f^[ell j] '' Wq
      let outer:=fun j:ℕ=>f^[ell j] '' bufferSource
      PDepth=e0+1+T∧innerDepth=(W q).1+1-T∧
      (∃u:ℕ,u<q∧
        ((innerDepth=(W u).1+1∧e0+1=(V u).1+1)∨
          (innerDepth=(V (u+1)).1+1∧e0+1=(V u).1+r u*k u+1)))∧
      Disjoint (closure (Y (e0+1)))
        (completeRaySet hd C.Ca.a (pulledPhases d e0 (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x))))∧
      closure Wq⊆bufferSource∧
      (∀j∈J,ell j ≤ T∧
        closure bufferSource⊆bigSource j∧bigSource j⊆Vq∧
        (f^[ell j] '' bigSource j=V0)∧
        FiberBound (f^[ell j]) (bigSource j) V0 (d^(2*q+m))∧
        FiberBound (f^[ell j]) bufferSource (outer j) (d^5)∧
        TauCeti.IsJordanDomain (inner j)∧TauCeti.IsJordanDomain (outer j)∧
        closure (inner j)⊆outer j∧closure (outer j)⊆B∧
        BijOn (f^[T-ell j]) (outer j) (Y (e0+1))∧
        ((f^[T-ell j]) '' closure (inner j)=closure (Y innerDepth))∧
        BijOn (f^[T-ell j]) (outer j\closure (inner j)) (Y (e0+1)\closure (Y innerDepth))∧
        (∀z∈outer j,deriv (f^[T-ell j]) z≠0))∧
      (∀i∈J,∀j∈J,i≠j→Disjoint (closure (outer i)) (closure (outer j))):=by
  classical
  let Y:=centralPiece hd C.Ca.a (C.Ca.J C.x) R
  let B:=Y ((W 0).1+1)
  let V0:=Y ((V 0).1+1)
  let Vq:=Y ((V q).1+1)
  let Wq:=Y ((W q).1+1)
  let f:=criticalIter d C.Ca.a
  have hdv:=C.hDivA
  have hc: C.Ca.a∈RepellingInfinite d:=(V 0).2.ha
  have hb:ExactPeriodicPoint d C.Ca.a (C.Ca.J C.x) 1:=(V 0).2.hx
  have hR:0 < R:=(V 0).2.hR
  have hAnti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  obtain ⟨depth,time,ell,hdp,htime,hD,hImg,hStrict,hLP,hLpos,hL4,hBefore,hHits,hInc,hCons,hClock,hLarge,hOldClock⟩:=
    actual_kl_five_segment_window_exists hd h hq hm
  let N:=2*q+1
  let p:=depth (2*q)-depth 0
  let s:=fun v:ℕ=>depth N-depth (N-v)
  have hMono:Monotone depth:=monotone_nat_of_le_succ fun i=>(hStrict i).le
  have hStrictMono:StrictMono depth:=strictMono_nat_of_lt_succ hStrict
  obtain ⟨depth',enlargement,time',hdp',he0,henl,htime',hE,hD',hExtD,hRetExt,hExt⟩:=
    actual_kl_dynasty_enlargement_chain hd h
  have heqD:depth'=depth:=by
    funext i
    rcases every_even_or_odd i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [(hdp' j).1,(hdp j).1]
    · rw [(hdp' j).2,(hdp j).2]
  have heqT:time'=time:=by
    funext i
    rcases every_even_or_odd i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [(htime' j).1,(htime j).1]
    · rw [(htime' j).2,(htime j).2]
  subst depth'
  subst time'
  obtain ⟨hGeo,hOldDepth⟩:=actual_kl_enlarged_target_geometry hd h hdp he0 henl htime hD
  have hSStrict(v:ℕ)(hv:v < 5):s v < s (v+1):=by
    have hDlt:depth (N-(v+1)) < depth (N-v):=hStrictMono (by dsimp [N];omega)
    have hDle:depth (N-v) ≤ depth N:=hMono (by omega)
    dsimp [s]
    omega
  have hEllMono(i j:ℕ)(hij:i ≤ j)(hj:j ≤ m):ell i ≤ ell j:=by
    induction j,hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih => exact (ih (by omega)).trans ((hInc j (by omega)).le)
  have hSWindow(j:ℕ)(hj:j ≤ m):s 0 < ell j∧ell j ≤ s 5:=by
    have he:ell 0 ≤ ell j:=hEllMono 0 j (by omega) hj
    have hPos:0 < ell 0:=hLpos
    have hLt:ell j < s 5:=(hHits j hj).1
    change depth N-depth (N-0) < ell j∧ell j ≤ s 5
    simp only [Nat.sub_zero,Nat.sub_self]
    omega
  obtain ⟨v,hv,hMaj⟩:=actual_five_block_majority (d:=d) (c:=C.Ca.a) (B:=B) s ell m
    hSStrict hLarge hSWindow hInc hClock
  let J:Finset ℕ:=(range (m+1)).filter (fun j=>s v < ell j∧ell j ≤ s (v+1))
  have hJ(j:ℕ)(hj:j∈J):j ≤ m∧s v < ell j∧ell j ≤ s (v+1):=by
    obtain ⟨hR',hI⟩:=mem_filter.1 hj
    exact ⟨by have:=mem_range.1 hR';omega,hI⟩
  let E:=N-(v+1)
  let T:=s (v+1)
  have hEpos:0 < E:=by dsimp [E,N];omega
  obtain ⟨e0,he0',hEStrict,hEShield⟩:=hGeo E hEpos
  have hEde:enlargement E=e0+1:=he0'
  have hOldE:depth (2*(q-3)+1) ≤ enlargement E:=hOldDepth (q-3) E (by dsimp [E,N];omega)
  have hEB:depth 1 < e0+1:=by
    have hOldMon:=hStrictMono (show 1 < 2*(q-3)+1 by omega)
    omega
  have hEbase:depth 0 < e0+1:=(hStrictMono (show 0 < 1 by omega)).trans hEB
  have hBase0:depth 0=(V 0).1+1:=(hdp 0).1
  have hBase1:depth 1=(W 0).1+1:=(hdp 0).2
  have hDq:depth (2*q)=(V q).1+1:=(hdp q).1
  have hDN:depth N=(W q).1+1:=(hdp q).2
  have hELe:E ≤ N:=by dsimp [E];omega
  have hT:T=depth N-depth E:=rfl
  have hRetE:criticalOrbit d C.Ca.a T∈Y (depth E):=by
    have h0:(0:ℂ)∈Y (depth N):=(actual_central_piece_base_properties hd hc hb hR).2.2.2.2
    change criticalOrbit d C.Ca.a T∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (depth E)
    rw [←hImg E N hELe]
    exact ⟨0,h0,rfl⟩
  have hRet:criticalOrbit d C.Ca.a T∈Y (e0+1):=hAnti (by omega) hRetE
  obtain ⟨travel,hTravel0,hTravelStep,hTravelBound⟩:=
    actual_kl_telescope_fiber_bound hd hc hb hR (fun i=>depth (E+i)) (fun i=>enlargement (E+i)) (fun i=>time (E+i))
      (fun i=>hE (E+i)) (fun i=>by simpa only [Nat.add_assoc] using hD (E+i))
      (fun i=>by simpa only [Nat.add_assoc] using hExtD (E+i)) (fun i=>hRetExt (E+i)) (fun i=>hExt (E+i))
  have hTravelDep(i:ℕ):depth (E+i)=depth E+travel i:=by
    induction i with
    | zero => rw [Nat.add_zero,hTravel0,Nat.add_zero]
    | succ i ih => rw [Nat.add_succ,hD,hTravelStep,ih,Nat.add_assoc]
  have hTravelT:travel (v+1)=T:=by
    have hh:=hTravelDep (v+1)
    rw [show E+(v+1)=N by dsimp [E];omega] at hh
    omega
  have hDegRaw:=hTravelBound (v+1)
  have hMapF:MapsTo (f^[T]) (Y (e0+1+T)) (Y (e0+1)):=by
    have hh:=hDegRaw.2.2.1
    simpa only [Nat.add_zero,hTravelT,hEde,f,Y] using hh
  have hDegF:FiberBound (f^[T]) (Y (e0+1+T)) (Y (e0+1)) (d^5):=by
    have hh:=hDegRaw.2.2.2
    have hB:FiberBound (f^[T]) (Y (e0+1+T)) (Y (e0+1)) (d^(v+1)):=by
      simpa only [Nat.add_zero,hTravelT,hEde,f,Y] using hh
    exact FiberBound.weaken_degree hB (pow_le_pow_right₀ (by omega:1 ≤ d) (by omega))
  have hFWStrict:e0+1+T < depth N:=by
    have hle:=hMono hELe
    omega
  have hWCompact:closure Wq⊆Y (e0+1+T):=by
    exact actual_shielded_child_compact_in_intermediate hd hc hb hR (by rw [hDN] at hFWStrict;omega) (W q).2.avoidA
  have hFEq:Y (e0+1+T)=connectedComponentIn (f^[T] ⁻¹' Y (e0+1)) 0:=
    (actual_inverse_central_piece_at_depth hd hc hb 0 hRet).symm
  have hFShield:Disjoint (closure (Y (e0+T+1)))
      (completeRaySet hd C.Ca.a (pulledPhases d (e0+T) (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x)))):=by
    have hh:=actual_pullback_closure_avoids_old_cut hd hc.1 _ e0 T hEShield (0:ℂ)
    rw [←hFEq] at hh
    simpa only [show e0+1+T=e0+T+1 by omega] using hh
  have hWTargetShield:∃e1:ℕ,depth E=e1+1∧
      Disjoint (closure (Y (e1+1))) (completeRaySet hd C.Ca.a (pulledPhases d e1 (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x)))):=by
    rcases every_even_or_odd E with ⟨j,hj⟩|⟨j,hj⟩
    · exact ⟨(V j).1,by rw [hj,(hdp j).1],(V j).2.avoidA⟩
    · exact ⟨(W j).1,by rw [hj,(hdp j).2],(W j).2.avoidA⟩
  obtain ⟨e1,hE1,hWSh⟩:=hWTargetShield
  have hS0:s v=depth N-depth (E+1):=by
    dsimp [s,E]
    rw [show N-(v+1)+1=N-v by dsimp [N];omega]
  have hTailTime:T=s v+time E:=by
    have hh:depth E+time E≤depth N:=by
      rw [←hD E]
      exact hMono (by dsimp [E];omega)
    rw [hT,hS0,hD E]
    omega
  obtain ⟨L,L',hLV,hLU,hL'V,hL'U,hLCl,hLImage,hL'Image⟩:=
    actual_kl_nested_extension_pair_at_level hd h hdp henl htime hEpos
  have hLV':L.V=Y (e0+1):=hLV.trans (congrArg Y hEde)
  have hLU':L.U=Y (e0+1+time E):=by simpa only [hEde,Y] using hLU
  have hL'V':L'.V=Y (e1+1):=hL'V.trans (congrArg Y hE1)
  have hL'U':L'.U=Y (depth (E+1)):=by rw [hL'U,hD]
  have hInnerDepth:e1+1+T=depth N:=by rw [←hE1,hT,Nat.add_sub_of_le (hMono hELe)]
  have hStartW:f^[s v] '' Wq=L'.U:=by
    change f^[s v] '' Y ((W q).1+1)=L'.U
    rw [hL'U',←hDN,hS0]
    exact hImg (E+1) N (by dsimp [E];omega)
  have h0W:(0:ℂ)∈Wq:=(actual_central_piece_base_properties (l:=(W q).1+1) hd hc hb hR).2.2.2.2
  have hStartMark:criticalOrbit d C.Ca.a (s v)∈L'.U:=hStartW ▸ mem_image_of_mem _ h0W
  have hStartOuter:criticalOrbit d C.Ca.a (s v)∈L.U:=hLCl (subset_closure hStartMark)
  have hStartF:f^[s v] '' Y (e0+1+T)=L.U:=by
    have he:=actual_central_prefix_phase_image hd hc hb hR (q:=s v) (show s v≤T by omega) hRet
    have hRT':T-s v=time E:=by omega
    have h0:criticalOrbit d C.Ca.a (time E)∈Y (e0+1):=by
      have hz:(0:ℂ)∈L.U:=by rw [hLU'];exact (actual_central_piece_base_properties hd hc hb hR).2.2.2.2
      exact hLV' ▸ L.maps hz
    have hLComp:L.U=connectedComponentIn (f^[time E] ⁻¹' Y (e0+1)) 0:=by
      rw [hLU']
      exact (actual_inverse_central_piece_at_depth hd hc hb 0 h0).symm
    have hCompEq:L.U=connectedComponentIn (f^[time E] ⁻¹' Y (e0+1)) (criticalOrbit d C.Ca.a (s v)):=by
      rw [hLComp]
      exact connectedComponentIn_eq (hLComp ▸ hStartOuter)
    rw [hRT'] at he
    exact he.trans hCompEq.symm
  have hTargetType:∃u:ℕ,u<q∧
      ((e1+1=(W u).1+1∧e0+1=(V u).1+1)∨
        (e1+1=(V (u+1)).1+1∧e0+1=(V u).1+r u*k u+1)):=by
    rcases every_even_or_odd E with ⟨j,hj⟩|⟨j,hj⟩
    · cases j with
      | zero => omega
      | succ u =>
        refine ⟨u,?_,Or.inr ⟨?_,?_⟩⟩
        · dsimp [E,N] at hj;omega
        · rw [←hE1,hj,(hdp (u+1)).1]
        · rw [←hEde,hj,(henl u).2]
    · refine ⟨j,?_,Or.inl ⟨?_,?_⟩⟩
      · dsimp [E,N] at hj;omega
      · rw [←hE1,hj,(hdp j).2]
      · rw [←hEde,hj,(henl j).1]
  have hOldD:((W (q-3)).1+1) ≤ e0+1:=by rw [←(hdp (q-3)).2];exact hEde ▸ hOldE
  have hOldW:(W (q-3)).1=(V (q-3)).1+r (q-3):=(h (q-3)).2.2.2.2.1.1
  have hOldVBase:((W 0).1+1) ≤ (V (q-3)).1+1:=by
    rw [←hBase1,←(hdp (q-3)).1]
    exact hMono (by omega)
  have hOldFirst(i:ℕ)(hi:0 < i)(hir:i < r (q-3)):criticalOrbit d C.Ca.a i∉Y ((V (q-3)).1+1):=
    ((h (q-3)).2.2.2.1.2.2 i hi hir).1
  have hOldR:0 < r (q-3):=by have:=(h (q-3)).1;omega
  have hWBase:(W 0).1=(V 0).1+r 0:=(h 0).2.2.2.2.1.1
  have hBaseEq:((W 0).1+1)=(V 0).1+1+r 0:=by omega
  obtain ⟨p0,hPEq,hPMap,hPrefix⟩:=actual_kl_initial_prefix_to_base hd h q
  have hPrefixEq:p0=p:=by dsimp [p];rw [hDq,hBase0];omega
  have hSourceP:(V q).1+1=(V 0).1+1+p:=by omega
  have hPrefixMap:MapsTo (f^[p]) (Y ((V 0).1+1+p)) V0:=by
    rw [←hSourceP,←hPrefixEq]
    exact hPMap
  have hPrefixBound:FiberBound (f^[p]) (Y ((V 0).1+1+p)) V0 (d^(2*q)):=by
    rw [←hSourceP,←hPrefixEq]
    exact hPrefix
  have hRet0:criticalOrbit d C.Ca.a (r 0)∈V0:=(h 0).2.2.2.1.1
  have hFirst0(i:ℕ)(hi:0 < i)(hir:i < r 0):criticalOrbit d C.Ca.a i∉V0:=((h 0).2.2.2.1.2.2 i hi hir).1
  have hHR0:0 < r 0:=by have:=(h 0).1;omega
  have hBefore0(i:ℕ)(hi:p ≤ i)(hiEll:i < ell 0):criticalOrbit d C.Ca.a i∉Y ((V 0).1+1+r 0):=
    fun hz=>hBefore i hi hiEll (hBaseEq.symm ▸ hz)
  have hHit0(j:ℕ)(hj:j ≤ m):criticalOrbit d C.Ca.a (ell j)∈Y ((V 0).1+1+r 0):=
    hBaseEq ▸ (hHits j hj).2
  have hCons0(j:ℕ)(hj:j < m)(i:ℕ)(hi:ell j < i)(hi':i < ell (j+1)):criticalOrbit d C.Ca.a i∉Y ((V 0).1+1+r 0):=
    fun hz=>hCons j hj i hi hi' (hBaseEq.symm ▸ hz)
  have hBigDeg:=actual_kl_selected_return_degree hd hHR0 hc hb hdv hR (V 0).2.avoidA hRet0 hFirst0
    hPrefixMap hPrefixBound ell m hLP hBefore0 hHit0 hInc hCons0
  let F:=Y (e0+1+T)
  let bigSource:=fun j:ℕ=>Y ((V 0).1+1+ell j)
  let inner:=fun j:ℕ=>f^[ell j] '' Wq
  let outer:=fun j:ℕ=>f^[ell j] '' F
  have hBigHit(j:ℕ)(hj:j ≤ m):criticalOrbit d C.Ca.a (ell j)∈V0:=
    hAnti (by omega:((V 0).1+1) ≤ ((W 0).1+1)) (hHits j hj).2
  have hFopen:IsOpen F:=(actual_central_piece_base_properties hd hc hb hR).1
  have hWClosed:IsCompact (closure Wq):=by
    have hh:=actual_central_piece_base_properties (l:=(W q).1+1) hd hc hb hR
    exact isCompact_of_isClosed_isBounded isClosed_closure hh.2.2.1.closure
  refine ⟨ell,J,e0,T,e0+1+T,e1+1,filter_subset _ _,hMaj,rfl,?_,hTargetType,hEShield,hWCompact,?_,?_⟩
  · rw [←hDN,←hInnerDepth,Nat.add_sub_cancel_right]
  · intro j hj
    obtain ⟨hjM,hjlo,hjT⟩:=hJ j hj
    have hjT':ell j ≤ T:=hjT
    have hFComp:closure F⊆bigSource j:=by
      change closure (Y (e0+1+T))⊆Y ((V 0).1+1+ell j)
      rw [show e0+1+T=e0+T+1 by omega]
      exact actual_shielded_child_compact_in_intermediate hd hc hb hR (by omega) hFShield
    have hBigSub:bigSource j⊆Vq:=by
      have hjL:=hEllMono 0 j (by omega) hjM
      have hPLocal:depth (2*q)-depth 0≤ell 0:=hLP
      exact hAnti (by omega)
    have hBigImg:f^[ell j] '' bigSource j=V0:=by
      have hh:=actual_central_prefix_phase_image hd hc hb hR (q:=ell j) le_rfl (hBigHit j hjM)
      have hP:=actual_central_piece_base_properties (l:=(V 0).1+1) hd hc hb hR
      have he:connectedComponentIn V0 (criticalOrbit d C.Ca.a (ell j))=V0:=subset_antisymm (connectedComponentIn_subset _ _)
        (hP.2.1.subset_connectedComponentIn (hBigHit j hjM) subset_rfl)
      have he':connectedComponentIn (centralPiece hd C.Ca.a (C.Ca.J C.x) R ((V 0).1+1)) (criticalOrbit d C.Ca.a (ell j))=
        centralPiece hd C.Ca.a (C.Ca.J C.x) R ((V 0).1+1):=he
      simpa only [Nat.sub_self,iterate_zero,id_eq,preimage_id,he',f,bigSource,Y,V0] using hh
    have hBigB:FiberBound (f^[ell j]) (bigSource j) V0 (d^(2*q+m)):=
      FiberBound.weaken_degree (hBigDeg j hjM) (pow_le_pow_right₀ (by omega:1 ≤ d) (by omega))
    have hCompEq:f^[T-ell j]∘f^[ell j]=f^[T]:=by rw [←iterate_add,Nat.sub_add_cancel hjT']
    have hFPart:FiberBound (f^[ell j]) F (outer j) (d^5):=by
      have hFull:FiberBound (f^[T-ell j]∘f^[ell j]) F (Y (e0+1)) (d^5):=by rw [hCompEq];exact hDegF
      have hMap:MapsTo (f^[T-ell j]∘f^[ell j]) F (Y (e0+1)):=by rw [hCompEq];exact hMapF
      exact FiberBound.prefix_of_comp hFull hMap
    have hOutGeo:=actual_kl_central_buffer_image_geometry hd hc hb hdv hR hjT' hEShield hRet
    have hInnerHit:criticalOrbit d C.Ca.a T∈Y (e1+1):=hE1 ▸ hRetE
    have hInGeo:=actual_kl_central_buffer_image_geometry hd hc hb hdv hR hjT' hWSh hInnerHit
    have hIJ:TauCeti.IsJordanDomain (inner j):=by
      simpa only [hInnerDepth,hDN,inner,Wq,f,Y] using hInGeo.1
    have hOJ:TauCeti.IsJordanDomain (outer j):=hOutGeo.1
    have hClose:closure (inner j)⊆outer j:=by
      have hCompact: IsCompact (f^[ell j] '' closure Wq):=hWClosed.image (return_continuous d C.Ca.a (ell j))
      exact (closure_minimal (image_mono subset_closure) hCompact.isClosed).trans (image_mono hWCompact)
    have hOuterComp:closure (outer j)⊆B:=by
      have hDeep:((W 0).1+1) ≤ e0+(T-ell j):=by omega
      have hAnchor:criticalOrbit d C.Ca.a (ell j)∈B:=(hHits j hjM).2
      change closure (f^[ell j] '' Y (e0+1+T))⊆Y ((W 0).1+1)
      rw [hOutGeo.2.1]
      exact actual_shielded_component_compact_older hd hc hb hR hDeep hAnchor (hOutGeo.2.1 ▸ hOutGeo.2.2)
    let u:=ell j-s v
    have hu:0<u:=by dsimp [u];omega
    have huLe:u≤time E:=by dsimp [u];omega
    have hUTime:u+s v=ell j:=by dsimp [u];omega
    have hOuterTail:outer j=f^[u] '' L.U:=by
      change f^[ell j] '' Y (e0+1+T)=f^[u] '' L.U
      rw [←hStartF,Set.image_image]
      congr 1
      funext z
      rw [←iterate_add_apply,hUTime]
    have hInnerTail:inner j=f^[u] '' L'.U:=by
      change f^[ell j] '' Wq=f^[u] '' L'.U
      rw [←hStartW,Set.image_image]
      congr 1
      funext z
      rw [←iterate_add_apply,hUTime]
    have hRemain:time E-u=T-ell j:=by dsimp [u];omega
    have hReg:=actual_nested_central_return_regular_tail hd hc hb hR hu huLe L L' hLV' hLU' hLImage hL'Image hLCl
    have hP4a:BijOn (f^[T-ell j]) (outer j) (Y (e0+1)):=by
      simpa only [←hOuterTail,hRemain,hLV',f] using hReg.2.2.2.1
    have hP4b:(f^[T-ell j] '' closure (inner j))=closure (Y (e1+1)):=by
      simpa only [←hInnerTail,hRemain,hL'V',f] using hReg.2.2.2.2.1
    have hP4c:BijOn (f^[T-ell j]) (outer j\closure (inner j)) (Y (e0+1)\closure (Y (e1+1))):=by
      simpa only [←hOuterTail,←hInnerTail,hRemain,hLV',hL'V',f] using hReg.2.2.2.2.2.1
    have hP4d:∀z∈outer j,deriv (f^[T-ell j]) z≠0:=by
      simpa only [←hOuterTail,hRemain,f] using hReg.2.2.2.2.2.2
    exact ⟨hjT',hFComp,hBigSub,hBigImg,hBigB,hFPart,hIJ,hOJ,hClose,hOuterComp,hP4a,hP4b,hP4c,hP4d⟩
  · intro i hi j hj hij
    obtain ⟨hiM,hilo,hiT⟩:=hJ i hi
    obtain ⟨hjM,hjlo,hjT⟩:=hJ j hj
    have hDepthOld:(V (q-3)).1+1+r (q-3) ≤ e0+1:=by omega
    have hClose(i j:ℕ)(hi:i∈J)(hj:j∈J)(hij:i < j):
        Disjoint (closure (outer i)) (closure (outer j)):=by
      have hiM: i ≤ m:=(hJ i hi).1
      have hjM: j ≤ m:=(hJ j hj).1
      have hLt:ell i < ell j:=lt_of_lt_of_le (hInc i (by omega)) (hEllMono (i+1) j (by omega) hjM)
      have hSmall:visits d C.Ca.a B (criticalOrbit d C.Ca.a (ell i)) (ell j-ell i) ≤ m:=by
        rw [hClock i j hij.le hjM]
        omega
      exact actual_kl_buffer_pair_closed_disjoint hd hc hb hR hOldVBase hDepthOld hOldR hOldFirst hEShield hLt
        (hJ j hj).2.2 hRet hOldClock hSmall
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · exact hClose i j hi hj hlt
    · exact (hClose j i hj hi hlt).symm

end GeneralMultibrot.ActualKLPhysicalPackingFull
