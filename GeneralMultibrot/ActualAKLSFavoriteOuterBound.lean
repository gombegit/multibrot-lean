/- Actual AKLS Lemma 2.4 in the outer-depth case V ⊃ Q ⊃ W.
The next good favorite Q' and its true first child are compared
via physical returning components and two finite-degree pullbacks.
No presumed conformal annular lift or symbolic puzzle is used. -/
module
public import GeneralMultibrot.ActualAKLSReturnModulusBounds
public import GeneralMultibrot.ActualPairedFavoriteNest

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualKLBaseLandingExtension GeneralMultibrot.ActualKLRingModuli
open GeneralMultibrot.ActualPhysicalPullbackModulus GeneralMultibrot.ActualKLFiberTelescope
open GeneralMultibrot.ActualAKLSLandingModulus GeneralMultibrot.ActualAKLSChildReturnModulus
open GeneralMultibrot.ActualAKLSReturnModulusBounds GeneralMultibrot.ActualPairedFavoriteNest
open GeneralMultibrot.ActualShieldedChildBranch GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualPrimitiveNestCutAvoidance
namespace GeneralMultibrot.ActualAKLSFavoriteOuterBound
set_option maxHeartbeats 6000000

theorem actual_favorite_outer_mod_bound_with_L {L:ℝ}(hL:1≤L)
    (hψ:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L)
    {d n m r e t s:ℕ}(hd:2≤d)(hr:0 < r)(he:0 < e)(het:e < t)(hs:0 < s)
    {c b:ℂ}(hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    {R:ℝ}(hR:0<R)
    (hShieldV:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (hShieldQ:Disjoint (closure (centralPiece hd c b R (m+1)))
      (completeRaySet hd c (pulledPhases d m (actualLandedPhases d hd c b))))
    (hDepth:n+1≤m+1)(hDepth':m+1≤n+1+r)
    (hRetV:criticalOrbit d c r∈centralPiece hd c b R (n+1))
    (hFirstV:∀i:ℕ,0 < i → i < r → criticalOrbit d c i∉centralPiece hd c b R (n+1))
    (hRetQ:criticalOrbit d c e∈centralPiece hd c b R (m+1))
    (hFirstQ:∀i:ℕ,0 < i → i < e → criticalOrbit d c i∉centralPiece hd c b R (m+1))
    (hGood:criticalOrbit d c t∈centralPiece hd c b R (m+1+e))
    (hDiag:∀i:ℕ,0 < i → i < t → criticalOrbit d c i∉centralPiece hd c b R (m+1+t-i))
    (hRetNext:criticalOrbit d c s∈centralPiece hd c b R (m+1+t))
    (hFirstNext:∀i:ℕ,0 < i → i < s → criticalOrbit d c i∉centralPiece hd c b R (m+1+t))
    {δ:ℝ}(hδV:AllReturnModGE hd c b R (n+1) δ)
    (hδW:AllReturnModGE hd c b R (n+1+r) δ):
    δ≤(16*L^2)^3*(d:ℝ)^2*
      physicalMod (centralPiece hd c b R (m+1+t)) (centralPiece hd c b R (m+1+t+s)):=by
  let f:=criticalIter d c
  let Y:=centralPiece hd c b R
  let v:=n+1
  let w:=v+r
  let q:=m+1
  let V:=Y v
  let W:=Y w
  let Q:=Y q
  let Q':=Y (q+t)
  let P':=Y (q+t+s)
  let K:=16*L^2
  have hLpos:0<L:=lt_of_lt_of_le zero_lt_one hL
  have hK:0<K:=by dsimp [K];positivity
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hKbig:1≤K*(d:ℝ):=by
    dsimp [K]
    have hd2:2≤(d:ℝ):=by exact_mod_cast hd
    have hL2:1≤L^2:=by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hd2 (show 0≤L^2 by positivity)]
  have anti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  have hre:r≤e:=by by_contra! h;exact hFirstV e he h (anti hDepth hRetQ)
  have hWQ:W⊆Q:=anti hDepth'
  have hQ'W:Q'⊆W:=anti (by dsimp [q,w,v];omega)
  have hQ'V:Q'⊆V:=anti (by dsimp [q,v];omega)
  have ht0:0<t:=by omega
  have hRet':criticalOrbit d c t∈Q:=anti (by omega) hGood
  obtain ⟨LW,hWV,hWU,hWEq,_,_,_,_,hShieldW,hWImg,hWProp,hWDeg⟩:=
    actual_shielded_central_child_branch hd hr hc hb hR hShieldV hRetV
      (fun i hi hir h=>hFirstV i hi hir (anti (by omega) h))
  obtain ⟨LQ,hQV,hQU,hQEq,_,_,_,_,hShieldQ',hQImg,hQProp,hQDeg⟩:=
    actual_shielded_central_child_branch hd ht0 hc hb hR hShieldQ hRet' hDiag
  obtain ⟨LP,hPV,hPU,hPEq,_,_,_,_,hShieldP',hPImg,hPProp,hPDeg⟩:=
    actual_shielded_central_child_branch hd hs hc hb hR (n:=m+t)
      (by simpa [Nat.add_assoc,Nat.add_comm t 1] using (show Disjoint (closure (centralPiece hd c b R (m+1+t))) _ from hQU ▸ hShieldQ'))
      (by simpa [Nat.add_assoc,Nat.add_comm t 1] using hRetNext)
      (fun i hi his h=>hFirstNext i hi his (anti (show m+1+t≤m+t+1+s-i by omega) h))
  have hPW:LP.U=P':=by simpa [P',Y,q,Nat.add_assoc,Nat.add_comm t 1] using hPU
  have hPV':LP.V=Q':=by simpa [Q',Y,q,Nat.add_assoc,Nat.add_comm t 1] using hPV
  have hPImg':f^[s] '' P'=Q':=by rwa [hPW,hPV'] at hPImg
  have hPComp:P'=connectedComponentIn (f^[s] ⁻¹' Q') 0:=by rwa [hPW,hPV'] at hPEq
  have hP'Q':closure P'⊆Q':=by rw [←hPW,←hPV'];exact LP.closureIn
  have hQ'compactW:closure Q'⊆W:=by
    have hS:Disjoint (closure (Y (m+t+1)))
        (completeRaySet hd c (pulledPhases d (m+t) (actualLandedPhases d hd c b))):=by
      simpa only [Y,hQU,Nat.add_right_comm] using hShieldQ'
    have H:=actual_shielded_child_compact_in_intermediate hd hc hb hR (show w≤m+t by dsimp [w,v];omega) hS
    simpa only [Q',W,Y,q,Nat.add_right_comm] using H
  have hQU':LQ.U=Q':=hQU
  have hQV':LQ.V=Q:=hQV
  have hQF:f^[t] '' Q'=Q:=by rwa [hQU',hQV'] at hQImg
  have hQP(B:Set ℂ)(hB:IsCompact B)(hBQ:B⊆Q):IsCompact (Q'∩f^[t] ⁻¹'B):=by
    rw [←hQU'];exact hQProp B hB (hQV'.symm ▸ hBQ)
  have hQFib:FiberBound (f^[t]) Q' Q d:=
    (actual_shielded_child_all_fiber_bound hd ht0 hc hb hR hShieldQ hRet' hDiag).2
  have hts:t≤s:=by
    by_contra! h
    have H:=actual_child_no_early_self_image hd hc hb hR hRet' hDiag s hs h
    exact disjoint_left.1 H (mem_image_of_mem _ (actual_central_piece_base_properties (l:=q+t) hd hc hb hR).2.2.2.2) hRetNext
  have hQJ:TauCeti.IsJordanDomain Q:=actual_central_piece_jordan hd hc hb hDiv hR q
  have hQ'J:TauCeti.IsJordanDomain Q':=actual_central_piece_jordan hd hc hb hDiv hR _
  have hP'J:TauCeti.IsJordanDomain P':=actual_central_piece_jordan hd hc hb hDiv hR _
  have hWJ:TauCeti.IsJordanDomain W:=actual_central_piece_jordan hd hc hb hDiv hR w
  have hVJ:TauCeti.IsJordanDomain V:=actual_central_piece_jordan hd hc hb hDiv hR v
  have h0P':(0:ℂ)∈P':=(actual_central_piece_base_properties (l:=q+t+s) hd hc hb hR).2.2.2.2
  by_cases htsEq:s=t
  · subst s
    -- The next good child itself is the returned image of its first child.
    let B:=fixedDepthCell hd c b R (q+t-r) (f^[r] 0)
    have hQ'E:Q'=connectedComponentIn (f^[t] ⁻¹'Q) 0:=by rwa [hQU',hQV'] at hQEq
    have hBImg:f^[r] '' Q'=B:=by
      rw [hQ'E,phase_image_component hd c (show r≤t by omega) hQJ.isOpen hQJ.isBounded hRet']
      have hHit:f^[t-r] (f^[r] 0)∈Q:=by rw [←iterate_add_apply,Nat.sub_add_cancel (show r≤t by omega)];exact hRet'
      simpa only [B,Nat.add_sub_assoc (show r≤t by omega)] using actual_inverse_central_piece_at_depth hd hc hb _ hHit
    have h0Q':(0:ℂ)∈Q':=(actual_central_piece_base_properties (l:=q+t) hd hc hb hR).2.2.2.2
    have haB:f^[r] 0∈B:=hBImg ▸ mem_image_of_mem _ h0Q'
    have hHitV:f^[t-r] (f^[r] 0)∈V:=by
      rw [←iterate_add_apply,Nat.sub_add_cancel (show r≤t by omega)]
      exact anti hDepth hRet'
    obtain ⟨hBJ,hBN,hδ⟩:=actual_deeper_return_cell_mod_with_L hLpos hψ hd (j:=t-r)
      (by omega) hc hb hDiv hR hShieldV hRetV hHitV
      (show n+1+(t-r)≤q+t-r by omega) haB hδV
    have hWU':LW.U=W:=hWU
    have hWV':LW.V=V:=hWV
    have hWMap:f^[r] '' W=V:=by rwa [hWV',hWU'] at hWImg
    have hWP(D:Set ℂ)(hD:IsCompact D)(hDV:D⊆V):IsCompact (W∩f^[r] ⁻¹'D):=by
      rw [←hWU'];exact hWProp D hD (hWV'.symm ▸ hDV)
    have hWFib:FiberBound (f^[r]) W V d:=
      (actual_shielded_child_all_fiber_bound hd hr hc hb hR hShieldV hRetV
        (fun i hi hir h=>hFirstV i hi hir (anti (by omega) h))).2
    have hMapB:MapsTo (f^[r]) (closure Q') (closure B):=
      ((show MapsTo (f^[r]) Q' B from fun z hz=>hBImg ▸ mem_image_of_mem _ hz).mono_right subset_closure).closure_left
        (return_continuous d c r) isClosed_closure
    have hCov1:=actual_physical_pullback_mod_ge_with_L hLpos hψ hWJ hQ'J hVJ hBJ
      hQ'compactW hBN (iterate_holo d c r) hWMap hWP hWFib hMapB
    have hM:=physicalMod_outer_mono hWJ hQJ hQ'J hQ'compactW hWQ
    have hMapP:MapsTo (f^[t]) (closure P') (closure Q'):=
      ((show MapsTo (f^[t]) P' Q' from fun z hz=>hPImg' ▸ mem_image_of_mem _ hz).mono_right subset_closure).closure_left
        (return_continuous d c t) isClosed_closure
    have hCov2:=actual_physical_pullback_mod_ge_with_L hLpos hψ hQ'J hP'J hQJ hQ'J
      hP'Q' (hQ'compactW.trans hWQ) (iterate_holo d c t) hQF hQP hQFib hMapP
    calc
      _≤K*physicalMod V B:=hδ
      _≤K*((K*(d:ℝ))*physicalMod W Q'):=mul_le_mul_of_nonneg_left hCov1 hK.le
      _≤K*((K*(d:ℝ))*physicalMod Q Q'):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM (by positivity)) hK.le
      _≤K*((K*(d:ℝ))*((K*(d:ℝ))*physicalMod Q' P')):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCov2 (by positivity)) hK.le
      _=_:=by dsimp [K,Q',P',Y,q];ring
  · have hst:t<s:=lt_of_le_of_ne hts (Ne.symm htsEq)
    let a':=f^[t] 0
    let D':=fixedDepthCell hd c b R (q+s) a'
    have hPosD':0<s-t:=by omega
    have hImg:f^[t] '' P'=D':=by
      rw [hPComp,phase_image_component hd c hts hQ'J.isOpen hQ'J.isBounded hRetNext]
      have hHit:f^[s-t] a'∈Q':=by dsimp [a'];rw [←iterate_add_apply,Nat.sub_add_cancel hts];exact hRetNext
      simpa only [D',a',Nat.add_assoc,Nat.add_sub_of_le hts] using actual_inverse_central_piece_at_depth hd hc hb _ hHit
    have ha':a'∈W:=anti (by dsimp [w,v,q];omega) hGood
    have hHitW:f^[s-t] a'∈W:=by
      dsimp [a'];rw [←iterate_add_apply,Nat.sub_add_cancel hts];exact hQ'W hRetNext
    have hDmem:a'∈D':=hImg ▸ mem_image_of_mem _ h0P'
    obtain ⟨hDJ,hDN,hδ⟩:=actual_deeper_return_cell_mod_with_L hLpos hψ hd hPosD' hc hb hDiv hR
      (n:=n+r) (by simpa [hWU,Nat.add_assoc,Nat.add_comm r 1] using hShieldW)
      (by simpa [W,Y,w,v,Nat.add_assoc,Nat.add_comm r 1] using ha')
      (by simpa [W,Y,w,v,Nat.add_assoc,Nat.add_comm r 1] using hHitW)
      (by omega :n+r+1+(s-t)≤q+s) hDmem (by simpa [Nat.add_assoc,Nat.add_comm r 1] using hδW)
    have hDN':closure D'⊆W:=by simpa [W,Y,w,v,Nat.add_assoc,Nat.add_comm r 1] using hDN
    have hδ':δ≤K*physicalMod W D':=by simpa [W,Y,w,v,Nat.add_assoc,Nat.add_comm r 1,K] using hδ
    have hM:=physicalMod_outer_mono hWJ hQJ hDJ hDN' hWQ
    have hMapP:MapsTo (f^[t]) (closure P') (closure D'):=
      ((show MapsTo (f^[t]) P' D' from fun z hz=>hImg ▸ mem_image_of_mem _ hz).mono_right subset_closure).closure_left
        (return_continuous d c t) isClosed_closure
    have hCov:=actual_physical_pullback_mod_ge_with_L hLpos hψ hQ'J hP'J hQJ hDJ
      hP'Q' (hDN'.trans hWQ) (iterate_holo d c t) hQF hQP hQFib hMapP
    have hmNon:0≤physicalMod Q' P':=(physicalMod_pos hQ'J hP'J hP'Q').le
    calc
      _≤K*physicalMod W D':=hδ'
      _≤K*physicalMod Q D':=mul_le_mul_of_nonneg_left hM hK.le
      _≤K*((K*(d:ℝ))*physicalMod Q' P'):=mul_le_mul_of_nonneg_left hCov hK.le
      _≤(K*(d:ℝ))*(K*((K*(d:ℝ))*physicalMod Q' P')):=by
        have hNon:0≤K*((K*(d:ℝ))*physicalMod Q' P'):=by positivity
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hKbig hNon
      _=_:=by dsimp [K,Q',P',Y,q];ring

end GeneralMultibrot.ActualAKLSFavoriteOuterBound
