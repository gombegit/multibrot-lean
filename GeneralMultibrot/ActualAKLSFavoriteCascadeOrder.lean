/- Exact actual favorite-depth exclusion from a literal KL central
cascade, and the genuine castle's first positive return cannot
precede the king time. These replace the source Prop.2.5's delicate
first/second child convention without identifying distinct nests. -/
module
public import GeneralMultibrot.ActualKLKingChildOrder
public import GeneralMultibrot.ActualKLConformalTail

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualPrimitiveTableauCensus GeneralMultibrot.ActualCentralCascade
open GeneralMultibrot.ActualKLKingChildOrder GeneralMultibrot.ActualOldestUnspoiledChild
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.ActualKLBaseLandingExtension GeneralMultibrot.ActualKLConformalTail
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualPrimitiveNestCutAvoidance
namespace GeneralMultibrot.ActualAKLSFavoriteCascadeOrder
set_option maxHeartbeats 5000000

/-- A genuine LittleReturn on exact central puzzle pieces supplies
its actual no-critical-intermediate tableau diagonal, independently
of the construction used to produce that branch. -/
theorem actual_little_return_tableau_diagonal {d v t:ℕ}(hd:2≤d)
    {c b:ℂ}(hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0<R)
    (L:LittleReturn d c t)(hV:L.V=centralPiece hd c b R v)(hU:L.U=centralPiece hd c b R (v+t)):
    ∀i:ℕ,0 < i → i < t → criticalOrbit d c i∉centralPiece hd c b R (v+t-i):=by
  let f:=criticalIter d c
  let Y:=centralPiece hd c b R
  have h0:(0:ℂ)∈L.U:=hU.symm ▸ (actual_central_piece_base_properties (l:=v+t) hd hc hb hR).2.2.2.2
  have hV':L.V=Y v:=hV
  have hRet:f^[t] 0∈Y v:=by rw [←hV'];exact L.maps h0
  have hEq:L.U=connectedComponentIn (f^[t] ⁻¹' L.V) 0:=by
    rw [hU,hV]
    exact (actual_inverse_central_piece_at_depth hd hc hb 0 hRet).symm
  obtain ⟨hVo,_,hVb,_,_⟩:=actual_central_piece_base_properties (l:=v) hd hc hb hR
  intro i hi hit hContra
  have hS:=actual_little_return_no_intermediate_critical hd hc L
  let j:=t-i
  have hIn:f^[i] 0∈Y (v+j):=by
    simpa only [Y,j,f,criticalOrbit,Nat.add_sub_assoc hit.le] using hContra
  have hImg:f^[i] '' L.U=connectedComponentIn (f^[j] ⁻¹' Y v) (f^[i] 0):=by
    rw [hEq,hV]
    exact phase_image_component hd c hit.le hVo hVb hRet
  have hHit:f^[j] (f^[i] 0)∈Y v:=by
    rw [←iterate_add_apply,Nat.sub_add_cancel hit.le]
    exact hRet
  rw [actual_inverse_central_piece_at_depth hd hc hb _ hHit] at hImg
  have hC:f^[i] '' L.U=Y (v+j):=hImg.trans (connectedComponentIn_eq hIn).symm
  have hZero:(0:ℂ)∈f^[i] '' L.U:=by rw [hC];exact (actual_central_piece_base_properties (l:=v+j) hd hc hb hR).2.2.2.2
  obtain ⟨x,hx,hfx⟩:=hZero
  exact hS x hx i hi hit hfx

/-- A favorite child depth cannot belong to the complete literal KL
central cascade band w=v+r through u=v+r*k. Every such depth is the
first child of its own actual parent at depth q-r. -/
theorem actual_favorite_depth_avoids_KL_cascade {d n r k p q s t:ℕ}(hd:2≤d)(hr:0<r)
    {c b:ℂ}(hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0<R)
    (hShield:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (hRet:criticalOrbit d c r∈centralPiece hd c b R (n+1))
    (hFirst:∀i:ℕ,0 < i → i < r → criticalOrbit d c i∉centralPiece hd c b R (n+1))
    (hk:0<k)(hBefore:∀j<k,criticalOrbit d c (r*j)∈centralPiece hd c b R (n+1+r))
    (hs:0<s)(hst:s < t)(hq:q=p+t)
    (hFirstP:criticalOrbit d c s∈centralPiece hd c b R p)
    (hFirstPmin:∀i:ℕ,0 < i → i < s → criticalOrbit d c i∉centralPiece hd c b R p)
    (hFav:criticalOrbit d c t∈centralPiece hd c b R p)
    (hFavDiag:∀i:ℕ,0 < i → i < t → criticalOrbit d c i∉centralPiece hd c b R (p+t-i)):
    ¬(n+1+r≤q∧q≤n+1+r*k):=by
  intro hBand
  let v:=n+1
  let P:=q-r
  let Y:=centralPiece hd c b R
  have anti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  have hPv:v≤P:=by dsimp [P,v];omega
  have hPu:P≤v+r*(k-1):=by
    have he:r*(k-1)+r=r*k:=by rw [←Nat.mul_succ,show (k-1).succ=k by omega]
    dsimp [P,v]
    omega
  have hPr:criticalOrbit d c r∈Y P:=by
    by_cases hk1:k=1
    · have he:P=v:=le_antisymm (by simpa [hk1] using hPu) hPv
      rw [he];exact hRet
    · have hk':0<k-1:=by omega
      have he:=actual_central_cascade_prefix hd hr hc hb hR hShield hRet hFirst hBefore
        (k-1) hk' 1 (by omega)
      exact anti hPu (by simpa only [Y,v,mul_one] using he)
  have hFirstQ(i:ℕ)(hi:0 < i)(hir:i < r):criticalOrbit d c i∉Y P:=
    fun e=>hFirst i hi hir (anti hPv e)
  have hPq:P<q:=by dsimp [P];omega
  have hpp:p<q:=by omega
  have hParEq:p=P:=actual_child_parent_depth_unique hpp hPq
    (by simpa [Y,hq] using hFav)
    (fun i hi hlt=>by simpa [Y,hq] using hFavDiag i hi (by omega))
    (by
      have he:q-P=r:=by dsimp [P];omega
      simpa only [he] using hPr)
    (fun i hi hlt e=>hFirstQ i hi (by dsimp [P] at hlt;omega) (anti (by dsimp [P];omega) e))
  have htr:t=r:=by dsimp [P] at hParEq;omega
  apply hFirstQ s hs (by omega)
  change criticalOrbit d c s∈centralPiece hd c b R P
  rw [←hParEq]
  exact hFirstP

/-- The true castle U=Y^(v+rk) cannot be revisited at a positive
time before the king time t, including returns during the earlier
central cascade. -/
theorem actual_king_castle_no_positive_return_before {d n r k t:ℕ}(hd:2≤d)(hr:2≤r)
    {c b:ℂ}(hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0<R)
    (hShield:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (hRet:criticalOrbit d c r∈centralPiece hd c b R (n+1))
    (hFirst:∀i:ℕ,0 < i → i < r → criticalOrbit d c i∉centralPiece hd c b R (n+1))
    (hk:0<k)(ht:r*k < t)
    (hBefore:∀j<k,criticalOrbit d c (r*j)∈centralPiece hd c b R (n+1+r))
    (hExit:criticalOrbit d c (r*k)∉centralPiece hd c b R (n+1+r))
    (hLater:∀i:ℕ,r*k < i → i < t → criticalOrbit d c i∉centralPiece hd c b R (n+1+r))
    (hHit:criticalOrbit d c t∈centralPiece hd c b R (n+1+r)):
    ∀i:ℕ,0 < i → i < t → criticalOrbit d c i∉centralPiece hd c b R (n+1+r*k):=by
  let v:=n+1
  let w:=v+r
  let Y:=centralPiece hd c b R
  have anti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  have hW:Y w⊆Y v:=anti (by dsimp [v,w];omega)
  have hU:Y (v+r*k)⊆Y w:=anti (by dsimp [v,w];nlinarith [Nat.le_mul_of_pos_right r hk])
  have hTimes:= (actual_child_diagonal_after_cascade hd hr hc hb hR hShield hRet hFirst hk ht hBefore hExit hLater (hW hHit)).1
  intro i hi hit hIn
  have hInW:=hU hIn
  rcases lt_trichotomy i (r*k) with h|h|h
  · obtain ⟨l,he⟩:=hTimes i h (hW hInW)
    have hl:0<l:=by
      by_contra! hn
      have he':l=0:=by omega
      rw [he',mul_zero] at he
      omega
    have hlk:l<k:=by by_contra! hn;exact (not_le_of_gt h) (he ▸ Nat.mul_le_mul_left r hn)
    let j:=r*(k-l)
    have hj:False:=by
      have hJ:criticalOrbit d c j∈Y w:=hBefore (k-l) (by omega)
      have hDep:w+j≤v+r*k:=by
        have e:r*(k-l)+r*l=r*k:=by rw [←Nat.mul_add,Nat.sub_add_cancel hlk.le]
        have hRle:r≤r*l:=Nat.le_mul_of_pos_right r hl
        dsimp [w,j,v];omega
      have hC:=actual_critical_tableau_copy hd hc hb hR (i:=i) (j:=j) (m:=w) (anti hDep hIn)
      have H:=hC.2 hJ
      have hI:i+j=r*k:=by dsimp [j];rw [he,←Nat.mul_add,Nat.add_sub_of_le hlk.le]
      rw [hI] at H
      exact hExit H
    exact hj
  · exact hExit (h ▸ hInW)
  · exact hLater i h hit hInW

end GeneralMultibrot.ActualAKLSFavoriteCascadeOrder
