/-
Literal KL §2.4 castle extension. A useful direct puzzle argument
avoids assuming a symbolic kingdom first-landing map: the critical
orbit cannot return to the castle before the king time; hence
every critical inverse branch to the castle is inside the king.
This yields the exact degree-d extended first child of the king
(Cor. 2.4).
-/
module
public import GeneralMultibrot.ActualKLKingBuffers

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualPrimitiveNestCutAvoidance GeneralMultibrot.ActualShieldedChildBranch
open GeneralMultibrot.ActualCentralCascade GeneralMultibrot.ActualOldestUnspoiledChild
open GeneralMultibrot.ActualPairedFavoriteNest GeneralMultibrot.ActualKLKingBuffers
open GeneralMultibrot.ActualPrimitiveTableauCensus GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualSatellitePortraitCard
namespace GeneralMultibrot.ActualKLCastleReturnExtension
set_option maxHeartbeats 5000000

/-- True critical trajectory avoids the castle at every positive
absolute time before the first return to W after this cascade. -/
theorem actual_kl_no_critical_castle_return_before_king {d n r k t:ℕ} (hd:2≤d) (hr:2≤r)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R)
    (hShield:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (hRet:criticalOrbit d c r∈centralPiece hd c b R (n+1))
    (hFirst:∀i:ℕ,0 < i→i < r→criticalOrbit d c i∉centralPiece hd c b R (n+1))
    (hk:0 < k) (ht:r*k < t)
    (hCentral:∀j < k,criticalOrbit d c (r*j)∈centralPiece hd c b R (n+1+r))
    (hExit:criticalOrbit d c (r*k)∉centralPiece hd c b R (n+1+r))
    (hLater:∀i:ℕ,r*k < i→i < t→criticalOrbit d c i∉centralPiece hd c b R (n+1+r))
    (hHit:criticalOrbit d c t∈centralPiece hd c b R (n+1+r)):
    ∀i:ℕ,0 < i→i < t→criticalOrbit d c i∉centralPiece hd c b R (n+1+r*k):=by
  let D:=n+1
  let Y:=centralPiece hd c b R
  have hAnti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  have hKr:r≤r*k:=Nat.le_mul_of_pos_right r hk
  have hToW:Y (D+r*k)⊆Y (D+r):=hAnti (by omega)
  have hToV:Y (D+r*k)⊆Y D:=hAnti (by omega)
  obtain ⟨hMultiple,_⟩:=actual_child_diagonal_after_cascade hd hr hc hb hR hShield hRet hFirst
    hk ht hCentral hExit hLater (hAnti (by omega) hHit)
  intro i hi hit h
  rcases lt_trichotomy i (r*k) with hlt|he|hlt
  · have hDiv : r ∣ i :=hMultiple i hlt (hToV h)
    obtain ⟨j,he⟩:=hDiv
    have hj:0 < j:=by
      by_contra! h0
      have hZ:j=0:=by omega
      simp [hZ] at he
      omega
    have hjk : j < k :=by
      by_contra! hNot
      have hM:=Nat.mul_le_mul_left r hNot
      omega
    have hRle : r ≤ i :=by rw [he];exact Nat.le_mul_of_pos_right r hj
    let l:=r*k-i
    have hlEq:l=r*(k-j):=by dsimp [l];rw [he,Nat.mul_sub_left_distrib]
    have hL:criticalOrbit d c l∈Y (D+r):=hlEq.symm ▸ hCentral (k-j) (by omega)
    have hCopy:=actual_critical_tableau_copy hd hc hb hR (m:=D+r) (j:=l) (i:=i)
      (hAnti (by dsimp [l];omega) h)
    have e:=hCopy.2 hL
    rw [show i+l=r*k by dsimp [l];omega] at e
    exact hExit e
  · exact hExit (he ▸ hToW h)
  · exact hLater i hlt hit (hToW h)

/-- KL Corollary 2.4, actual first child of the king extended to
the older castle. The enlargement is itself a proper degree-d
polynomial iterate restriction, lies inside A, and contains the
closed true new first child of A. -/
theorem actual_kl_king_first_child_castle_extension {d n r k t m:ℕ} (hd:2≤d)
    (hr:2≤r) {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R)
    (hShield:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (hRet:criticalOrbit d c r∈centralPiece hd c b R (n+1))
    (hFirst:∀i:ℕ,0 < i→i < r→criticalOrbit d c i∉centralPiece hd c b R (n+1))
    (hk:0 < k) (ht:r*k < t)
    (hCentral:∀j < k,criticalOrbit d c (r*j)∈centralPiece hd c b R (n+1+r))
    (hExit:criticalOrbit d c (r*k)∉centralPiece hd c b R (n+1+r))
    (hLater:∀i:ℕ,r*k < i→i < t→criticalOrbit d c i∉centralPiece hd c b R (n+1+r))
    (hHit:criticalOrbit d c t∈centralPiece hd c b R (n+1+r))
    (hASh:Disjoint (closure (centralPiece hd c b R (n+r+t+1)))
      (completeRaySet hd c (pulledPhases d (n+r+t) (actualLandedPhases d hd c b))))
    (hm:0 < m) (hHitA:criticalOrbit d c m∈centralPiece hd c b R (n+r+t+1))
    (hFirstA:∀i:ℕ,0 < i→i < m→criticalOrbit d c i∉centralPiece hd c b R (n+r+t+1)):
    ∃L:LittleReturn d c m,∃L':LittleReturn d c m,
      L.V=centralPiece hd c b R (n+r*k+1)∧L.U=centralPiece hd c b R (n+r*k+1+m)∧
      L'.V=centralPiece hd c b R (n+r+t+1)∧L'.U=centralPiece hd c b R (n+r+t+1+m)∧
      L.U⊆L'.V∧closure L'.U⊆L.U∧
      ((criticalIter d c)^[m] '' L.U=L.V)∧((criticalIter d c)^[m] '' L'.U=L'.V)∧
      (∀w∈L.V,w≠criticalOrbit d c m→Nat.card {z:ℂ//z∈L.U∧(criticalIter d c)^[m] z=w}=d)∧
      (∀w∈L'.V,w≠criticalOrbit d c m→Nat.card {z:ℂ//z∈L'.U∧(criticalIter d c)^[m] z=w}=d):=by
  let UDepth:=n+r*k+1
  let ADepth:=n+r+t+1
  let Y:=centralPiece hd c b R
  have hAnti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  have hCastleNo:=actual_kl_no_critical_castle_return_before_king hd hr hc hb hR hShield hRet hFirst
    hk ht hCentral hExit hLater hHit
  have hSub:Y ADepth⊆Y UDepth:=hAnti (by dsimp [ADepth,UDepth];omega)
  have hHitU:criticalOrbit d c m∈Y UDepth:=hSub hHitA
  have tm:t≤m:=by
    by_contra! hlt
    exact hCastleNo m hm hlt (by simpa only [UDepth,Nat.add_right_comm] using hHitU)
  have hDiag(i:ℕ)(hi:0 < i)(him:i < m):criticalOrbit d c i∉Y (UDepth+m-i):=by
    intro h
    let j:=m-i
    have hj:0 < j:=by dsimp [j];omega
    have hCopy:=actual_critical_tableau_copy hd hc hb hR (m:=UDepth) (j:=j) (i:=i)
      (by simpa only [show UDepth+j=UDepth+m-i by dsimp [j];omega] using h)
    have hJ:criticalOrbit d c j∈Y UDepth:=hCopy.1 (by rw [show i+j=m by dsimp [j];omega];exact hHitU)
    have hJt:t≤j:=by
      by_contra! hlt
      exact hCastleNo j hj hlt (by simpa only [UDepth,Nat.add_right_comm] using hJ)
    have hKr:r≤r*k:=Nat.le_mul_of_pos_right r hk
    exact hFirstA i hi him (hAnti (by dsimp [UDepth,ADepth,j] at *;omega) h)
  have hUSh:=actual_kl_cascade_shields hd (show 0 < r by omega) hc hb hR hShield hRet hFirst hCentral k le_rfl
  obtain ⟨L,hLV,hLU,_,_,_,_,_,_,hImg,_,hDeg⟩:=
    actual_shielded_central_child_branch hd hm hc hb hR hUSh hHitU hDiag
  obtain ⟨L',hL'V,hL'U,_,_,_,_,_,hL'Sh,hImg',_,hDeg'⟩:=
    actual_shielded_central_child_branch hd hm hc hb hR hASh hHitA
      (fun i hi him h=>hFirstA i hi him (hAnti (by omega) h))
  have hContain:L.U⊆L'.V:=by
    rw [hLU,hL'V]
    have hKr:r≤r*k:=Nat.le_mul_of_pos_right r hk
    exact hAnti (by omega)
  have hComp:closure L'.U⊆L.U:=by
    rw [hLU,hL'U,show n+r+t+1+m=n+r+t+m+1 by omega]
    have hNew:Disjoint (closure (Y (n+r+t+m+1)))
        (completeRaySet hd c (pulledPhases d (n+r+t+m) (actualLandedPhases d hd c b))):=by
      rw [hL'U] at hL'Sh
      simpa only [show n+r+t+1+m=n+r+t+m+1 by omega] using hL'Sh
    exact actual_shielded_child_compact_in_intermediate hd hc hb hR (by omega) hNew
  exact ⟨L,L',hLV,hLU,hL'V,hL'U,hContain,hComp,hImg,hImg',hDeg,hDeg'⟩

end GeneralMultibrot.ActualKLCastleReturnExtension
