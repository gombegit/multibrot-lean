/-
Actual KL castle, king, apartment and enlarged king. The critical
maps are the actual polynomial iterates, with strict buffer
inclusions and a single critical sheet of degree d.
-/
module
public import GeneralMultibrot.ActualKLTravelTimes
public import GeneralMultibrot.ActualGPLBranchFamily
public import GeneralMultibrot.ActualPairedFavoriteNest

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualPrimitiveNestCutAvoidance GeneralMultibrot.ActualShieldedChildBranch
open GeneralMultibrot.ActualCentralCascade GeneralMultibrot.ActualOldestUnspoiledChild
open GeneralMultibrot.ActualPairedFavoriteNest GeneralMultibrot.ActualShieldedGPLBranches
open GeneralMultibrot.ActualGenericPuzzleJordan GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualKLKingBuffers
set_option maxHeartbeats 5000000

/-- Every member of the actual finite central cascade retains a
complete preceding cut shield, and maps by the fixed first-return
iterate onto the immediately shallower member. -/
theorem actual_kl_cascade_shields {d n r k:ℕ} (hd:2≤d) (hr:0 < r)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R)
    (hShield:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (hRet:criticalOrbit d c r∈centralPiece hd c b R (n+1))
    (hFirst:∀i:ℕ,0 < i→i < r→criticalOrbit d c i∉centralPiece hd c b R (n+1))
    (hCentral:∀j < k,criticalOrbit d c (r*j)∈centralPiece hd c b R (n+1+r)):
    (∀j≤k,Disjoint (closure (centralPiece hd c b R (n+r*j+1)))
      (completeRaySet hd c (pulledPhases d (n+r*j) (actualLandedPhases d hd c b)))) :=by
  have hAnti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  have hPrefix:=actual_central_cascade_prefix hd hr hc hb hR hShield hRet hFirst hCentral
  intro j hj
  induction j with
  | zero => simpa using hShield
  | succ j ih =>
    have hPrev:=ih (by omega)
    have hHit:criticalOrbit d c r∈centralPiece hd c b R (n+r*j+1):=by
      by_cases hj0:j=0
      · simpa [hj0] using hRet
      · simpa only [mul_one,Nat.add_right_comm] using hPrefix j (Nat.pos_of_ne_zero hj0) 1 (by omega)
    have hDiag(i:ℕ)(hi:0 < i)(hir:i < r):criticalOrbit d c i∉centralPiece hd c b R (n+r*j+1+r-i):=
      fun h=>hFirst i hi hir (hAnti (by omega) h)
    obtain ⟨L,hLV,hLU,_,_,_,_,_,hAvoid,_,_,_⟩:=
      actual_shielded_central_child_branch hd hr hc hb hR hPrev hHit hDiag
    rw [hLU] at hAvoid
    rw [Nat.mul_succ]
    simpa only [Nat.add_assoc,Nat.add_comm 1 r] using hAvoid

theorem actual_kl_cascade_branch {d n r k j:ℕ} (hd:2≤d) (hr:0 < r)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R)
    (hShield:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (hRet:criticalOrbit d c r∈centralPiece hd c b R (n+1))
    (hFirst:∀i:ℕ,0 < i→i < r→criticalOrbit d c i∉centralPiece hd c b R (n+1))
    (hCentral:∀j < k,criticalOrbit d c (r*j)∈centralPiece hd c b R (n+1+r))
    (hj:j<k):
    ∃L:LittleReturn d c r,L.V=centralPiece hd c b R (n+r*j+1)∧
      L.U=centralPiece hd c b R (n+r*(j+1)+1)∧
      ((criticalIter d c)^[r] '' L.U=L.V)∧
      (∀z∈L.U,∀i:ℕ,0 < i→i < r→(criticalIter d c)^[i] z≠0)∧
      (∀w∈L.V,w≠criticalOrbit d c r→Nat.card {z:ℂ//z∈L.U∧(criticalIter d c)^[r] z=w}=d):=by
  have hPrev:=actual_kl_cascade_shields hd hr hc hb hR hShield hRet hFirst hCentral j hj.le
  have hAnti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  have hHit:criticalOrbit d c r∈centralPiece hd c b R (n+r*j+1):=by
    by_cases hj0:j=0
    · simpa [hj0] using hRet
    · simpa only [mul_one,Nat.add_right_comm] using actual_central_cascade_prefix hd hr hc hb hR hShield
        hRet hFirst hCentral j (Nat.pos_of_ne_zero hj0) 1 (by omega)
  obtain ⟨L,hLV,hLU,_,_,_,_,hSkip,_,hImg,_,hDeg⟩:=
    actual_shielded_central_child_branch hd hr hc hb hR hPrev hHit
      (fun i hi hir h=>hFirst i hi hir (hAnti (by omega) h))
  refine ⟨L,hLV,?_,hImg,hSkip,hDeg⟩
  rw [hLU,Nat.mul_succ]
  congr 1 <;> omega

/-- The last intermediate cascade piece has the critical value in
it, whereas the castle does not. This uses the true successive
map restrictions and not symbolic labels. -/
theorem actual_kl_castle_critical_value {d n r k:ℕ} (hd:2≤d) (hr:0 < r)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R)
    (hShield:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (hRet:criticalOrbit d c r∈centralPiece hd c b R (n+1))
    (hFirst:∀i:ℕ,0 < i→i < r→criticalOrbit d c i∉centralPiece hd c b R (n+1))
    (hk:0 < k)
    (hCentral:∀j < k,criticalOrbit d c (r*j)∈centralPiece hd c b R (n+1+r))
    (hExit:criticalOrbit d c (r*k)∉centralPiece hd c b R (n+1+r)):
    criticalOrbit d c r∈centralPiece hd c b R (n+r*(k-1)+1)∧
    criticalOrbit d c r∉centralPiece hd c b R (n+r*k+1):=by
  have hMap(j:ℕ)(hj:j<k):MapsTo ((criticalIter d c)^[r])
      (centralPiece hd c b R (n+r*(j+1)+1)) (centralPiece hd c b R (n+r*j+1)):=by
    obtain ⟨L,hV,hU,_⟩:=actual_kl_cascade_branch hd hr hc hb hR hShield hRet hFirst hCentral hj
    simpa only [hV,hU] using L.maps
  have hHit:criticalOrbit d c r∈centralPiece hd c b R (n+r*(k-1)+1):=by
    by_cases hk1:k=1
    · simpa [hk1] using hRet
    · simpa only [mul_one,Nat.add_right_comm] using actual_central_cascade_prefix hd hr hc hb hR hShield
        hRet hFirst hCentral (k-1) (by omega) 1 (by omega)
  refine ⟨hHit,?_⟩
  intro hGood
  have hTravel:∀i<k,criticalOrbit d c (r*(i+1))∈centralPiece hd c b R (n+r*(k-i)+1):=by
    intro i hi
    induction i with
    | zero => simpa using hGood
    | succ i ih =>
      have hI:=ih (by omega)
      have hJ:k-(i+1)<k:=by omega
      have he:k-(i+1)+1=k-i:=by omega
      have hX:=hMap (k-(i+1)) hJ (he.symm ▸ hI)
      have hOrb:(criticalIter d c)^[r] (criticalOrbit d c (r*(i+1)))=criticalOrbit d c (r*(i+1+1)):=by
        change (criticalIter d c)^[r] ((criticalIter d c)^[r*(i+1)] 0)=(criticalIter d c)^[r*(i+1+1)] 0
        rw [←iterate_add_apply,Nat.add_comm r (r*(i+1)),←Nat.mul_succ]
      simpa only [hOrb,Nat.succ_eq_add_one] using hX
  have hBad:=hTravel (k-1) (by omega)
  rw [show k-1+1=k by omega,show k-(k-1)=1 by omega,mul_one,
    show n+r+1=n+1+r by omega] at hBad
  exact hExit hBad

/-- Actual KL §2.2 king's apartment and Lemma 2.5 enlarged king.
The castle is the kth true cascade piece. The first return to V
after the castle exit occurs at s; the first return to W occurs
at t≥s. Hence the apartment, enlarged king, and actual king are
all true shielded central children with exact proper degree d. -/
theorem actual_kl_king_apartment_and_buffer {d n r k t:ℕ} (hd:2≤d) (hr:2≤r)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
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
    ∃s:ℕ,r*k < s∧s≤t∧
      (∀i:ℕ,r*k < i→i < s→criticalOrbit d c i∉centralPiece hd c b R (n+1))∧
      ∃LΔ:LittleReturn d c s,∃Lhat LA:LittleReturn d c t,
      LΔ.V=centralPiece hd c b R (n+1)∧Lhat.V=LΔ.V∧
      LA.V=centralPiece hd c b R (n+1+r)∧
      LΔ.U=centralPiece hd c b R (n+1+s)∧Lhat.U=centralPiece hd c b R (n+1+t)∧
      LA.U=centralPiece hd c b R (n+1+r+t)∧
      closure LΔ.U⊆centralPiece hd c b R (n+1+r*k)∧
      Lhat.U⊆LΔ.U∧closure LA.U⊆Lhat.U∧closure LA.U⊆LΔ.U∧
      ((criticalIter d c)^[s] '' LΔ.U=LΔ.V)∧
      ((criticalIter d c)^[t] '' Lhat.U=Lhat.V)∧
      ((criticalIter d c)^[t] '' LA.U=LA.V)∧
      (∀w∈LΔ.V,w≠criticalOrbit d c s→Nat.card {z:ℂ//z∈LΔ.U∧(criticalIter d c)^[s] z=w}=d)∧
      (∀w∈Lhat.V,w≠criticalOrbit d c t→Nat.card {z:ℂ//z∈Lhat.U∧(criticalIter d c)^[t] z=w}=d)∧
      (∀w∈LA.V,w≠criticalOrbit d c t→Nat.card {z:ℂ//z∈LA.U∧(criticalIter d c)^[t] z=w}=d):=by
  classical
  let D:=n+1
  let Y:=centralPiece hd c b R
  have hAnti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  have hHitV:criticalOrbit d c t∈Y D:=hAnti (by dsimp [D];omega) hHit
  have hEx:∃s:ℕ,r*k < s∧criticalOrbit d c s∈Y D:=⟨t,ht,hHitV⟩
  let s:=Nat.find hEx
  have hs:r*k < s:=(Nat.find_spec hEx).1
  have hsV:criticalOrbit d c s∈Y D:=(Nat.find_spec hEx).2
  have hsT:s≤t:=Nat.find_min' hEx ⟨ht,hHitV⟩
  have hsFirst(i:ℕ)(hi:r*k < i)(his:i < s):criticalOrbit d c i∉Y D:=
    fun e=>(not_le_of_gt his) (Nat.find_min' hEx ⟨hi,e⟩)
  have hDiagS:∀i:ℕ,0 < i→i < s→criticalOrbit d c i∉Y (D+s-i):=
    (actual_child_diagonal_after_cascade hd hr hc hb hR hShield hRet hFirst hk hs hCentral hExit
      (fun i hi his e=>hsFirst i hi his (hAnti (by dsimp [D];omega) e)) hsV).2
  have hDiagT:∀i:ℕ,0 < i→i < t→criticalOrbit d c i∉Y (D+t-i):=
    (actual_child_diagonal_after_cascade hd hr hc hb hR hShield hRet hFirst hk ht hCentral hExit hLater hHitV).2
  have hr0:0 < r:=by omega
  have hs0:0 < s:=by omega
  have ht0:0 < t:=by omega
  obtain ⟨LΔ,hΔV,hΔU,_,_,_,_,_,hΔShield,hΔImg,_,hΔDeg⟩:=
    actual_shielded_central_child_branch hd hs0 hc hb hR hShield hsV hDiagS
  obtain ⟨Lhat,hhatV,hhatU,_,_,_,_,_,hhatShield,hhatImg,_,hhatDeg⟩:=
    actual_shielded_central_child_branch hd ht0 hc hb hR hShield hHitV hDiagT
  obtain ⟨LW,hWV,hWU,_,_,_,_,_,hWShield,_,_,_⟩:=
    actual_shielded_central_child_branch hd hr0 hc hb hR hShield hRet
      (fun i hi hir h=>hFirst i hi hir (hAnti (by omega) h))
  have hWSh:Disjoint (closure (Y (n+r+1))) (completeRaySet hd c (pulledPhases d (n+r) (actualLandedPhases d hd c b))):=by
    rw [hWU] at hWShield
    simpa only [show n+r+1=n+1+r by omega] using hWShield
  have hDiagW(i:ℕ)(hi:0 < i)(hit:i < t):criticalOrbit d c i∉Y (n+r+1+t-i):=
    fun h=>hDiagT i hi hit (hAnti (by dsimp [D];omega) h)
  obtain ⟨LA,hAV,hAU,_,_,_,_,_,hAShield,hAImg,_,hADeg⟩:=
    actual_shielded_central_child_branch hd ht0 hc hb hR hWSh
      (by simpa only [show n+r+1=n+1+r by omega] using hHit) hDiagW
  have hAV':LA.V=Y (D+r):=by simpa only [D,show n+r+1=n+1+r by omega] using hAV
  have hAU':LA.U=Y (D+r+t):=by simpa only [D,show n+r+1=n+1+r by omega] using hAU
  have hΔSh:Disjoint (closure (Y (n+s+1))) (completeRaySet hd c (pulledPhases d (n+s) (actualLandedPhases d hd c b))):=by
    rw [hΔU] at hΔShield
    simpa only [show n+s+1=n+1+s by omega] using hΔShield
  have hASh:Disjoint (closure (Y (n+r+t+1))) (completeRaySet hd c (pulledPhases d (n+r+t) (actualLandedPhases d hd c b))):=by
    rw [hAU] at hAShield
    simpa only [show n+r+t+1=n+r+1+t by omega] using hAShield
  have hΔComp:closure LΔ.U⊆Y (D+r*k):=by
    rw [hΔU,show n+1+s=n+s+1 by omega]
    exact actual_shielded_child_compact_in_intermediate hd hc hb hR (by dsimp [D];omega) hΔSh
  have hhatSub:Lhat.U⊆LΔ.U:=by
    rw [hhatU,hΔU]
    exact hAnti (by omega)
  have hAComp:closure LA.U⊆Lhat.U:=by
    rw [hAU,hhatU,show n+r+1+t=n+r+t+1 by omega]
    exact actual_shielded_child_compact_in_intermediate hd hc hb hR (by omega) hASh
  exact ⟨s,hs,hsT,hsFirst,LΔ,Lhat,LA,hΔV,hhatV.trans hΔV.symm,hAV',hΔU,hhatU,hAU',
    hΔComp,hhatSub,hAComp,hAComp.trans hhatSub,hΔImg,hhatImg,hAImg,hΔDeg,hhatDeg,hADeg⟩

end GeneralMultibrot.ActualKLKingBuffers
