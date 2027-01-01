/- Exact literal KL king location in the first/second-child order
of its real first-return domain W. The literal king dynasty must
not be confused with the AKLS oldest-unspoiled convention when
one of these first children is unspoiled. -/
module
public import GeneralMultibrot.ActualKLDynastyNest
public import GeneralMultibrot.ActualCentralCascade
public import GeneralMultibrot.ActualOldestUnspoiledChild

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.ActualPrimitiveTableauCensus
open GeneralMultibrot.ActualCentralCascade GeneralMultibrot.ActualOldestUnspoiledChild
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary GeneralMultibrot.ActualCommonFirstKingdomItinerary
namespace GeneralMultibrot.ActualKLKingChildOrder
set_option maxHeartbeats 5000000

/-- A genuine KL king of V is the first child of W in a one-step
cascade, or its exact second child otherwise. In the latter case
W has the genuine r-return cascade up through the exit at k-1,
including k=2 (the potentially unspoiled first child). -/
theorem actual_king_first_or_second_child {d n r k t:ℕ}(hd:2≤d)(hr:2≤r)
    {c b:ℂ}(hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1)
    {R:ℝ}(hR:0 < R)
    (hShield:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (hRet:criticalOrbit d c r∈centralPiece hd c b R (n+1))
    (hFirst:∀i:ℕ,0 < i → i < r → criticalOrbit d c i∉centralPiece hd c b R (n+1))
    (hk:0 < k)(ht:r*k < t)
    (hBefore:∀j < k,criticalOrbit d c (r*j)∈centralPiece hd c b R (n+1+r))
    (hExit:criticalOrbit d c (r*k)∉centralPiece hd c b R (n+1+r))
    (hLater:∀i:ℕ,r*k < i → i < t → criticalOrbit d c i∉centralPiece hd c b R (n+1+r))
    (hHit:criticalOrbit d c t∈centralPiece hd c b R (n+1+r)):
    let Y:=centralPiece hd c b R
    let w:=n+1+r
    (k=1∧∀i:ℕ,0 < i → i < t → criticalOrbit d c i∉Y w)∨
    (1 < k∧criticalOrbit d c r∈Y w∧
      (∀i:ℕ,0 < i → i < r → criticalOrbit d c i∉Y w)∧
      (∀j < k-1,criticalOrbit d c (r*j)∈Y (w+r))∧
      criticalOrbit d c (r*(k-1))∉Y (w+r)∧
      (∀i:ℕ,r*(k-1) < i → i < t → criticalOrbit d c i∉Y w)∧
      (∀s:ℕ,r < s → s < t → criticalOrbit d c s∈Y w → ∃i:ℕ,0 < i∧i < s∧criticalOrbit d c i∈Y (w+s-i))) :=by
  dsimp only
  have hr0:0 < r:=by omega
  let Y:=centralPiece hd c b R
  let v:=n+1
  let w:=v+r
  have anti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  have hSub:Y w⊆Y v:=anti (by dsimp [v,w];omega)
  have hTimes:= (actual_child_diagonal_after_cascade hd hr hc hb hR hShield hRet hFirst hk ht hBefore hExit hLater (hSub hHit)).1
  by_cases hOne:k=1
  · left
    refine ⟨hOne,?_⟩
    intro i hi hit hW
    rcases lt_trichotomy i r with h|h|h
    · exact hFirst i hi h (hSub hW)
    · exact hExit (by simpa [hOne,h] using hW)
    · exact hLater i (by simpa [hOne] using h) hit hW
  · right
    have hk1:1 < k:=by omega
    have hRetW:criticalOrbit d c r∈Y w:=by simpa using hBefore 1 hk1
    have hFirstW(i:ℕ)(hi:0 < i)(hir:i < r):criticalOrbit d c i∉Y w:=fun h=>hFirst i hi hir (hSub h)
    have hBeforeW(j:ℕ)(hj:j < k-1):criticalOrbit d c (r*j)∈Y (w+r):=by
      have he:=actual_central_cascade_prefix hd hr0 hc hb hR hShield hRet hFirst hBefore 2 (by omega) j (by omega)
      simpa only [Y,w,v,mul_two,Nat.add_assoc] using he
    have hEq:r*(k-1)+r=r*k:=by rw [←Nat.mul_succ,show (k-1).succ=k by omega]
    have hExitW:criticalOrbit d c (r*(k-1))∉Y (w+r):=by
      intro hz
      have H:=actual_critical_tableau_copy hd hc hb hR (i:=r*(k-1)) (j:=r) (m:=w) hz
      have H':criticalOrbit d c (r*(k-1)+r)∈Y w:=H.2 hRetW
      rw [hEq] at H'
      exact hExit H'
    have hNoLater(i:ℕ)(hi:r*(k-1) < i)(hit:i < t):criticalOrbit d c i∉Y w:=by
      intro hI
      rcases lt_trichotomy i (r*k) with h|h|h
      · obtain ⟨l,he⟩:=hTimes i h (hSub hI)
        have hl:l < k:=by
          by_contra! hn
          exact (not_le_of_gt h) (he ▸ Nat.mul_le_mul_left r hn)
        have hl':l≤k-1:=by omega
        exact (not_le_of_gt hi) (he ▸ Nat.mul_le_mul_left r hl')
      · exact hExit (h ▸ hI)
      · exact hLater i h hit hI
    refine ⟨hk1,hRetW,hFirstW,hBeforeW,hExitW,hNoLater,?_⟩
    intro s hrs hst hW
    have hs:s < r*k:=by
      rcases lt_trichotomy s (r*k) with h|h|h
      · exact h
      · exact False.elim (hExit (h ▸ hW))
      · exact False.elim (hLater s h hst hW)
    obtain ⟨l,he⟩:=hTimes s hs (hSub hW)
    have hl1:1 < l:=by
      by_contra! hn
      have H:=Nat.mul_le_mul_left r hn
      rw [mul_one,←he] at H
      omega
    have hlk:l < k:=by
      by_contra! hn
      exact (not_le_of_gt hs) (he ▸ Nat.mul_le_mul_left r hn)
    refine ⟨r,hr0,hrs,?_⟩
    have H:=actual_central_cascade_prefix hd hr0 hc hb hR hShield hRet hFirst hBefore l (by omega) 1 (by omega)
    have heq:w+s-r=v+r*l:=by dsimp [w];rw [he];omega
    change criticalOrbit d c r∈Y (w+s-r)
    rw [heq]
    simpa only [Y,v,mul_one] using H

/-- A genuine critical piece can be a degree-d child of at most one
central puzzle parent depth: an earlier child time for the competing
parent contradicts the exact no-critical-hit diagonal. -/
theorem actual_child_parent_depth_unique {d p q m:ℕ}{hd:2≤d}{c b:ℂ}{R:ℝ}
    (hp:p < m)(hq:q < m)
    (hP:criticalOrbit d c (m-p)∈centralPiece hd c b R p)
    (hPd:∀i:ℕ,0 < i → i < m-p → criticalOrbit d c i∉centralPiece hd c b R (m-i))
    (hQ:criticalOrbit d c (m-q)∈centralPiece hd c b R q)
    (hQd:∀i:ℕ,0 < i → i < m-q → criticalOrbit d c i∉centralPiece hd c b R (m-i)):
    p=q:=by
  rcases lt_trichotomy p q with h|h|h
  · exfalso
    apply hPd (m-q) (by omega) (by omega)
    simpa only [Nat.sub_sub_self hq.le] using hQ
  · exact h
  · exfalso
    apply hQd (m-p) (by omega) (by omega)
    simpa only [Nat.sub_sub_self hp.le] using hP

end GeneralMultibrot.ActualKLKingChildOrder
