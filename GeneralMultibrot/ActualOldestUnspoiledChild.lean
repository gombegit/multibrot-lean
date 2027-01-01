/-
Actual oldest unspoiled child in the KL modified principal nest.
The central cascade is genuinely nested, and its earlier multiple
returns cannot be second degree-d children.
-/
module
public import GeneralMultibrot.ActualCentralCascade

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPrimitiveTableauCensus
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.ActualPrimitiveNestCutAvoidance
open GeneralMultibrot.ActualShieldedChildBranch GeneralMultibrot.ActualPairedPrimitiveNest
open GeneralMultibrot.ActualNiceFirstReturnBranches GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualCentralCascade GeneralMultibrot.ActualFavoriteChild
namespace GeneralMultibrot.ActualOldestUnspoiledChild
set_option maxHeartbeats 6000000

/-- After the true first central-cascade exit, any next hit of Q with
no intervening P-hit is a genuine single-degree child. This covers
both AKLS favorite and KL second-child construction. -/
theorem actual_child_diagonal_after_cascade {d n r k t:ℕ} (hd:2≤d) (hr:2≤r)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R)
    (hShield:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (hRet:criticalOrbit d c r∈centralPiece hd c b R (n+1))
    (hFirst:∀i:ℕ,0 < i→i < r→criticalOrbit d c i∉centralPiece hd c b R (n+1))
    (hk:0 < k) (ht:r*k < t)
    (hBefore:∀j < k,criticalOrbit d c (r*j)∈centralPiece hd c b R (n+1+r))
    (hExit:criticalOrbit d c (r*k)∉centralPiece hd c b R (n+1+r))
    (hLater:∀i:ℕ,r*k < i→i < t→criticalOrbit d c i∉centralPiece hd c b R (n+1+r))
    (hHitQ:criticalOrbit d c t∈centralPiece hd c b R (n+1)):
    (∀i:ℕ,i < r*k→criticalOrbit d c i∈centralPiece hd c b R (n+1)→ (r ∣ i))∧
    (∀i:ℕ,0 < i→i < t→criticalOrbit d c i∉centralPiece hd c b R (n+1+t-i)):=by
  classical
  let D:=n+1
  let Q:=centralPiece hd c b R D
  let P:=centralPiece hd c b R (D+r)
  let f:=criticalIter d c
  have hr0:0 < r:=by omega
  have hAnti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  have hPQ:P⊆Q:=hAnti (by dsimp [D];omega)
  obtain ⟨L,hLV,hLU,hEq,hC,hB,hFull,hSkip,hAvoid⟩:=
    actual_primitive_central_first_return_branch hd hr0 hc hb hR hShield hRet hFirst
  have h0P:criticalOrbit d c 0∈P:=by
    rw [criticalOrbit_zero]
    exact mem_connectedComponentIn (by simpa only [criticalOrbit_zero] using
      actual_criticalOrbit_avoids_fixed_depth_cut hd hc hb.periodic.2 hR 0 (D+r))
  have h0U:(0:ℂ)∈L.U:=by rw [hLU,←criticalOrbit_zero];exact h0P
  have h0Q:(0:ℂ)∈Q:=by rw [←criticalOrbit_zero];exact hPQ h0P
  have hNice:∀j:ℕ,Disjoint (f^[j] '' frontier Q) Q:=
    actual_fixed_central_piece_nice hd hc hb hR
  have hSkipQ:∀i:ℕ,0 < i→i < r→f^[i] '' P⊆(closure Q)ᶜ:=by
    have hQL:Q=L.V:=hLV.symm
    have hComp:P=connectedComponentIn (f^[r] ⁻¹' Q) 0:=by
      rw [hQL,←hEq, hLU]
    rw [hComp]
    exact (actual_nice_first_return_component hd hr0 c (hQL.symm ▸ L.Vopen)
      (hQL.symm ▸ hB) hNice h0Q hRet hFirst).2
  have hMap:MapsTo (f^[r]) P Q:=by simpa only [hLU,hLV] using L.maps
  have hMultipleBefore(i:ℕ)(hi:i < r*k)(hDiv:r ∣ i):criticalOrbit d c i∈P:=by
    obtain ⟨l,he⟩:=hDiv
    have hl:l < k:=by
      by_contra! h
      have hh:=Nat.mul_le_mul_left r h
      omega
    exact he ▸ hBefore l hl
  have hQTimeMultiple(i:ℕ)(hi:i < r*k)(hIn:criticalOrbit d c i∈Q):r ∣ i:=by
    let j:=i/r
    let l:=i%r
    have hDecomp:l+r*j=i:=Nat.mod_add_div i r
    have hj:j < k:=by
      by_contra! h
      have hh:=Nat.mul_le_mul_left r h
      omega
    have hl:l < r:=Nat.mod_lt _ hr0
    by_contra hN
    have hl0:0 < l:=Nat.pos_of_ne_zero (fun he=>hN (Nat.dvd_of_mod_eq_zero he))
    have hz:criticalOrbit d c (r*j)∈P:=hBefore j hj
    have hOut:((f^[l]) (criticalOrbit d c (r*j)))∈(closure Q)ᶜ:=
      hSkipQ l hl0 hl ⟨_,hz,rfl⟩
    have he:((f^[l]) (criticalOrbit d c (r*j)))=criticalOrbit d c i:=by
      change f^[l] (f^[r*j] 0)=f^[i] 0
      rw [←iterate_add_apply,hDecomp]
    exact hOut (he.symm ▸ subset_closure hIn)
  refine ⟨hQTimeMultiple,?_⟩
  intro i hi hit hIn
  have hItQ:criticalOrbit d c i∈Q:=hAnti (show D≤D+t-i by dsimp [D];omega) hIn
  rcases le_or_gt (r*k) i with hAfter|hPrior
  · by_cases hrGap:r≤t-i
    · have hP:criticalOrbit d c i∈P:=hAnti (show D+r≤D+t-i by dsimp [D];omega) hIn
      rcases hAfter.eq_or_lt with he|hl
      · exact hExit (he.symm ▸ hP)
      · exact hLater i hl hit hP
    · let j:=t-i
      have hJ:0 < j:=by dsimp [j];omega
      have hjr:j < r:=by dsimp [j];omega
      have hCopy:criticalOrbit d c (i+j)∈Q↔criticalOrbit d c j∈Q:=
        actual_critical_tableau_copy hd hc hb hR (m:=D) (j:=j) (i:=i)
          (by simpa only [show D+j=D+t-i by dsimp [j,D];omega] using hIn)
      apply hFirst j hJ hjr
      apply hCopy.1
      rw [show i+j=t by dsimp [j];omega]
      exact hHitQ
  · have hDiv:r ∣ i:=hQTimeMultiple i hPrior hItQ
    by_cases hrGap:r≤t-r*k
    · let j:=r*k-i
      have hj:j < r*k:=by dsimp [j];omega
      have hjDiv:r∣j:=Nat.dvd_sub (dvd_mul_right r k) hDiv
      have hJP:criticalOrbit d c j∈P:=hMultipleBefore j hj hjDiv
      have hDepth:D+r+j≤D+t-i:=by dsimp [j,D];omega
      have he:=actual_critical_tableau_copy hd hc hb hR (m:=D+r) (j:=j) (i:=i) (hAnti hDepth hIn)
      have e:=he.2 hJP
      rw [show i+j=r*k by dsimp [j];omega] at e
      exact hExit e
    · let j:=t-i
      have hiBound : r ≤ i := Nat.le_of_dvd hi hDiv
      have hJ:j < r*k:=by dsimp [j];omega
      have hCopy:criticalOrbit d c (i+j)∈Q↔criticalOrbit d c j∈Q:=
        actual_critical_tableau_copy hd hc hb hR (m:=D) (j:=j) (i:=i)
          (by simpa only [show D+j=D+t-i by dsimp [j,D];omega] using hIn)
      have hJQ:criticalOrbit d c j∈Q:=hCopy.1 (by rw [show i+j=t by dsimp [j];omega];exact hHitQ)
      have hDivJ:r∣j:=hQTimeMultiple j hJ hJQ
      have hDivT:r∣t:=by rw [←show i+j=t by dsimp [j];omega];exact Nat.dvd_add hDiv hDivJ
      have hDivD:r∣t-r*k:=Nat.dvd_sub hDivT (dvd_mul_right r k)
      have hLe:=Nat.le_of_dvd (show 0 < t-r*k by omega) hDivD
      omega


/-- Actual oldest unspoiled child. A noncentral first child is itself
unspoiled; after a spoiled first return the next such child is the
second true degree-d child, and its time is fixed by the first full
return to Q after the first central-cascade exit. -/
theorem actual_oldest_unspoiled_child_time {d n r:ℕ} (hd:2≤d) (hr:2≤r)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R)
    (hShield:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (hRet:criticalOrbit d c r∈centralPiece hd c b R (n+1))
    (hFirst:∀i:ℕ,0 < i→i < r→criticalOrbit d c i∉centralPiece hd c b R (n+1))
    (hRec:∀m:ℕ,∃j:ℕ,0 < j∧criticalOrbit d c j∈centralPiece hd c b R m)
    (hNP:∀j:ℕ,0 < j→∃m:ℕ,criticalOrbit d c j∉centralPiece hd c b R m):
    ∃t:ℕ,r≤t∧criticalOrbit d c t∈centralPiece hd c b R (n+1)∧
      (∀i:ℕ,0 < i→i < t→criticalOrbit d c i∉centralPiece hd c b R (n+1+t-i))∧
      ((t=r∧criticalOrbit d c r∉centralPiece hd c b R (n+1+r))∨
        (r < t∧criticalOrbit d c r∈centralPiece hd c b R (n+1+r)∧
          ∀s:ℕ,r < s→s < t→criticalOrbit d c s∈centralPiece hd c b R (n+1)→
          ∃i:ℕ,0 < i∧i < s∧criticalOrbit d c i∈centralPiece hd c b R (n+1+s-i))):=by
  classical
  let D:=n+1
  let Q:=centralPiece hd c b R D
  let P:=centralPiece hd c b R (D+r)
  have hAnti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  have hPQ:P⊆Q:=hAnti (by dsimp [D];omega)
  have hr0:0 < r:=by omega
  by_cases hSpoiled:criticalOrbit d c r∈P
  · obtain ⟨k,t0,hk,ht0,hBefore,hExitQ,hExit,hLater0,hHit0,hDiag0⟩:=
      actual_favorite_child_time hd hr hc hb hR hShield hRet hFirst hRec hNP
    obtain ⟨v,hv,hV⟩:=actual_tableau_arbitrarily_late_returns hd hc hb hR hRec hNP (r*k) D
    let ex:Prop:=∃t:ℕ,r*k < t∧criticalOrbit d c t∈Q
    have hEx:ex:=⟨v,hv,hV⟩
    let t:=Nat.find hEx
    have ht:r*k < t:=(Nat.find_spec hEx).1
    have hHit:criticalOrbit d c t∈Q:=(Nat.find_spec hEx).2
    have hLater(i:ℕ)(hi:r*k < i)(hit:i < t):criticalOrbit d c i∉Q:=fun e=>
      (not_le_of_gt hit) (Nat.find_min' hEx ⟨hi,e⟩)
    have hT:r < t:=lt_of_le_of_lt (Nat.le_mul_of_pos_right r hk) ht
    obtain ⟨hTimeMult,hDiag⟩:=actual_child_diagonal_after_cascade hd hr hc hb hR hShield hRet hFirst
      hk ht hBefore hExit (fun i hi hit e=>hLater i hi hit (hPQ e)) hHit
    refine ⟨t,hT.le,hHit,hDiag,Or.inr ⟨hT,hSpoiled,?_⟩⟩
    intro s hrs hst hS
    have hs:s≤r*k:=by
      by_contra! h
      exact hLater s h hst hS
    have hDiv:r ∣ s:=by
      rcases hs.eq_or_lt with he|h
      · exact he.symm ▸ dvd_mul_right r k
      · exact hTimeMult s h hS
    obtain ⟨l,he⟩:=hDiv
    have hl:1 < l:=by
      by_contra! h
      have hM:=Nat.mul_le_mul_left r (show l≤1 by omega)
      simp only [mul_one] at hM
      omega
    have hlk:l≤k:=by
      by_contra! h
      have e:=Nat.mul_lt_mul_of_pos_left h hr0
      omega
    refine ⟨r,hr0,hrs,?_⟩
    have hCascade:=actual_central_cascade_prefix hd hr0 hc hb hR hShield hRet hFirst hBefore
      (l-1) (by omega) 1 (by omega)
    have heq:D+s-r=D+r*(l-1):=by
      rw [he]
      have hl0:0 < l:=by omega
      have e:r*(l-1)+r=r*l:=by rw [←Nat.mul_succ,show (l-1).succ=l by omega]
      omega
    rw [show n+1+s-r=D+r*(l-1) from heq]
    simpa only [mul_one] using hCascade
  · refine ⟨r,le_rfl,hRet,?_,Or.inl ⟨rfl,hSpoiled⟩⟩
    intro i hi hir h
    exact hFirst i hi hir (hAnti (by omega:n+1≤n+1+r-i) h)

end GeneralMultibrot.ActualOldestUnspoiledChild
