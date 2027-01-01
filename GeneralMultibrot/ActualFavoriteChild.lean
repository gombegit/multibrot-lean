/-
Actual degree-d favorite child of a shielded critical puzzle piece.
Use the full recurrent, nonperiodic true critical tableau and the
genuine first return. The first exit from the central first child
followed by its next hit gives a good degree-d child; earlier
central passages cannot contribute intervening critical sheets.
-/
module
public import GeneralMultibrot.ActualShieldedChildBranch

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
namespace GeneralMultibrot.ActualFavoriteChild
set_option maxHeartbeats 6000000

/-- Recurrent full nonperiodic tableau returns to each actual central
piece at arbitrarily late times, not just once. -/
theorem actual_tableau_arbitrarily_late_returns {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1) {R:ℝ} (hR:0 < R)
    (hRec:∀m:ℕ,∃j:ℕ,0 < j∧criticalOrbit d c j∈centralPiece hd c b R m)
    (hNP:∀j:ℕ,0 < j→∃m:ℕ,criticalOrbit d c j∉centralPiece hd c b R m)
    (B m:ℕ):∃j:ℕ,B < j∧criticalOrbit d c j∈centralPiece hd c b R m:=by
  have hAnti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  have hF(i:ℕ)(hi:i∈{i:ℕ|i≤B}):∀ᶠ m in atTop,0 < i→criticalOrbit d c i∉centralPiece hd c b R m:=by
    by_cases h0:0 < i
    · obtain ⟨M,hM⟩:=hNP i h0
      filter_upwards [eventually_ge_atTop M] with z hz hpos
      exact fun e=>hM (hAnti hz e)
    · exact Eventually.of_forall (fun _ h=>False.elim (h0 h))
  obtain ⟨M,hM,hMm⟩:=((eventually_all_finite (finite_le_nat B)).2 hF).and (eventually_ge_atTop m) |>.exists
  obtain ⟨j,hj,hjM⟩:=hRec M
  exact ⟨j,not_le.1 (fun h=>hM j h hj hjM),hAnti hMm hjM⟩

/-- Exact single-degree favorite-child time, directly from genuine
central first return and actual complete tableau. -/
theorem actual_favorite_child_time {d n r:ℕ} (hd:2≤d) (hr:2≤r)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R)
    (hShield:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (hRet:criticalOrbit d c r∈centralPiece hd c b R (n+1))
    (hFirst:∀i:ℕ,0 < i→i < r→criticalOrbit d c i∉centralPiece hd c b R (n+1))
    (hRec:∀m:ℕ,∃j:ℕ,0 < j∧criticalOrbit d c j∈centralPiece hd c b R m)
    (hNP:∀j:ℕ,0 < j→∃m:ℕ,criticalOrbit d c j∉centralPiece hd c b R m):
    ∃k t:ℕ,0 < k∧r*k < t∧
      (∀j < k,criticalOrbit d c (r*j)∈centralPiece hd c b R (n+1+r))∧
      criticalOrbit d c (r*k)∈centralPiece hd c b R (n+1)∧
      criticalOrbit d c (r*k)∉centralPiece hd c b R (n+1+r)∧
      (∀i:ℕ,r*k < i→i < t→criticalOrbit d c i∉centralPiece hd c b R (n+1+r))∧
      criticalOrbit d c t∈centralPiece hd c b R (n+1+r)∧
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
  have hx:∃j:ℕ,criticalOrbit d c (r*j)∉P:=by
    by_contra! hn
    have hL0:(0:ℂ)∈littleFill L:=by
      change ∀j:ℕ,(f^[r])^[j] 0∈L.U
      intro j
      rw [←iterate_mul,hLU]
      exact hn j
    have hPrim:=actual_primitive_first_return_little_phases_disjoint hd hr0 L hEq hB h0U
      (by simpa only [hLV] using hNice) (fun i hi hir=>by rw [hLV];exact hFirst i hi hir)
    have hPer:= (actual_trapped_primitive_full_tableau hd hr hc hb L hEq hB hFull hSkip hL0 hPrim hR).2 1
    obtain ⟨m,hm⟩:=hNP r hr0
    exact hm (by simpa only [mul_one] using hPer m)
  let k:=Nat.find hx
  have hExit:criticalOrbit d c (r*k)∉P:=Nat.find_spec hx
  have hk:0 < k:=by
    by_contra! h
    have he:k=0:=by omega
    rw [he,mul_zero] at hExit
    exact hExit h0P
  have hBefore(j:ℕ)(hj:j < k):criticalOrbit d c (r*j)∈P:=not_not.1 (Nat.find_min hx hj)
  have hExitQ:criticalOrbit d c (r*k)∈Q:=by
    have he:=hBefore (k-1) (by omega)
    have e:=hMap he
    have heq:r+r*(k-1)=r*k:=by
      rw [Nat.add_comm,←Nat.mul_succ,show (k-1).succ=k by omega]
    change f^[r] (f^[r*(k-1)] 0)∈Q at e
    rw [←iterate_add_apply,heq] at e
    exact e
  obtain ⟨t0,ht0,hHit0⟩:=actual_tableau_arbitrarily_late_returns hd hc hb hR hRec hNP (r*k) (D+r)
  let extHit:Prop:=∃t:ℕ,r*k < t∧criticalOrbit d c t∈P
  have hEx:extHit:=⟨t0,ht0,hHit0⟩
  let t:=Nat.find hEx
  have ht:r*k < t:=(Nat.find_spec hEx).1
  have hHit:criticalOrbit d c t∈P:=(Nat.find_spec hEx).2
  have hLater(i:ℕ)(hi:r*k < i)(hit:i < t):criticalOrbit d c i∉P:=fun e=>
    (not_le_of_gt hit) (Nat.find_min' hEx ⟨hi,e⟩)
  have hMultipleBefore(i:ℕ)(hi:i < r*k)(hDiv:r∣i):criticalOrbit d c i∈P:=by
    obtain ⟨l,he⟩:=hDiv
    have hl:l < k:=by
      by_contra! h
      have hh:=Nat.mul_le_mul_left r h
      omega
    exact he ▸ hBefore l hl
  have hQTimeMultiple(i:ℕ)(hi:i < r*k)(hIn:criticalOrbit d c i∈Q):r∣i:=by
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
  refine ⟨k,t,hk,ht,hBefore,hExitQ,hExit,hLater,hHit,?_⟩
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
      exact hPQ hHit
  · have hDiv:r∣i:=hQTimeMultiple i hPrior hItQ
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
      have hJQ:criticalOrbit d c j∈Q:=hCopy.1 (by rw [show i+j=t by dsimp [j];omega];exact hPQ hHit)
      have hDivJ:r∣j:=hQTimeMultiple j hJ hJQ
      have hDivT:r∣t:=by rw [←show i+j=t by dsimp [j];omega];exact Nat.dvd_add hDiv hDivJ
      have hDivD:r∣t-r*k:=Nat.dvd_sub hDivT (dvd_mul_right r k)
      have hLe:=Nat.le_of_dvd (show 0 < t-r*k by omega) hDivD
      omega

end GeneralMultibrot.ActualFavoriteChild
