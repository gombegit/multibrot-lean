/-
KL travel times counted in the actual first-return clock of
any fixed shallower central piece. Absolute polynomial time is
not substituted for a visit count. The common finite puzzle-cut
itinerary makes these relative clocks equal on every required
central child and allows true exponential relative growth.
-/
module
public import GeneralMultibrot.ActualKLTravelTimes

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualCommonFirstKingdomItinerary
open GeneralMultibrot.ActualKLDynastyNest GeneralMultibrot.ActualKLTravelTimes
open GeneralMultibrot.ActualPairedModifiedNest GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualKLRelativeTravelTimes
set_option maxHeartbeats 6000000
attribute [local instance] Classical.propDecidable

/-- Count the positive times through the genuine chosen return
domain. This is the induced first-return time, whenever both
initial and final marked points are in that domain. -/
noncomputable def visits (d:ℕ) (c:ℂ) (B:Set ℂ) (z:ℂ):ℕ→ℕ
  | 0=>0
  | i+1=>visits d c B z i+(if (criticalIter d c)^[i+1] z∈B then 1 else 0)

theorem visits_mono (d:ℕ) (c:ℂ) (B:Set ℂ) (z:ℂ):Monotone (visits d c B z):=by
  apply monotone_nat_of_le_succ
  intro i
  rw [visits]
  omega

theorem visits_add (d:ℕ) (c:ℂ) (B:Set ℂ) (z:ℂ) (m n:ℕ):
    visits d c B z (m+n)=visits d c B z m+visits d c B ((criticalIter d c)^[m] z) n:=by
  induction n with
  | zero => simp [visits]
  | succ n ih =>
    rw [Nat.add_succ,visits,ih,visits]
    have he:(criticalIter d c)^[m+n+1] z=(criticalIter d c)^[n+1] ((criticalIter d c)^[m] z):=by
      rw [←iterate_add_apply,show n+1+m=m+n+1 by omega]
    rw [he,Nat.add_assoc]

/-- Every point in the actual depth-e central puzzle cell follows
the same full depth-b membership itinerary as zero up to e-b. -/
theorem actual_central_piece_fixed_base_itinerary {d e l i:ℕ} (hd:2≤d)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R) (hl:l+i≤e)
    {z:ℂ} (hz:z∈centralPiece hd c b R e):
    (criticalIter d c)^[i] z∈centralPiece hd c b R l↔criticalOrbit d c i∈centralPiece hd c b R l:=by
  let f:=criticalIter d c
  let Θ:=actualLandedPhases d hd c b
  let B(n:ℕ):=puzzleRegion hd c (pulledPhases d n Θ) (R/(d:ℝ)^n)
  let U:=centralPiece hd c b R e
  have hFwd:=actual_fixed_portrait_forward hd hc.1 hb.periodic.2
  have hAnti:Antitone B:=antitone_nat_of_succ_le (actual_depth_puzzle_region_nested hd c hFwd hR)
  have hMap:MapsTo (f^[i]) U (B l):=by
    intro w hw
    have he:w∈B (l+i):=hAnti hl (connectedComponentIn_subset _ _ hw)
    change w∈puzzleRegion hd c (pulledPhases d (l+i) Θ) (R/(d:ℝ)^(l+i)) at he
    rw [←actual_depth_region_iterate_preimage hd hc.1 (A:=Θ) (fun u hu=>hu.1) R l i] at he
    exact he
  have h0:(0:ℂ)∈U:=mem_connectedComponentIn (by
    simpa only [criticalOrbit_zero] using (actual_criticalOrbit_avoids_fixed_depth_cut hd hc hb.periodic.2 hR 0 e))
  have hConn:IsPreconnected (f^[i] '' U):=
    (isPreconnected_connectedComponentIn : IsPreconnected U).image _ (return_continuous d c i).continuousOn
  have hSame:f^[i] '' U⊆connectedComponentIn (B l) (criticalOrbit d c i):=
    hConn.subset_connectedComponentIn (mem_image_of_mem _ h0) (fun w hw=>hMap.image_subset hw)
  have hSameZ:f^[i] z∈connectedComponentIn (B l) (criticalOrbit d c i):=hSame (mem_image_of_mem _ hz)
  have hCb:criticalOrbit d c i∈B l:=hMap h0
  constructor
  · intro h
    have e':centralPiece hd c b R l=connectedComponentIn (B l) (f^[i] z):=connectedComponentIn_eq h
    have e'':connectedComponentIn (B l) (criticalOrbit d c i)=connectedComponentIn (B l) (f^[i] z):=
      connectedComponentIn_eq hSameZ
    exact e'.symm ▸ (e'' ▸ mem_connectedComponentIn hCb)
  · intro h
    have e':centralPiece hd c b R l=connectedComponentIn (B l) (criticalOrbit d c i):=
      connectedComponentIn_eq h
    exact e'.symm ▸ hSameZ

theorem actual_central_piece_visit_count {d e l t:ℕ} (hd:2≤d)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R) (hl:l+t≤e)
    {z:ℂ} (hz:z∈centralPiece hd c b R e):
    visits d c (centralPiece hd c b R l) z t=visits d c (centralPiece hd c b R l) 0 t:=by
  induction t with
  | zero => simp [visits]
  | succ t ih =>
    rw [visits,visits,ih (by omega)]
    have h:=actual_central_piece_fixed_base_itinerary hd hc hb hR hl hz
    change (visits d c (centralPiece hd c b R l) 0 t+
      (if (criticalIter d c)^[t+1] z∈centralPiece hd c b R l then 1 else 0))=_
    rw [if_congr h rfl rfl]
    rfl

/-- One-step KL time inequality in an arbitrary actual fixed
base-return clock (the base is no deeper than the old W). -/
theorem actual_paired_kl_relative_time_inequalities {d n:ℕ} (hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    {T W A W' A':PrincipalState C R R'} {r k t r' k' t':ℕ}
    (h:PairedKLDynastyStep T W A r k t)
    (h':PairedKLDynastyStep A W' A' r' k' t') {l:ℕ} (hl:l≤W.1+1):
    let count:=visits d C.Ca.a (centralPiece hd C.Ca.a (C.Ca.J C.x) R l) 0
    count t≤count r'∧count r'+count t≤count t':=by
  let B:=centralPiece hd C.Ca.a (C.Ca.J C.x) R l
  let count:=visits d C.Ca.a B 0
  have hTimes:=actual_paired_kl_time_inequalities hd h h'
  have hExit:criticalOrbit d C.Ca.a (r'*k')∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (A.1+1):=h'.2.2.2.2.2.2.2.1
  have hDepth:A.1=W.1+t:=h.2.2.2.2.2.1.1
  have hNo(i:ℕ)(hi:0 < i)(hit:i<t):Disjoint
      ((criticalIter d C.Ca.a)^[i] '' centralPiece hd C.Ca.a (C.Ca.J C.x) R (A.1+1))
      (centralPiece hd C.Ca.a (C.Ca.J C.x) R (A.1+1)):=by
    rw [show A.1+1=W.1+1+t by omega]
    exact actual_child_no_earlier_self_intersection hd W.2.ha W.2.hx W.2.hR hi hit (h.2.2.2.2.2.1.2.1.2.2.2 i hi hit).1
  have hRet:criticalOrbit d C.Ca.a t'∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (A.1+1):=by
    have hWDepth:W'.1=A.1+r':=h'.2.2.2.2.1.1
    exact actual_fixed_central_piece_antitone hd A.2.ha.1 A.2.hx A.2.hR (by omega)
      h'.2.2.2.2.2.1.2.1.2.1
  have ht':r'*k'<t':=h'.2.2.1
  have hGap:t≤t'-r'*k':=by
    by_contra! hlt
    let i:=t'-r'*k'
    have hi:0 < i:=by dsimp [i];omega
    have hMem:criticalOrbit d C.Ca.a t'∈(criticalIter d C.Ca.a)^[i] '' centralPiece hd C.Ca.a (C.Ca.J C.x) R (A.1+1):=by
      refine ⟨criticalOrbit d C.Ca.a (r'*k'),hExit,?_⟩
      change (criticalIter d C.Ca.a)^[i] ((criticalIter d C.Ca.a)^[r'*k'] 0)=(criticalIter d C.Ca.a)^[t'] 0
      rw [←iterate_add_apply,show i+r'*k'=t' by dsimp [i];omega]
    exact disjoint_left.1 (hNo i hi hlt) hMem hRet
  have hClock:=visits_mono d C.Ca.a B (0:ℂ)
  have hClock' :=visits_mono d C.Ca.a B (criticalOrbit d C.Ca.a (r'*k'))
  have hEq:visits d C.Ca.a B (criticalOrbit d C.Ca.a (r'*k')) t=count t:=
    actual_central_piece_visit_count hd A.2.ha A.2.hx A.2.hR (by omega) hExit
  have h1:count t≤count r':=hClock hTimes.1
  have h2:count r'≤count (r'*k'):=hClock (Nat.le_mul_of_pos_right _ h'.2.1)
  have h3:count t≤visits d C.Ca.a B (criticalOrbit d C.Ca.a (r'*k')) (t'-r'*k'):=hEq ▸ hClock' hGap
  have hSum:count t'=count (r'*k')+visits d C.Ca.a B (criticalOrbit d C.Ca.a (r'*k')) (t'-r'*k'):=by
    simpa only [count,criticalOrbit,show r'*k'+(t'-r'*k')=t' by omega] using visits_add d C.Ca.a B (0:ℂ) (r'*k') (t'-r'*k')
  change count t≤count r'∧count r'+count t≤count t'
  exact ⟨h1,by omega⟩

end GeneralMultibrot.ActualKLRelativeTravelTimes
