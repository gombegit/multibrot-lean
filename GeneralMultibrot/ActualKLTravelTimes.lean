/-
Degree-free combinatorial growth of the true KL travel times,
derived from actual central child diagonal cut avoidance. No
assumed abstract return time or analytic a priori bound.
-/
module
public import GeneralMultibrot.ActualKLDynastyNest

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualKLDynastyNest GeneralMultibrot.ActualPairedModifiedNest
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualCommonFirstKingdomItinerary GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualKLTravelTimes
set_option maxHeartbeats 5000000

/-- A true single-degree child cannot intersect itself at any
positive earlier iterate. This is actual full-cell separation,
not merely absence of a critical point at a marked time. -/
theorem actual_child_no_earlier_self_intersection {d m t i:ℕ} (hd:2≤d)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R) (hi:0 < i) (hit:i<t)
    (hDiag:criticalOrbit d c i∉centralPiece hd c b R (m+t-i)):
    Disjoint ((criticalIter d c)^[i] '' centralPiece hd c b R (m+t)) (centralPiece hd c b R (m+t)):=by
  let f:=criticalIter d c
  let Θ:=actualLandedPhases d hd c b
  let D:=m+t-i
  let B:=puzzleRegion hd c (pulledPhases d D Θ) (R/(d:ℝ)^D)
  let Y:=connectedComponentIn B (criticalOrbit d c i)
  have hIn:criticalOrbit d c i∈B:=actual_criticalOrbit_avoids_fixed_depth_cut hd hc hb.periodic.2 hR i D
  have hComp:=actual_depth_component_iterate_preimage hd hc.1 (A:=Θ) (fun u hu=>hu.1) R D i (z:=0) hIn
  have he:D+i=m+t:=by dsimp [D];omega
  have hEq:centralPiece hd c b R (m+t)=connectedComponentIn (f^[i] ⁻¹' Y) 0:=by
    simpa only [B,Y,centralPiece,criticalOrbit,he] using hComp.symm
  have hMap:MapsTo (f^[i]) (centralPiece hd c b R (m+t)) Y:=by
    rw [hEq]
    exact connectedComponentIn_subset _ _
  have hSub:centralPiece hd c b R (m+t)⊆centralPiece hd c b R D:=
    actual_fixed_central_piece_antitone hd hc.1 hb hR (by dsimp [D];omega)
  apply disjoint_left.2
  rintro z ⟨x,hx,rfl⟩ hz
  have hzY:f^[i] x∈Y:=hMap hx
  have hzC:f^[i] x∈centralPiece hd c b R D:=hSub hz
  have hY:Y=connectedComponentIn B (f^[i] x):=connectedComponentIn_eq hzY
  have hC:centralPiece hd c b R D=connectedComponentIn B (f^[i] x):=connectedComponentIn_eq hzC
  exact hDiag (hC.symm ▸ (hY ▸ mem_connectedComponentIn hIn))

theorem actual_paired_kl_time_inequalities {d n:ℕ} (hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    {T W A W' A':PrincipalState C R R'} {r k t r' k' t':ℕ}
    (h:PairedKLDynastyStep T W A r k t)
    (h':PairedKLDynastyStep A W' A' r' k' t'):
    t≤r'∧r'+t≤t':=by
  have hB:=h.2.2.2.2.2.1
  let V:=centralPiece hd C.Ca.a (C.Ca.J C.x) R (A.1+1)
  have hD:A.1=W.1+t:=hB.1
  have hNo(i:ℕ)(hi:0 < i)(hit:i<t):Disjoint ((criticalIter d C.Ca.a)^[i] '' V) V:=by
    have he:A.1+1=W.1+1+t:=by omega
    change Disjoint ((criticalIter d C.Ca.a)^[i] '' centralPiece hd C.Ca.a (C.Ca.J C.x) R (A.1+1))
      (centralPiece hd C.Ca.a (C.Ca.J C.x) R (A.1+1))
    rw [he]
    exact actual_child_no_earlier_self_intersection hd W.2.ha W.2.hx W.2.hR hi hit (hB.2.1.2.2.2 i hi hit).1
  have h0:(0:ℂ)∈V:=by
    exact mem_connectedComponentIn (by simpa only [criticalOrbit_zero] using
      actual_criticalOrbit_avoids_fixed_depth_cut hd A.2.ha A.2.hx.periodic.2 A.2.hR 0 (A.1+1))
  have hr':t≤r':=by
    by_contra! hlt
    exact disjoint_left.1 (hNo r' (by have:=h'.1;omega) hlt) ⟨0,h0,rfl⟩ h'.2.2.2.1.1
  have hExit:criticalOrbit d C.Ca.a (r'*k')∈V:=h'.2.2.2.2.2.2.2.1
  have hRet:criticalOrbit d C.Ca.a t'∈V:=by
    have hDepth:W'.1=A.1+r':=h'.2.2.2.2.1.1
    exact actual_fixed_central_piece_antitone hd A.2.ha.1 A.2.hx A.2.hR (by omega)
      h'.2.2.2.2.2.1.2.1.2.1
  have ht':r'*k'<t':=h'.2.2.1
  have hGap:t≤t'-r'*k':=by
    by_contra! hlt
    let i:=t'-r'*k'
    have hi:0 < i:=by dsimp [i];omega
    have hMem:criticalOrbit d C.Ca.a t'∈(criticalIter d C.Ca.a)^[i] '' V:=by
      refine ⟨criticalOrbit d C.Ca.a (r'*k'),hExit,?_⟩
      change (criticalIter d C.Ca.a)^[i] ((criticalIter d C.Ca.a)^[r'*k'] 0)=(criticalIter d C.Ca.a)^[t'] 0
      rw [←iterate_add_apply,show i+r'*k'=t' by dsimp [i];omega]
    exact disjoint_left.1 (hNo i hi hlt) hMem hRet
  have hKr:0 < k':=h'.2.1
  have hm:r'≤r'*k':=Nat.le_mul_of_pos_right _ hKr
  omega

theorem actual_kl_travel_time_growth {d n:ℕ} (hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    {V W:ℕ→PrincipalState C R R'} {r k t:ℕ→ℕ}
    (h:∀i:ℕ,PairedKLDynastyStep (V i) (W i) (V (i+1)) (r i) (k i) (t i)):
    ∃s:ℕ→ℕ,s 0=r 0∧(∀i:ℕ,s (i+1)=r (i+1)+t i)∧
      (∀i:ℕ,s i≤t i)∧(∀i:ℕ,t i≤r (i+1))∧
      (∀i:ℕ,2*s i≤s (i+1))∧(∀i:ℕ,2^(i+1)≤s i):=by
  let s:ℕ→ℕ:=fun i=>match i with | 0=>r 0 | i+1=>r (i+1)+t i
  have hT(i:ℕ):t i≤r (i+1)∧r (i+1)+t i≤t (i+1):=
    actual_paired_kl_time_inequalities hd (h i) (h (i+1))
  have hS(i:ℕ):s i≤t i:=by
    cases i with
    | zero =>
      have hK:= (h 0).2.1
      have hP:= (h 0).2.2.1
      have hh:=Nat.le_mul_of_pos_right (r 0) hK
      dsimp [s]
      omega
    | succ j => exact (hT j).2
  have hGrow(i:ℕ):2*s i≤s (i+1):=by
    have h1:=hS i
    have h2: t i≤r (i+1):=(hT i).1
    change 2*s i≤r (i+1)+t i
    omega
  refine ⟨s,rfl,fun _=>rfl,hS,fun i=>(hT i).1,hGrow,?_⟩
  intro i
  induction i with
  | zero => simpa [s] using (h 0).1
  | succ i IH =>
    rw [show i+1+1=(i+1)+1 by omega,pow_succ]
    have h2:=hGrow i
    omega

end GeneralMultibrot.ActualKLTravelTimes
