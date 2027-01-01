/-
True synchronized KL modified principal nests: W^i is the first
child of V^i and V^(i+1) its oldest unspoiled child. Actual model
tableaux and strict finite graph shields are used throughout; there
is no a priori modulus assumption.
-/
module
public import GeneralMultibrot.ActualOldestUnspoiledChild

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualPrimitiveNestCutAvoidance GeneralMultibrot.ActualShieldedChildBranch
open GeneralMultibrot.ActualPairedPrimitiveNest GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualOldestUnspoiledChild GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualPairedModifiedNest
set_option maxHeartbeats 5000000

def SharedChildTime {d n:ℕ} {hd:2≤d} {a b:ℂ} {S:StrongPairedReturn d hd a b n}
    {C:SharedRelativeCharts S} {R R':ℝ} (T:PrincipalState C R R') (t:ℕ):Prop :=
  0 < t∧
  criticalOrbit d C.Ca.a t∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1)∧
  criticalOrbit d C.Cb.a t∈centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+1)∧
  (∀i:ℕ,0 < i→i < t→criticalOrbit d C.Ca.a i∉centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1+t-i)∧
    criticalOrbit d C.Cb.a i∉centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+1+t-i))

def SharedOldestUnspoiled {d n:ℕ} {hd:2≤d} {a b:ℂ} {S:StrongPairedReturn d hd a b n}
    {C:SharedRelativeCharts S} {R R':ℝ} (T:PrincipalState C R R') (r t:ℕ):Prop :=
  2≤r∧SharedMinimalReturn T r∧SharedChildTime T t∧
  ((t=r∧criticalOrbit d C.Ca.a r∉centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1+r)∧
    criticalOrbit d C.Cb.a r∉centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+1+r))∨
    (r < t∧criticalOrbit d C.Ca.a r∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1+r)∧
      criticalOrbit d C.Cb.a r∈centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+1+r)∧
      ∀s:ℕ,r < s→s < t→¬SharedChildTime T s))

def SharedActualCentralBranch {d n:ℕ} {hd:2≤d} {a b:ℂ} {S:StrongPairedReturn d hd a b n}
    {C:SharedRelativeCharts S} {R R':ℝ} (T T':PrincipalState C R R') (t:ℕ):Prop :=
  T'.1=T.1+t∧SharedChildTime T t∧
  ∃La:LittleReturn d C.Ca.a t,∃Lb:LittleReturn d C.Cb.a t,
    La.V=centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1)∧Lb.V=centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+1)∧
    La.U=centralPiece hd C.Ca.a (C.Ca.J C.x) R (T'.1+1)∧Lb.U=centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T'.1+1)∧
    La.U=connectedComponentIn (((criticalIter d C.Ca.a)^[t]) ⁻¹' La.V) 0∧
    Lb.U=connectedComponentIn (((criticalIter d C.Cb.a)^[t]) ⁻¹' Lb.V) 0∧
    ((criticalIter d C.Ca.a)^[t] '' La.U=La.V)∧((criticalIter d C.Cb.a)^[t] '' Lb.U=Lb.V)∧
    (∀D:Set ℂ,IsCompact D→D⊆La.V→IsCompact (La.U∩((criticalIter d C.Ca.a)^[t]) ⁻¹' D))∧
    (∀D:Set ℂ,IsCompact D→D⊆Lb.V→IsCompact (Lb.U∩((criticalIter d C.Cb.a)^[t]) ⁻¹' D))∧
    (∀w∈La.V,w≠criticalOrbit d C.Ca.a t→Nat.card {z:ℂ//z∈La.U∧(criticalIter d C.Ca.a)^[t] z=w}=d)∧
    (∀w∈Lb.V,w≠criticalOrbit d C.Cb.a t→Nat.card {z:ℂ//z∈Lb.U∧(criticalIter d C.Cb.a)^[t] z=w}=d)

theorem actual_shared_child_time_of_left {d n:ℕ} {hd:2≤d} {a b:ℂ} {S:StrongPairedReturn d hd a b n}
    {C:SharedRelativeCharts S} {R R':ℝ} (T:PrincipalState C R R') {t:ℕ} (ht:0<t)
    (hRet:criticalOrbit d C.Ca.a t∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1))
    (hDiag:∀i:ℕ,0 < i→i < t→criticalOrbit d C.Ca.a i∉centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1+t-i)):
    SharedChildTime T t:=by
  have hTab(m j:ℕ):
      criticalOrbit d C.Ca.a j∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m↔
      criticalOrbit d C.Cb.a j∈centralPiece hd C.Cb.a (C.Cb.J C.y) R' m:=by
    simpa only [centralPiece,criticalOrbit_zero] using T.2.tableau m 0 j
  exact ⟨ht,hRet,(hTab (T.1+1) t).1 hRet,fun i hi hit=>⟨hDiag i hi hit,fun h=>hDiag i hi hit ((hTab _ i).2 h)⟩⟩

theorem actual_shared_child_branch {d n:ℕ} (hd:2≤d) {a b:ℂ} {S:StrongPairedReturn d hd a b n}
    {C:SharedRelativeCharts S} {R R':ℝ} (T:PrincipalState C R R') {t:ℕ}
    (hChild:SharedChildTime T t):
    ∃T':PrincipalState C R R',SharedActualCentralBranch T T' t:=by
  obtain ⟨La,hVA,hUA,hCompA,_,_,_,_,hAvoidA,hImgA,hPropA,hDegA⟩:=
    actual_shielded_central_child_branch hd hChild.1 T.2.ha T.2.hx T.2.hR T.2.avoidA hChild.2.1
      (fun i hi hit=>(hChild.2.2.2 i hi hit).1)
  obtain ⟨Lb,hVB,hUB,hCompB,_,_,_,_,hAvoidB,hImgB,hPropB,hDegB⟩:=
    actual_shielded_central_child_branch hd hChild.1 T.2.hb T.2.hy T.2.hS T.2.avoidB hChild.2.2.1
      (fun i hi hit=>(hChild.2.2.2 i hi hit).2)
  have hNextA:La.U=centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+t+1):=by rw [hUA,show T.1+1+t=T.1+t+1 by omega]
  have hNextB:Lb.U=centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+t+1):=by rw [hUB,show T.1+1+t=T.1+t+1 by omega]
  let T':PrincipalState C R R':=⟨T.1+t,⟨T.2.ha,T.2.hb,T.2.hx,T.2.hy,T.2.hR,T.2.hS,T.2.tableau,hNextA ▸ hAvoidA,hNextB ▸ hAvoidB⟩⟩
  exact ⟨T',rfl,hChild,La,Lb,hVA,hVB,hNextA,hNextB,hCompA,hCompB,hImgA,hImgB,hPropA,hPropB,hDegA,hDegB⟩

theorem actual_shared_first_child {d n:ℕ} (hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    (T:PrincipalState C R R')
    (hRec:∀m:ℕ,∃j:ℕ,0 < j∧criticalOrbit d C.Ca.a j∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m):
    ∃r:ℕ,2≤r∧SharedMinimalReturn T r∧SharedChildTime T r:=by
  classical
  have hTab(m j:ℕ):
      criticalOrbit d C.Ca.a j∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m↔
      criticalOrbit d C.Cb.a j∈centralPiece hd C.Cb.a (C.Cb.J C.y) R' m:=by
    simpa only [centralPiece,criticalOrbit_zero] using T.2.tableau m 0 j
  let hEx:=hRec (T.1+1)
  let r:=Nat.find hEx
  have hr0:0 < r:=(Nat.find_spec hEx).1
  have hRA:criticalOrbit d C.Ca.a r∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1):=(Nat.find_spec hEx).2
  have hr:2≤r:=by
    by_contra! h
    have he:r=1:=by omega
    rw [he] at hRA
    exact actual_critical_value_outside_all_central_pieces hd C.Ca.ha C.hxMod C.hDivA T.2.hR _ hRA
  have hRB:=(hTab (T.1+1) r).1 hRA
  have hFA(i:ℕ)(hi:0 < i)(hir:i < r):criticalOrbit d C.Ca.a i∉centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1):=
    fun h=>(not_le_of_gt hir) (Nat.find_min' hEx ⟨hi,h⟩)
  have hFB(i:ℕ)(hi:0 < i)(hir:i < r):criticalOrbit d C.Cb.a i∉centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+1):=
    fun h=>hFA i hi hir ((hTab (T.1+1) i).2 h)
  exact ⟨r,hr,⟨hRA,hRB,fun i hi hir=>⟨hFA i hi hir,hFB i hi hir⟩⟩,
    actual_shared_child_time_of_left T hr0 hRA (fun i hi hir h=>hFA i hi hir
      (actual_fixed_central_piece_antitone hd C.Ca.ha.1 C.hxMod T.2.hR (by omega) h))⟩

theorem actual_shared_oldest_unspoiled_child {d n:ℕ} (hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    (T:PrincipalState C R R')
    (hRec:∀m:ℕ,∃j:ℕ,0 < j∧criticalOrbit d C.Ca.a j∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m)
    (hNP:∀j:ℕ,0 < j→∃m:ℕ,criticalOrbit d C.Ca.a j∉centralPiece hd C.Ca.a (C.Ca.J C.x) R m):
    ∃r t:ℕ,SharedOldestUnspoiled T r t:=by
  obtain ⟨r,hr,hMin,hChild⟩:=actual_shared_first_child hd T hRec
  obtain ⟨t,hrt,hHit,hDiag,hCases⟩:=actual_oldest_unspoiled_child_time hd hr T.2.ha T.2.hx T.2.hR T.2.avoidA
    hMin.1 (fun i hi hir=>(hMin.2.2 i hi hir).1) hRec hNP
  have hTab(m j:ℕ):
      criticalOrbit d C.Ca.a j∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m↔
      criticalOrbit d C.Cb.a j∈centralPiece hd C.Cb.a (C.Cb.J C.y) R' m:=by
    simpa only [centralPiece,criticalOrbit_zero] using T.2.tableau m 0 j
  refine ⟨r,t,hr,hMin,actual_shared_child_time_of_left T (by omega) hHit hDiag,?_⟩
  rcases hCases with ⟨he,hOut⟩|⟨hlt,hIn,hOld⟩
  · exact Or.inl ⟨he,hOut,fun h=>hOut ((hTab _ r).2 h)⟩
  · refine Or.inr ⟨hlt,hIn,(hTab _ r).1 hIn,?_⟩
    intro s hrs hst h
    obtain ⟨i,hi,his,hIn⟩:=hOld s hrs hst h.2.1
    exact (h.2.2.2 i hi his).1 hIn

def PairedModifiedStep {d n:ℕ} {hd:2≤d} {a b:ℂ} {S:StrongPairedReturn d hd a b n}
    {C:SharedRelativeCharts S} {R R':ℝ} (T T':PrincipalState C R R'):Prop :=
  ∃W:PrincipalState C R R',∃r s t:ℕ,
    2≤r∧SharedMinimalReturn T r∧SharedActualCentralBranch T W r∧
    SharedOldestUnspoiled W s t∧SharedActualCentralBranch W T' t

theorem actual_paired_modified_step {d n:ℕ} (hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    (T:PrincipalState C R R')
    (hRec:∀m:ℕ,∃j:ℕ,0 < j∧criticalOrbit d C.Ca.a j∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m)
    (hNP:∀j:ℕ,0 < j→∃m:ℕ,criticalOrbit d C.Ca.a j∉centralPiece hd C.Ca.a (C.Ca.J C.x) R m):
    ∃T':PrincipalState C R R',PairedModifiedStep T T':=by
  obtain ⟨r,hr,hMin,hChild⟩:=actual_shared_first_child hd T hRec
  obtain ⟨W,hW⟩:=actual_shared_child_branch hd T hChild
  obtain ⟨s,t,hOld⟩:=actual_shared_oldest_unspoiled_child hd W hRec hNP
  obtain ⟨T',hT'⟩:=actual_shared_child_branch hd W hOld.2.2.1
  exact ⟨T',W,r,s,t,hr,hMin,hW,hOld,hT'⟩

/-- Actual all-level KL modified nests, with the same true return
times and first/second-child choices in both fixed marked charts. -/
theorem actual_infinite_paired_modified_nest {d n:ℕ} (hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    (T:PrincipalState C R R')
    (hRec:∀m:ℕ,∃j:ℕ,0 < j∧criticalOrbit d C.Ca.a j∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m)
    (hNP:∀j:ℕ,0 < j→∃m:ℕ,criticalOrbit d C.Ca.a j∉centralPiece hd C.Ca.a (C.Ca.J C.x) R m):
    ∃V:ℕ→PrincipalState C R R',V 0=T∧∀i:ℕ,PairedModifiedStep (V i) (V (i+1)):=by
  classical
  let next(U:PrincipalState C R R'):=Classical.choose (actual_paired_modified_step hd U hRec hNP)
  let V:ℕ→PrincipalState C R R':=fun i=>next^[i] T
  refine ⟨V,rfl,fun i=>?_⟩
  simpa only [V,iterate_succ_apply',next] using Classical.choose_spec (actual_paired_modified_step hd (V i) hRec hNP)

end GeneralMultibrot.ActualPairedModifiedNest
