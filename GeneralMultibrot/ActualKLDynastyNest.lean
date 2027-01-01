/-
Literal Kahn--Lyubich §2.2 dynasty of kings, distinguished from the
AKLS §2 oldest-unspoiled-child modified nest convention. At a
true critical piece V, W is its first child, the central cascade
is the actual r-return cascade, and A is the child mapping onto W
at the first W-hit after the first exit. All maps are actual
polynomial iterates between shielded central puzzle domains.
-/
module
public import GeneralMultibrot.ActualPairedModifiedNest

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualPrimitiveNestCutAvoidance GeneralMultibrot.ActualShieldedChildBranch
open GeneralMultibrot.ActualPairedPrimitiveNest GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualPairedModifiedNest GeneralMultibrot.ActualFavoriteChild
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualKLDynastyNest
set_option maxHeartbeats 5000000

def PairedKLDynastyStep {d n:ℕ} {hd:2≤d} {a b:ℂ} {S:StrongPairedReturn d hd a b n}
    {C:SharedRelativeCharts S} {R R':ℝ}
    (T W A:PrincipalState C R R') (r k t:ℕ):Prop :=
  2≤r∧0 < k∧r*k < t∧SharedMinimalReturn T r∧SharedActualCentralBranch T W r∧
  SharedActualCentralBranch W A t∧
  (∀j < k,criticalOrbit d C.Ca.a (r*j)∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (W.1+1)∧
    criticalOrbit d C.Cb.a (r*j)∈centralPiece hd C.Cb.a (C.Cb.J C.y) R' (W.1+1))∧
  criticalOrbit d C.Ca.a (r*k)∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (T.1+1)∧
  criticalOrbit d C.Cb.a (r*k)∈centralPiece hd C.Cb.a (C.Cb.J C.y) R' (T.1+1)∧
  criticalOrbit d C.Ca.a (r*k)∉centralPiece hd C.Ca.a (C.Ca.J C.x) R (W.1+1)∧
  criticalOrbit d C.Cb.a (r*k)∉centralPiece hd C.Cb.a (C.Cb.J C.y) R' (W.1+1)∧
  (∀i:ℕ,r*k < i→i < t→criticalOrbit d C.Ca.a i∉centralPiece hd C.Ca.a (C.Ca.J C.x) R (W.1+1)∧
    criticalOrbit d C.Cb.a i∉centralPiece hd C.Cb.a (C.Cb.J C.y) R' (W.1+1))

theorem actual_paired_kl_dynasty_step {d n:ℕ} (hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    (T:PrincipalState C R R')
    (hRec:∀m:ℕ,∃j:ℕ,0 < j∧criticalOrbit d C.Ca.a j∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m)
    (hNP:∀j:ℕ,0 < j→∃m:ℕ,criticalOrbit d C.Ca.a j∉centralPiece hd C.Ca.a (C.Ca.J C.x) R m):
    ∃W A:PrincipalState C R R',∃r k t:ℕ,PairedKLDynastyStep T W A r k t:=by
  obtain ⟨r,hr,hMin,hChild⟩:=actual_shared_first_child hd T hRec
  obtain ⟨W,hW⟩:=actual_shared_child_branch hd T hChild
  obtain ⟨k,t,hk,ht,hBefore,hExitV,hExit,hLater,hHit,hDiag⟩:=
    actual_favorite_child_time hd hr T.2.ha T.2.hx T.2.hR T.2.avoidA hMin.1
      (fun i hi hir=>(hMin.2.2 i hi hir).1) hRec hNP
  have hWdepth:W.1+1=T.1+1+r:=by
    have :=hW.1
    omega
  have hHitW:criticalOrbit d C.Ca.a t∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (W.1+1):=by
    rw [hWdepth]
    exact hHit
  have ht0:0 < t:=by omega
  have hChildW:SharedChildTime W t:=
    actual_shared_child_time_of_left W ht0 hHitW (fun i hi hit h=>hDiag i hi hit
      (actual_fixed_central_piece_antitone hd W.2.ha.1 W.2.hx W.2.hR (by omega) h))
  obtain ⟨A,hA⟩:=actual_shared_child_branch hd W hChildW
  have hTab(m j:ℕ):
      criticalOrbit d C.Ca.a j∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m↔
      criticalOrbit d C.Cb.a j∈centralPiece hd C.Cb.a (C.Cb.J C.y) R' m:=by
    simpa only [centralPiece,criticalOrbit_zero] using T.2.tableau m 0 j
  refine ⟨W,A,r,k,t,hr,hk,ht,hMin,hW,hA,?_,hExitV,(hTab _ _).1 hExitV,?_,?_,?_⟩
  · intro j hj
    rw [hWdepth]
    exact ⟨hBefore j hj,(hTab _ _).1 (hBefore j hj)⟩
  · rwa [hWdepth]
  · intro h
    exact hExit ((hTab _ _).2 (hWdepth ▸ h))
  · intro i hi hit
    rw [hWdepth]
    exact ⟨hLater i hi hit,fun h=>hLater i hi hit ((hTab _ _).2 h)⟩

/-- A literal infinite KL kingdom nest of genuine central maps at
the same every-stage actual times. -/
theorem actual_infinite_paired_kl_dynasty_nest {d n:ℕ} (hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    (T:PrincipalState C R R')
    (hRec:∀m:ℕ,∃j:ℕ,0 < j∧criticalOrbit d C.Ca.a j∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m)
    (hNP:∀j:ℕ,0 < j→∃m:ℕ,criticalOrbit d C.Ca.a j∉centralPiece hd C.Ca.a (C.Ca.J C.x) R m):
    ∃V W:ℕ→PrincipalState C R R',∃r k t:ℕ→ℕ,V 0=T∧
      ∀i:ℕ,PairedKLDynastyStep (V i) (W i) (V (i+1)) (r i) (k i) (t i):=by
  classical
  have ex(U:PrincipalState C R R'):
      ∃A W:PrincipalState C R R',∃r k t:ℕ,PairedKLDynastyStep U W A r k t:=by
    obtain ⟨W,A,r,k,t,h⟩:=actual_paired_kl_dynasty_step hd U hRec hNP
    exact ⟨A,W,r,k,t,h⟩
  let next(U:PrincipalState C R R'):=Classical.choose (ex U)
  let V:ℕ→PrincipalState C R R':=fun i=>next^[i] T
  have hh(i:ℕ):∃W:PrincipalState C R R',∃r k t:ℕ,PairedKLDynastyStep (V i) W (V (i+1)) r k t:=by
    simpa only [V,iterate_succ_apply',next] using Classical.choose_spec (ex (V i))
  choose W r k t h using hh
  exact ⟨V,W,r,k,t,rfl,h⟩

end GeneralMultibrot.ActualKLDynastyNest
