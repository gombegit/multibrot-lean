/-
All-fiber degree bounds for every literal KL dynasty extension,
with actual central/castle depths. No conditional abstract
extension map is supplied by the caller beyond the true dynasty.
-/
module
public import GeneralMultibrot.ActualKLFiberTelescope

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualKLFiberTelescope
open GeneralMultibrot.ActualKLDynastyNest GeneralMultibrot.ActualKLTravelTimes
open GeneralMultibrot.ActualKLCastleReturnExtension GeneralMultibrot.ActualKLKingBuffers
open GeneralMultibrot.ActualOldestUnspoiledChild GeneralMultibrot.ActualPrimitiveTableauCensus
open GeneralMultibrot.ActualPairedModifiedNest GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualKLDynastyFiberBounds
set_option maxHeartbeats 6000000

theorem actual_kl_dynasty_king_extension_bounds {d n:ℕ} (hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    {V W A:PrincipalState C R R'} {r k t:ℕ}
    (h:PairedKLDynastyStep V W A r k t):
    FiberBound ((criticalIter d C.Ca.a)^[t])
      (centralPiece hd C.Ca.a (C.Ca.J C.x) R (V.1+1+t))
      (centralPiece hd C.Ca.a (C.Ca.J C.x) R (V.1+1)) d:=by
  have hW:W.1=V.1+r:=h.2.2.2.2.1.1
  have he:W.1+1=V.1+1+r:=by omega
  have hRet:=h.2.2.2.1.1
  have hFirst:=fun i hi hir=>(h.2.2.2.1.2.2 i hi hir).1
  have hk:=h.2.1
  have ht:=h.2.2.1
  have hCentral:∀j<k,criticalOrbit d C.Ca.a (r*j)∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (V.1+1+r):=
    fun j hj=>he ▸ (h.2.2.2.2.2.2.1 j hj).1
  have hExit:criticalOrbit d C.Ca.a (r*k)∉centralPiece hd C.Ca.a (C.Ca.J C.x) R (V.1+1+r):=
    fun hp=>h.2.2.2.2.2.2.2.2.2.1 (he.symm ▸ hp)
  have hLater:∀i:ℕ,r*k < i→i < t→criticalOrbit d C.Ca.a i∉centralPiece hd C.Ca.a (C.Ca.J C.x) R (V.1+1+r):=
    fun i hi hit hp=>(h.2.2.2.2.2.2.2.2.2.2.2 i hi hit).1 (he.symm ▸ hp)
  have hHitW:criticalOrbit d C.Ca.a t∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (V.1+1+r):=
    he ▸ h.2.2.2.2.2.1.2.1.2.1
  have hHitV:=actual_fixed_central_piece_antitone hd V.2.ha.1 V.2.hx V.2.hR (by omega:V.1+1≤V.1+1+r) hHitW
  have hDiag:= (actual_child_diagonal_after_cascade hd h.1 V.2.ha V.2.hx V.2.hR V.2.avoidA hRet hFirst
    hk ht hCentral hExit hLater hHitV).2
  exact (actual_shielded_child_all_fiber_bound hd (show 0 < t by omega) V.2.ha V.2.hx V.2.hR V.2.avoidA hHitV hDiag).2

theorem actual_kl_dynasty_first_child_extension_bounds {d n:ℕ} (hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    {V W A W' A':PrincipalState C R R'} {r k t m k' t':ℕ}
    (h:PairedKLDynastyStep V W A r k t)
    (h':PairedKLDynastyStep A W' A' m k' t'):
    FiberBound ((criticalIter d C.Ca.a)^[m])
      (centralPiece hd C.Ca.a (C.Ca.J C.x) R (V.1+r*k+1+m))
      (centralPiece hd C.Ca.a (C.Ca.J C.x) R (V.1+r*k+1)) d:=by
  let UDepth:=V.1+r*k+1
  let ADepth:=A.1+1
  let Y:=centralPiece hd C.Ca.a (C.Ca.J C.x) R
  have hW:W.1=V.1+r:=h.2.2.2.2.1.1
  have hA:A.1=W.1+t:=h.2.2.2.2.2.1.1
  have he:W.1+1=V.1+1+r:=by omega
  have heA:ADepth=V.1+r+t+1:=by dsimp [ADepth];omega
  have hRet:=h.2.2.2.1.1
  have hFirst:=fun i hi hir=>(h.2.2.2.1.2.2 i hi hir).1
  have hk:=h.2.1
  have ht:=h.2.2.1
  have hCentral:∀j<k,criticalOrbit d C.Ca.a (r*j)∈Y (V.1+1+r):=
    fun j hj=>he ▸ (h.2.2.2.2.2.2.1 j hj).1
  have hExit:criticalOrbit d C.Ca.a (r*k)∉Y (V.1+1+r):=
    fun hp=>h.2.2.2.2.2.2.2.2.2.1 (he.symm ▸ hp)
  have hLater:∀i:ℕ,r*k < i→i < t→criticalOrbit d C.Ca.a i∉Y (V.1+1+r):=
    fun i hi hit hp=>(h.2.2.2.2.2.2.2.2.2.2.2 i hi hit).1 (he.symm ▸ hp)
  have hHitW:criticalOrbit d C.Ca.a t∈Y (V.1+1+r):=he ▸ h.2.2.2.2.2.1.2.1.2.1
  have hAnti:=actual_fixed_central_piece_antitone hd V.2.ha.1 V.2.hx V.2.hR
  have hCastleNo:=actual_kl_no_critical_castle_return_before_king hd h.1 V.2.ha V.2.hx V.2.hR V.2.avoidA
    hRet hFirst hk ht hCentral hExit hLater hHitW
  have hHitA:criticalOrbit d C.Ca.a m∈Y ADepth:=h'.2.2.2.1.1
  have hFirstA(i:ℕ)(hi:0 < i)(him:i<m):criticalOrbit d C.Ca.a i∉Y ADepth:=
    (h'.2.2.2.1.2.2 i hi him).1
  have hHitU:criticalOrbit d C.Ca.a m∈Y UDepth:=hAnti (by dsimp [UDepth,ADepth];omega) hHitA
  have hm:0 < m:=by have:=h'.1;omega
  have tm:t≤m:=(actual_paired_kl_time_inequalities hd h h').1
  have hDiag(i:ℕ)(hi:0 < i)(him:i<m):criticalOrbit d C.Ca.a i∉Y (UDepth+m-i):=by
    intro hz
    let j:=m-i
    have hj:0 < j:=by dsimp [j];omega
    have hCopy:=actual_critical_tableau_copy hd V.2.ha V.2.hx V.2.hR (m:=UDepth) (j:=j) (i:=i)
      (by simpa only [show UDepth+j=UDepth+m-i by dsimp [j];omega] using hz)
    have hJ:criticalOrbit d C.Ca.a j∈Y UDepth:=hCopy.1 (by rw [show i+j=m by dsimp [j];omega];exact hHitU)
    have hJt:t≤j:=by
      by_contra! hlt
      exact hCastleNo j hj hlt (by simpa only [UDepth,Nat.add_right_comm] using hJ)
    have hKr:r≤r*k:=Nat.le_mul_of_pos_right r hk
    exact hFirstA i hi him (hAnti (by dsimp [UDepth,ADepth,j] at *;omega) hz)
  have hUSh:=actual_kl_cascade_shields hd (show 0 < r by have:=h.1;omega) V.2.ha V.2.hx V.2.hR
    V.2.avoidA hRet hFirst hCentral k le_rfl
  exact (actual_shielded_child_all_fiber_bound hd hm V.2.ha V.2.hx V.2.hR hUSh hHitU hDiag).2

end GeneralMultibrot.ActualKLDynastyFiberBounds
