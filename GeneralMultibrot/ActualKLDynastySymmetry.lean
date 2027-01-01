/- Exact reversal of a genuine paired KL dynasty. Retains all depths,
all actual return times and the actual source charts, and uses the
proved backward eventual-mark transfer rather than assuming another
alignment or a new choice of puzzle. -/
module
public import GeneralMultibrot.ActualKLDynastyNest

@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualEventualMarkedSurvivorTransfer GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualPairedPrimitiveNest GeneralMultibrot.ActualPairedModifiedNest
open GeneralMultibrot.ActualKLDynastyNest
namespace GeneralMultibrot.ActualKLDynastySymmetry
set_option maxHeartbeats 4000000

def reverseStrong {d n:ℕ}{hd:2≤d}{a b:ℂ}(S:StrongPairedReturn d hd a b n):
    StrongPairedReturn d hd b a n:=
  ⟨⟨S.base.hn,S.base.right,S.base.left,eventualMarkTransfer_periodic S.backward⟩,
    S.backward,S.forward⟩

def reverseCharts {d n:ℕ}{hd:2≤d}{a b:ℂ}{S:StrongPairedReturn d hd a b n}
    (C:SharedRelativeCharts S):SharedRelativeCharts (reverseStrong S) where
  Ca:=C.Cb
  Cb:=C.Ca
  x:=C.y
  y:=C.x
  q:=C.q
  hq:=C.hq
  hxK:=C.hyK
  hyK:=C.hxK
  hxP:=C.hyP
  hyP:=C.hxP
  hxMod:=C.hyMod
  hyMod:=C.hxMod
  hDivA:=C.hDivB
  hDivB:=C.hDivA
  hΘ:=C.hΘ.symm
  hPer:=fun u hu=>C.hPer u (C.hΘ.symm ▸ hu)
  hTwo:=C.hΘ ▸ C.hTwo
  Ha:=C.Hb
  Hb:=C.Ha
  hBijA:=C.hBijB
  hBijB:=C.hBijA
  hLimA:=C.hLimB
  hLimB:=C.hLimA

def reverseState {d n:ℕ}{hd:2≤d}{a b:ℂ}{S:StrongPairedReturn d hd a b n}
    {C:SharedRelativeCharts S}{R R':ℝ}(T:PrincipalState C R R'):
    PrincipalState (reverseCharts C) R' R:=
  ⟨T.1,⟨T.2.hb,T.2.ha,T.2.hy,T.2.hx,T.2.hS,T.2.hR,
    fun m k l=>(T.2.tableau m k l).symm,T.2.avoidB,T.2.avoidA⟩⟩

theorem reverse_minimal_return {d n:ℕ}{hd:2≤d}{a b:ℂ}{S:StrongPairedReturn d hd a b n}
    {C:SharedRelativeCharts S}{R R':ℝ}{T:PrincipalState C R R'}{r:ℕ}
    (h:SharedMinimalReturn T r):SharedMinimalReturn (reverseState T) r:=
  ⟨h.2.1,h.1,fun i hi hir=>⟨(h.2.2 i hi hir).2,(h.2.2 i hi hir).1⟩⟩

theorem reverse_child_time {d n:ℕ}{hd:2≤d}{a b:ℂ}{S:StrongPairedReturn d hd a b n}
    {C:SharedRelativeCharts S}{R R':ℝ}{T:PrincipalState C R R'}{r:ℕ}
    (h:SharedChildTime T r):SharedChildTime (reverseState T) r:=
  ⟨h.1,h.2.2.1,h.2.1,fun i hi hir=>⟨(h.2.2.2 i hi hir).2,(h.2.2.2 i hi hir).1⟩⟩

theorem reverse_central_branch {d n:ℕ}{hd:2≤d}{a b:ℂ}{S:StrongPairedReturn d hd a b n}
    {C:SharedRelativeCharts S}{R R':ℝ}{T A:PrincipalState C R R'}{r:ℕ}
    (h:SharedActualCentralBranch T A r):
    SharedActualCentralBranch (reverseState T) (reverseState A) r:=by
  obtain ⟨hDepth,hTime,La,Lb,vA,vB,uA,uB,cA,cB,mA,mB,pA,pB,dA,dB⟩:=h
  exact ⟨hDepth,reverse_child_time hTime,Lb,La,vB,vA,uB,uA,cB,cA,mB,mA,pB,pA,dB,dA⟩

theorem reverse_dynasty_step {d n:ℕ}{hd:2≤d}{a b:ℂ}{S:StrongPairedReturn d hd a b n}
    {C:SharedRelativeCharts S}{R R':ℝ}{T W A:PrincipalState C R R'}{r k t:ℕ}
    (h:PairedKLDynastyStep T W A r k t):
    PairedKLDynastyStep (reverseState T) (reverseState W) (reverseState A) r k t:=by
  obtain ⟨hr,hk,hkt,hMin,hTW,hWA,hBefore,hExitA,hExitB,hOutA,hOutB,hLater⟩:=h
  exact ⟨hr,hk,hkt,reverse_minimal_return hMin,reverse_central_branch hTW,reverse_central_branch hWA,
    fun j hj=>⟨(hBefore j hj).2,(hBefore j hj).1⟩,hExitB,hExitA,hOutB,hOutA,
    fun i hi hit=>⟨(hLater i hi hit).2,(hLater i hi hit).1⟩⟩

end GeneralMultibrot.ActualKLDynastySymmetry
