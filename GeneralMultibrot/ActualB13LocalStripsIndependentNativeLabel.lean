/- Native outer access and physical next petal are different
indices. The LocalStrips interface imposes no coupling of them.
Relabel only the old lifts, keeping the full filled projection,
cover and every actual child/petal function literally fixed.
All B10 metric estimates therefore continue to apply. -/
module
public import GeneralMultibrot.ActualPhaseAB10LocalBundle
@[expose] public section
noncomputable section
open Set Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 700000

def relabelNativeOldLift {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{n:ℕ}{i:Fin (T.p n)}{θ C:ℝ}
    (W:LocalStrips T n i θ C)(u:Fin (T.q n)→Fin (T.q n)):LocalStrips T n i θ C where
  A:=W.A
  phyP:=W.phyP
  phyH:=W.phyH
  phyφ:=W.phyφ
  phyθ:=W.phyθ
  b0:=W.b0
  hb0:=W.hb0
  D:=W.D
  p:=W.p
  cover:=W.cover
  oldLift:=fun j=>W.oldLift (u j)
  childLift:=W.childLift
  oldDiff:=fun j=>W.oldDiff (u j)
  childDiff:=W.childDiff
  oldMaps:=fun j=>W.oldMaps (u j)
  childMaps:=W.childMaps
  oldProject:=fun j=>W.oldProject (u j)
  childProject:=W.childProject
  oldNear:=fun j=>W.oldNear (u j)
  childNear:=W.childNear
  oldOwnRing:=fun j=>W.oldOwnRing (u j)
  childOwnRing:=W.childOwnRing

theorem actual_relabel_native_projection_fixed {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{n:ℕ}{i:Fin (T.p n)}{θ C:ℝ}
    (W:LocalStrips T n i θ C)(u:Fin (T.q n)→Fin (T.q n)):
    (relabelNativeOldLift W u).Φ=W.Φ∧
      (relabelNativeOldLift W u).p=W.p∧
      (relabelNativeOldLift W u).Ω=W.Ω∧
      (relabelNativeOldLift W u).childLift=W.childLift∧
      ∀j,(relabelNativeOldLift W u).oldLift j=W.oldLift (u j):=by
  exact ⟨rfl,rfl,rfl,rfl,fun _=>rfl⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
