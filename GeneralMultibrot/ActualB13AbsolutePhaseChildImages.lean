/- Exact literal phase-zero child flower under every absolute
old-phase shift, and the remaining return back to the same
child flower. No independent marked rotation choice. -/
module
public import GeneralMultibrot.ActualB13PhaseHostData
public import GeneralMultibrot.ActualPhaseARoundReturnPower
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1400000

theorem actual_phase_zero_child_image {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n)):
    let i₀:Fin (T.p n):=⟨0,T.p_pos n⟩
    let f:=criticalIter d c
    f^[i.val] ''phaseChild T n i₀ j=phaseChild T n i j∧
      f^[T.p (n+1)-i.val] ''phaseChild T n i j=phaseChild T n i₀ j:=by
  intro i₀ f
  have hImage:f^[i.val] ''phaseChild T n i₀ j=phaseChild T n i j:=by
    change f^[i.val] ''actualFlower (T.L (n+2)) (T.child n i₀ j)=
      actualFlower (T.L (n+2)) (T.child n i j)
    unfold actualFlower
    rw[image_iUnion]
    congr 1
    funext k
    rw[←image_comp,←iterate_add]
    congr 2
    dsimp[Tower.child,childPhase,i₀]
    omega
  refine ⟨hImage,?_⟩
  rw[←hImage,←image_comp,←iterate_add,
    show T.p (n+1)-i.val+i.val=T.p (n+1) by
      have H:i.val<T.p (n+1):=i.isLt.trans_le (Nat.le_mul_of_pos_right _ (by have:= (T.qBound n).1;omega))
      omega]
  exact actual_base_return_flower_onto hd (show 0<T.q (n+1) by have:2≤T.q (n+1):=(T.qBound (n+1)).1;omega)
    (T.L (n+2)) (T.G (n+2)) (T.child n i₀ j)

end GeneralMultibrot.ActualNormalizedFilledEnd
