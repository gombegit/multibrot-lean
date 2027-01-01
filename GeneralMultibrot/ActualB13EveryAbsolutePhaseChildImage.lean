/- Source only. The true original zero-child maps to *every*
literal absolute child phase under its actual forward residue.
The residual return maps back to the same original zero-child. -/
module
public import GeneralMultibrot.ActualB13AbsolutePhaseChildImages
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_every_absolute_phase_child_image {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n)):
    let i₀:Fin (T.p n):=⟨0,T.p_pos n⟩
    let j₀:Fin (T.q n):=⟨0,by have:2≤T.q n:=(T.qBound n).1;omega⟩
    let f:=criticalIter d c
    let k:=(T.child n i j).val
    f^[k] ''phaseChild T n i₀ j₀=phaseChild T n i j∧
      f^[T.p (n+1)-k] ''phaseChild T n i j=phaseChild T n i₀ j₀:=by
  intro i₀ j₀ f k
  have hImage:f^[k] ''phaseChild T n i₀ j₀=phaseChild T n i j:=by
    change f^[k] ''actualFlower (T.L (n+2)) (T.child n i₀ j₀)=
      actualFlower (T.L (n+2)) (T.child n i j)
    unfold actualFlower
    rw[image_iUnion]
    congr 1
    funext l
    rw[←image_comp,←iterate_add]
    congr 2
    dsimp[k,Tower.child,childPhase,i₀,j₀]
    omega
  refine ⟨hImage,?_⟩
  rw[←hImage,←image_comp,←iterate_add,show T.p (n+1)-k+k=T.p (n+1) by
    have H:k<T.p (n+1):=(T.child n i j).isLt
    omega]
  exact actual_base_return_flower_onto hd (show 0<T.q (n+1) by have:2≤T.q (n+1):=(T.qBound (n+1)).1;omega)
    (T.L (n+2)) (T.G (n+2)) (T.child n i₀ j₀)

end GeneralMultibrot.ActualNormalizedFilledEnd
