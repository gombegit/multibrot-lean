/- A finite-observation frontier barrier can be recomputed after shrinking
the actual sup-norm radius to the analytic projector chart radius.
The physical Q/W/H, model, degree-only recovery law, and observation
sequence remain the same; no reuse of the former frontier estimate. -/
module
public import GeneralMultibrot.ActualPrimitiveOriginalLocalRoomAtlas
public import GeneralMultibrot.ActualPrimitiveOOFrontierFirstExit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveOriginalLocalRoomAtlas
open GeneralMultibrot.ActualPrimitiveOOFrontierFirstExit
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
namespace GeneralMultibrot.ActualPrimitiveRoomChartRadiusShrink
set_option maxHeartbeats 2500000

def shrinkModelRadius {g:ℂ→ℂ}{K U:Set ℂ}(X:ModelChart g K U)
    (r:ℝ)(hr:0<r)(hle:r≤X.R):ModelChart g K U where
  Q:=X.Q
  W:=X.W
  H:=X.H
  Qopen:=X.Qopen
  Qcompact:=X.Qcompact
  QJordan:=X.QJordan
  Qchart:=X.Qchart
  point:=X.point
  pointQ:=X.pointQ
  pointNonzero:=X.pointNonzero
  Wopen:=X.Wopen
  Wcompact:=X.Wcompact
  Wmodel:=X.Wmodel
  WQ:=X.WQ
  Hopen:=X.Hopen
  Hconnected:=X.Hconnected
  Hcompact:=X.Hcompact
  HW:=X.HW
  core:=X.core
  zero:=X.zero
  endMark:=X.endMark
  gcont:=X.gcont
  R:=r
  Rpos:=hr
  robust:=fun G h=>X.robust G (fun z hz=>(h z hz).trans hle)

theorem actual_room_chart_shrunk_barrier
    {d:ℕ}(hd:2≤d)(X:RoomAtlasChart d)
    {r:ℝ}(hr:0<r)(hle:r≤X.model.R)
    (hG:DifferentiableOn ℂ X.G X.Up):
    let M:=shrinkModelRadius X.model r hr hle
    ∃m:ℕ,∀(n:ℕ)(hn:3≤n+1)(σ a c:ℂ),
      c∈frontier (M.openClass d (n+1) (coeffScale d n σ) X.cap X.Up a)→
      ∃k<m+1,1/((m:ℝ)+1)≤‖actualReturn d n σ c (X.q k)-X.G (X.q k)‖:=by
  let M:=shrinkModelRadius X.model r hr hle
  let T:=Homeomorph.mulLeft₀ (X.G 0) X.scale
  let J:=T.trans X.J
  have hJ0:J 0=0:=by change X.J (X.G 0*0)=0;rw[mul_zero,X.zero]
  have hJ:J ''X.K=filledJuliaSet d X.a:=by
    change (X.J∘(fun z:ℂ=>X.G 0*z)) ''X.K=_
    rw[image_comp,X.scaled,X.map]
  have hConj:∀z∈X.K,J (X.G (X.G 0*z)/(X.G 0))=criticalIter d X.a (J z):=by
    intro z hz
    change X.J (X.G 0*(X.G (X.G 0*z)/X.G 0))=criticalIter d X.a (X.J (X.G 0*z))
    rw[show X.G 0*(X.G (X.G 0*z)/X.G 0)=X.G (X.G 0*z) by field_simp[X.scale]]
    apply X.conj
    apply X.core
    rw[←X.scaled]
    exact mem_image_of_mem _ hz
  exact actual_model_chart_uniform_frontier_barrier hd X.compact X.connected X.Kzero X.room X.scale M
    X.Upopen X.Upconn X.Upcompact X.Wsub hG X.fitUp X.fitQ X.fitW X.capRoom hJ0 hJ hConj
    X.q X.qUp X.qNonzero X.qLim
end GeneralMultibrot.ActualPrimitiveRoomChartRadiusShrink
