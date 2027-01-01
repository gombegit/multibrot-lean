/- Shrink the actual robust model radius to the analytic operating
radius chosen for this genuine model before atlas compactness.
Both point and jet barriers are recomputed, rather than inherited
from a different OO set. -/
module
public import GeneralMultibrot.ActualPrimitiveRoomChartRadiusShrink
public import GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
public import GeneralMultibrot.ActualPrimitiveCopyOOFrontierFirstExit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveRoomChartRadiusShrink
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveCopyOOFrontierFirstExit
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry (coeffScale)
namespace GeneralMultibrot.ActualPrimitiveCopyCorridorJetRadiusShrink
set_option maxHeartbeats 3500000

theorem actual_copy_corridor_point_barrier_shrink {d:ℕ}(hd:2≤d)(X:CopyCorridorRoomChart d hd)
    {r:ℝ}(hr:0<r)(hle:r≤X.model.R):
    let M:=shrinkModelRadius X.model r hr hle
    ∃m:ℕ,∀(n:ℕ)(hn:3≤n+1)(σ a c:ℂ),
      Nonempty (PrimitiveCopyMember (p:=n+1) hd a)→
      c∈frontier (M.openClass d (n+1) (coeffScale d n σ) X.cap X.Up a)→
      ∃k<m+1,1/((m:ℝ)+1)≤‖actualReturn d n σ c (X.q k)-X.G (X.q k)‖:=by
  let M:=shrinkModelRadius X.model r hr hle
  let T:=Homeomorph.mulLeft₀ (X.G 0) X.scale
  let J:=T.trans X.J
  have hJ0:J 0=0:=by change X.J (X.G 0*0)=0;rw[mul_zero,X.zero]
  have hJ:J ''X.K=filledJuliaSet d X.a:=by
    change (X.J∘(fun z:ℂ=>X.G 0*z)) ''X.K=_
    rw[Set.image_comp,X.scaled,X.map]
  have hConj:∀z∈X.K,J (X.G (X.G 0*z)/(X.G 0))=criticalIter d X.a (J z):=by
    intro z hz
    change X.J (X.G 0*(X.G (X.G 0*z)/X.G 0))=criticalIter d X.a (X.J (X.G 0*z))
    rw[show X.G 0*(X.G (X.G 0*z)/X.G 0)=X.G (X.G 0*z) by field_simp[X.scale]]
    apply X.conj
    apply X.core
    rw[←X.scaled]
    exact mem_image_of_mem _ hz
  have hG:DifferentiableOn ℂ X.G X.Up:=
    (actual_jet_frame_holomorphic hd X.frame).mono
      (subset_closure.trans (X.Upsub.trans (X.Nsub.trans X.sub)))
  exact actual_copy_model_chart_uniform_frontier_barrier hd X.compact X.connected X.Kzero X.room X.scale M
    X.Upopen X.Upconn X.Upcompact X.Wsub hG X.fitUp X.fitQ X.fitW X.capRoom hJ0 hJ hConj
    X.q X.qUp X.qNonzero X.qLim

noncomputable def shrinkCopyCorridorChart {d:ℕ}{hd:2≤d}(X:CopyCorridorRoomChart d hd)
    (r:ℝ)(hr:0<r)(hle:r≤X.model.R):CopyCorridorRoomChart d hd:=
  let h:=actual_copy_corridor_point_barrier_shrink hd X hr hle
  {X with
    model:=shrinkModelRadius X.model r hr hle
    m:=Classical.choose h
    barrier:=Classical.choose_spec h}

theorem actual_shrunk_corridor_jet_chart {d:ℕ}(hd:2≤d)(X:CopyCorridorRoomChart d hd)
    {r:ℝ}(hr:0<r)(hle:r≤X.model.R):
    ∃Y:JetChart d hd,Y.toCopyCorridorRoomChart=shrinkCopyCorridorChart X r hr hle:=
  actual_copy_corridor_chart_with_jet_barrier hd (shrinkCopyCorridorChart X r hr hle)
end GeneralMultibrot.ActualPrimitiveCopyCorridorJetRadiusShrink
