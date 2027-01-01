/- Actual compact connected satellite narrow copy for every genuine
   physical Stage, with no connectedness premise. -/
module
public import GeneralMultibrot.ActualNarrowConnectivityChain
public import GeneralMultibrot.ActualSatelliteCopyStage
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualSatelliteNarrowConnected
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher
namespace GeneralMultibrot.ActualSatelliteCopyStage.Stage
variable {d:ℕ}{hd:2≤d}{E:ExteriorData d}{a:ℂ}{p q:ℕ}

theorem compact_connected (S:Stage hd E a p q)
    (hE:∀c,E.chart c=parameterPhi d hd c):IsCompact S.copy∧IsConnected S.copy:=by
  have hRoot:∃N:ℕ,0<N∧∃b:ℂ,orbitPoint d S.r b N=b∧cycleMultiplier d S.r b N=1:=by
    refine ⟨p*q,S.pos,S.rootPoint,
      (show IsPeriodicPt (criticalIter d S.r) p S.rootPoint from S.rootExact.periodic.2).mul_const q,?_⟩
    rw [cycleMultiplier_multiple S.rootExact.periodic,S.rootPrimitive.pow_eq_one]
  exact actual_satellite_narrow_copy_connected hd S.q_ge E hE S.aM S.xExact S.xRep
    S.AB S.B1 S.aLeft S.aRight S.AP S.BP S.AM S.shortest S.excluded
    S.leftRay S.rightRay S.aWake S.wakeColand hRoot

theorem connected (S:Stage hd E a p q)
    (hE:∀c,E.chart c=parameterPhi d hd c):IsConnected S.copy:=
  (S.compact_connected hE).2

end GeneralMultibrot.ActualSatelliteCopyStage.Stage
