/- Exact actual normalized model→lagged source covering transport.
The reciprocal complete hybrid lift and the genuine embedded
physical-to-sewn analytic lift are composed on the SAME original
marked atlas. Injectivity is true on each source strip, not on
the arbitrary physical projection of the whole sewn domain. -/
module
public import GeneralMultibrot.ActualALActualStarSourceWidth
public import GeneralMultibrot.ActualALJointSourceModelH1

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualALTopologicalEndTransport
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 1600000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (P:RelativePhysicalMarkGeometry A M)(U:RelativeFineTimeData A M 1)
    (Z:CoarseMarkAtlas A M P)(C₁:ArbitraryTimeFineMarkAtlas A M P 1 U)
    (L₀:LagEmbeddedDisk A 0)(L₁:LagEmbeddedDisk A 1)
    (J:LagH1EndAtlas A M P U Z C₁ L₀ L₁)

theorem actual_AL_lag_S5_model_to_source_transport:
    ∃E:∀i:Fin (towerPeriod 1 T'.relative (i+1)),TopologicalEndTransport
      (J.D₀.model.P (some i)) (M.marked.B.S.P (some i)) (J.D₀.emb∘A.support.J.symm)
      (J.D₀.model.h (some i)) (M.marked.B.S.h (some i)),
      ∀i,InjOn (E i).T (S (J.D₀.model.h (some i))):=by
  obtain ⟨Rev,_,hInv,_,_⟩:=actual_AL_lag_H1_reverse_model A M P U Z C₁ L₀ L₁ J
  let E:∀i:Fin (towerPeriod 1 T'.relative (i+1)),TopologicalEndTransport
      (J.D₀.model.P (some i)) (M.marked.B.S.P (some i)) (J.D₀.emb∘A.support.J.symm)
      (J.D₀.model.h (some i)) (M.marked.B.S.h (some i)):=fun i=>{
    T:=(J.D₀.P i).T∘(Rev i).T
    b:=(J.D₀.P i).k∘(Rev i).b
    cont:=(J.D₀.P i).d.continuousOn.comp (Rev i).cont (Rev i).maps
    maps:=(J.D₀.P i).m.comp (Rev i).maps
    phys:=fun z hz=>by
      change M.marked.B.S.P (some i) ((J.D₀.P i).T ((Rev i).T z))=J.D₀.emb (A.support.J.symm (J.D₀.model.P (some i) z))
      rw [(J.D₀.P i).c _ ((Rev i).maps hz)]
      exact congrArg J.D₀.emb ((Rev i).phys _ hz)
    period:=fun z hz=>by change (J.D₀.P i).T ((Rev i).T (z+1))=(J.D₀.P i).T ((Rev i).T z)+1
                         rw [(Rev i).period _ hz,(J.D₀.P i).per _ ((Rev i).maps hz)]
    bc:=(J.D₀.P i).kc.comp (Rev i).bc
    bm:=(J.D₀.P i).km.comp (Rev i).bm
    bs:=(J.D₀.P i).ks.comp (Rev i).bs
    bp:=fun x=>by change (J.D₀.P i).k ((Rev i).b (x+1))=(J.D₀.P i).k ((Rev i).b x)+1
                  rw [(Rev i).bp,(J.D₀.P i).kp]
    low:=fun x=>((J.D₀.P i).low ((Rev i).b x)).comp (topological_transport_low_within (Rev i) x)
  }
  refine ⟨E,?_⟩
  intro i z hz w hw he
  have hR:(Rev i).T z=(Rev i).T w:=J.D₀.Pi i ((Rev i).maps hz) ((Rev i).maps hw) he
  have hEq:=congrArg (J.D₀.Q i).T hR
  rw [hInv i z hz,hInv i w hw] at hEq
  exact hEq

end GeneralMultibrot.ActualALMeasuredSelection
