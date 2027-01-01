/- Reindex a literal ring chart without changing a single coordinate.
Used to identify the normalized physical compact image with the
compact cap of the very same filled end. -/
module
public import GeneralMultibrot.ActualJordanRingHeight
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualJordanRingHeight
namespace GeneralMultibrot.ActualNormalizedFilledEnd
def actual_ring_reindex {U K K':Set ℂ}(e:K=K')(Q:RingCoordinates U K):RingCoordinates U K' :=
  ⟨Q.phi,Q.theta,Q.P,Q.h,e ▸ Q.exteriorPair,e ▸ Q.chart,Q.fibers⟩

@[simp] theorem actual_ring_reindex_P {U K K':Set ℂ}(e:K=K')(Q:RingCoordinates U K):
    (actual_ring_reindex e Q).P=Q.P:=rfl
@[simp] theorem actual_ring_reindex_h {U K K':Set ℂ}(e:K=K')(Q:RingCoordinates U K):
    (actual_ring_reindex e Q).h=Q.h:=rfl

end GeneralMultibrot.ActualNormalizedFilledEnd
