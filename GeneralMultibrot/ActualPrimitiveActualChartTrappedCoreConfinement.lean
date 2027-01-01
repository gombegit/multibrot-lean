/- A genuine invariant connected core fitting the model Q is forced
inside the actual observation W by its robust frontier condition.
Consequently a same-model sequence converging on closure W cannot
lose its compact core in an uncontrolled other part of Q. -/
module
public import GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
public import GeneralMultibrot.ActualPrimitiveFixedCapCoreUpper
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveFixedCapCoreUpper
namespace GeneralMultibrot.ActualPrimitiveActualChartTrappedCoreConfinement
set_option maxHeartbeats 2500000

theorem actual_chart_core_in_observation {d:ℕ}(hd:2≤d)(X:CopyCorridorRoomChart d hd)
    {F:ℂ→ℂ}{K:Set ℂ}(hK:IsPreconnected K)(hK0:(0:ℂ)∈K)
    (hKQ:K⊆X.model.Q)(hInv:MapsTo F K K)
    (hClose:∀z∈closure X.model.W,dist (F z) (X.G z)≤X.model.R):
    K⊆X.model.W:=by
  have hW0:(0:ℂ)∈X.model.W:=X.model.HW (subset_closure X.model.zero)
  have hFr:∀z∈frontier X.model.W,F z∉X.model.Q:= (X.model.robust F hClose).2.2
  have hDis:Disjoint K (frontier X.model.W):=Set.disjoint_left.2
    (fun z hz hzf=>hFr z hzf (hKQ (hInv hz)))
  exact hK.subset_of_disjoint_frontier hDis ⟨0,hK0,hW0⟩

theorem actual_chart_convergent_cores_upper
    {ι:Type*}(l:Ultrafilter ι){d:ℕ}(hd:2≤d)(X:CopyCorridorRoomChart d hd)
    (F:ι→ℂ→ℂ)(K:ι→Set ℂ)(hK:∀j,IsPreconnected (K j))(hK0:∀j,(0:ℂ)∈K j)
    (hKQ:∀j,K j⊆X.model.Q)(hInv:∀j,MapsTo (F j) (K j) (K j))
    (hClose:∀j z,z∈closure X.model.W→dist (F j z) (X.G z)≤X.model.R)
    (hConv:TendstoUniformlyOn F X.G l (closure X.model.W))
    {Q:Set ℂ}(hQ:IsOpen Q)(hKQ₀:fill X.frame⊆Q):
    ∀ᶠ j in l,K j⊆Q:=by
  have hWU:closure X.model.W⊆X.frame.U:=
    X.model.Wmodel.trans (X.Nsub.trans X.sub)
  exact actual_trapped_core_upper_of_uniform_cap l X.model.Wcompact X.model.gcont hConv
    (fun z hz hStay j=>hWU (hStay j))
    (fun j=>(actual_chart_core_in_observation hd X (hK j) (hK0 j) (hKQ j) (hInv j) (hClose j)).trans subset_closure)
    hInv hQ hKQ₀

end GeneralMultibrot.ActualPrimitiveActualChartTrappedCoreConfinement
