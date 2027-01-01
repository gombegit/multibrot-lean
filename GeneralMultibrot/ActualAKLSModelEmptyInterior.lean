/- True normalized model of an actual tracked return inherits empty
filled-set interior from its physical parent, with no parameter-boundary
hypothesis on the model itself. -/
module
public import GeneralMultibrot.ActualCommonMarkedInversePhaseSets
public import GeneralMultibrot.LittleCycleDynamics

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualAKLSModelEmptyInterior

theorem actual_model_empty_interior_from_parent {d n:ℕ}{hd:2≤d}{c:ℂ}
    (hn:0<n){T:TrackedReturn d hd c n}(C:ModelChart T)
    (hParent:interior (filledJuliaSet d c)=∅):
    interior (filledJuliaSet d C.a)=∅:=by
  rw [eq_empty_iff_forall_notMem]
  intro w hw
  have hwK:=interior_subset hw
  obtain ⟨z,hz,hzw⟩:=show w∈C.J '' littleFill T.L from C.Img ▸ hwK
  have hKV:littleFill T.L⊆T.L.V:=C.KV.trans (C.VU.trans (subset_closure.trans T.L.closureIn))
  let O:=T.L.V∩C.J⁻¹' interior (filledJuliaSet d C.a)
  have hOo:IsOpen O:=C.Jc.isOpen_inter_preimage T.L.Vopen isOpen_interior
  have hzO:z∈O:=⟨hKV hz,by rwa [mem_preimage,hzw]⟩
  have hOsub:O⊆littleFill T.L:=by
    intro v hv
    have he:C.J v∈C.J '' littleFill T.L:=C.Img ▸ interior_subset hv.2
    obtain ⟨u,hu,hEq⟩:=he
    have huv:u=v:=C.Ji (hKV hu) hv.1 hEq
    exact huv ▸ hu
  have hK:littleFill T.L⊆filledJuliaSet d c:=fun u hu=>littleCycle_subset_filled hn T.L
    (mem_littleCycle.2 ⟨0,hn,u,hu,rfl⟩)
  have hInt:z∈interior (filledJuliaSet d c):=mem_interior.2 ⟨O,hOsub.trans hK,hOo,hzO⟩
  rw [hParent] at hInt
  exact hInt

end GeneralMultibrot.ActualAKLSModelEmptyInterior
