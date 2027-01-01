/- Transfer a genuine proper frame between functions agreeing on its
entire source. This preserves disk geometry, filled set and all exact
coordinate bounds; the target center is changed only by definitional
equality of the actual critical values. -/
module
public import GeneralMultibrot.FramedUnicriticalGerm
public import GeneralMultibrot.ActualPrimitiveFrameFilledTrapIdentity
@[expose] public section
noncomputable section
open Set Topology Metric Complex Function
open GeneralMultibrot.FramedUnicriticalGerm GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPrimitiveFrameFilledTrapIdentity
namespace GeneralMultibrot.ActualPrimitiveFrameChangeReturn
set_option autoImplicit false

private theorem actual_disk_center_transport {V:Set ℂ}{u v:ℂ}(h:u=v)
    (T:DiskCoordinates V u):
    (h ▸ T : DiskCoordinates V v).φ=T.φ∧
      (h ▸ T : DiskCoordinates V v).ψ=T.ψ:=by
  subst v
  exact ⟨rfl,rfl⟩

theorem actual_frame_change_return
    {d:ℕ}{F G:ℂ→ℂ}(L:Frame d F)(hEq:EqOn F G L.U)
    (h0:(0:ℂ)∈L.U):
    ∃M:Frame d G,
      M.U=L.U∧M.V=L.V∧
      M.source.φ=L.source.φ∧M.source.ψ=L.source.ψ∧
      M.target.φ=L.target.φ∧M.target.ψ=L.target.ψ∧M.ω=L.ω∧
      fill M=fill L:=by
  have h0val:F 0=G 0:=hEq h0
  let T:DiskCoordinates L.V (G 0):=h0val ▸ L.target
  have hTφ:T.φ=L.target.φ:=(actual_disk_center_transport h0val L.target).1
  have hTψ:T.ψ=L.target.ψ:=(actual_disk_center_transport h0val L.target).2
  let M:Frame d G:=⟨L.U,L.V,L.Uopen,L.Vopen,L.compact,L.strict,L.source,T,L.ω,L.phase,
    fun w hw=>by rw[←hEq (L.source.φb.mapsTo hw),L.power _ hw,hTφ]⟩
  have hM:fill M=fill L:=actual_two_frames_same_survivor M L
    (fill_sub_source M) (fill_sub_source L) subset_rfl subset_rfl hEq.symm
  exact ⟨M,rfl,rfl,rfl,rfl,hTφ,hTψ,rfl,hM⟩
end GeneralMultibrot.ActualPrimitiveFrameChangeReturn
