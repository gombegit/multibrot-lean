/- The actual target-coordinate strict cutoff puts the entire filled
core inside a fixed smaller source-coordinate disk by the literal
degree-d power equation. -/
module
public import GeneralMultibrot.ActualPrimitiveFrameFilledTrapIdentity
@[expose] public section
noncomputable section
open Set Topology Metric Complex Function
open GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveFrameFilledTrapIdentity
namespace GeneralMultibrot.ActualPrimitiveCompactFrameInnerCore
set_option autoImplicit false

theorem actual_frame_core_strict_inner_disk
    {d:ℕ}(hd:0<d){G:ℂ→ℂ}(L:Frame d G)
    {ρ r:ℝ}(hr:0<r)(hr1:r<1)(hρr:ρ<r^d)
    (hCut:∀z∈closure L.U,‖L.target.ψ z‖≤ρ):
    fill L⊆L.source.φ ''ball (0:ℂ) r:=by
  intro z hz
  have hzU:z∈L.U:=fill_sub_source L hz
  have hGz: G z∈L.U:=fill_sub_source L (actual_frame_fill_forward L hz)
  let w:=L.source.ψ z
  have hw:w∈ball (0:ℂ) 1:=L.source.ψb.mapsTo hzU
  have hwz:L.source.φ w=z:=L.source.left _ hzU
  have hGval:G z=L.target.φ (L.ω*w^d):=by rw[←hwz,L.power _ hw]
  have hωD:L.ω*w^d∈ball (0:ℂ) 1:=by
    rw[mem_ball_zero_iff,norm_mul,L.phase,one_mul,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw) hd.ne'
  have hP:‖w‖^d≤ρ:=by
    have he:=hCut (G z) (subset_closure hGz)
    rw[hGval,L.target.right _ hωD,norm_mul,L.phase,one_mul,norm_pow] at he
    exact he
  have hwR:‖w‖<r:=by
    by_contra! h
    exact (not_le_of_gt hρr) ((pow_le_pow_left₀ hr.le h d).trans hP)
  exact ⟨w,mem_ball_zero_iff.2 hwR,hwz⟩
end GeneralMultibrot.ActualPrimitiveCompactFrameInnerCore
