/- Quantitative frame input for ONE genuine framed return. No
uniformity over an arbitrary frame family is claimed or needed for
a local scalar seed. -/
module
public import GeneralMultibrot.FramedUnicriticalGerm
public import GeneralMultibrot.ProperExterior
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.FramedUnicriticalGerm
namespace GeneralMultibrot.ActualPrimitiveSingleFrameBounds
set_option maxHeartbeats 2100000

theorem actual_single_frame_bounds {d:ℕ}(hd:0<d){g:ℂ→ℂ}(L:Frame d g):
    ∃ρ σ b M:ℝ,0≤ρ∧(1:ℝ)/2<σ∧σ<1∧ρ<σ^d∧0<b∧0<M∧
      (∀z∈closure L.U,‖L.target.ψ z‖≤ρ)∧
      b≤‖deriv L.source.φ 0‖∧
      ∀z∈closedBall (0:ℂ) (1/2),‖deriv L.target.φ z‖≤M:=by
  have hU0:(0:ℂ)∈L.U:=by rw[←L.source.φ0];exact L.source.φb.mapsTo (mem_ball_self one_pos)
  obtain ⟨u,hu,huMax⟩:=L.compact.exists_isMaxOn ⟨0,subset_closure hU0⟩
    (L.target.ψd.continuousOn.norm.mono L.strict)
  let ρ:ℝ:=‖L.target.ψ u‖
  have hρ:0≤ρ:=norm_nonneg _
  have hρ1:ρ<1:=mem_ball_zero_iff.1 (L.target.ψb.mapsTo (L.strict hu))
  have hPow:∀ᶠ t:ℝ in 𝓝 1,ρ<t^d:=
    ((continuous_id.pow d).continuousAt : ContinuousAt (fun t:ℝ=>t^d) 1).tendsto.eventually
      (Ioi_mem_nhds (by simpa using hρ1))
  obtain ⟨δ,hδ,hδP⟩:=Metric.eventually_nhds_iff_ball.1 hPow
  let η:=min (δ/2) (1/4:ℝ)
  have hη:0<η:=lt_min (half_pos hδ) (by norm_num)
  let σ:=1-η
  have hσ0:(1:ℝ)/2<σ:=by dsimp[σ,η];linarith[min_le_right (δ/2) (1/4:ℝ)]
  have hσ1:σ<1:=by dsimp[σ];linarith
  have hσδ:σ∈ball (1:ℝ) δ:=by
    rw[mem_ball,Real.dist_eq]
    change |1-η-1|<δ
    rw[show 1-η-1 = -η by ring,abs_neg,abs_of_pos hη]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hbD:deriv L.source.φ 0≠0:=ProperExterior.deriv_ne_zero_of_injOn
    isOpen_ball L.source.φd L.source.φb.injOn (mem_ball_self one_pos)
  let b:=‖deriv L.source.φ 0‖
  have hb:0<b:=norm_pos_iff.2 hbD
  have hTc:ContinuousOn (fun z=>‖deriv L.target.φ z‖) (closedBall (0:ℂ) (1/2)) :=
    (((L.target.φd.analyticOnNhd isOpen_ball).deriv.continuousOn).norm).mono
      (closedBall_subset_ball (by norm_num))
  obtain ⟨z,hz,hzMax⟩:=(isCompact_closedBall (0:ℂ) (1/2)).exists_isMaxOn
    ⟨0,mem_closedBall_self (by norm_num)⟩ hTc
  let M:=‖deriv L.target.φ z‖+1
  have hM:0<M:=by dsimp[M];positivity
  refine ⟨ρ,σ,b,M,hρ,hσ0,hσ1,hδP σ hσδ,hb,hM,?_,le_rfl,?_⟩
  · intro w hw
    exact huMax hw
  · intro w hw
    have h:=hzMax hw
    exact h.trans (le_add_of_nonneg_right zero_le_one)

end GeneralMultibrot.ActualPrimitiveSingleFrameBounds
