/- Global inverse charts of the moving target disks, uniformly chosen
after restricting to the true neighborhood of the reference center.
No global convergence of their extensions is required. -/
module
public import GeneralMultibrot.ActualGRTargetChartGlobal
public import GeneralMultibrot.ActualGRFixedChartMotion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualGRFixedChartMotion
open GeneralMultibrot.ActualGRTargetChartGlobal GeneralMultibrot.ActualBasinBlaschke
namespace GeneralMultibrot.ActualPrimitiveMovingTargetGlobalCharts
set_option maxHeartbeats 2100000

theorem actual_moving_target_global_charts {d p:ℕ}{c₀:ℂ}{V:Set ℂ}
    (hV:IsOpen V)(hVb:IsBounded V)(D:DiskCoordinates V (orbitPoint d c₀ 0 p))
    {c:ℕ→ℂ}(hc:Tendsto c atTop (𝓝 c₀))(hf:∀j,orbitPoint d (c j) 0 p∈V)
    {t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
    ∃Δ≥1, (∃T₀:ℂ≃ₜℂ,∃b₀:BeltramiCoeff,IsQCAnalytic T₀ b₀∧b₀.K≤Δ∧
      ∀z∈closedBall (0:ℂ) t,T₀ z=D.φ z)∧
      ∀ᶠ j in atTop,∃T:ℂ≃ₜℂ,∃b:BeltramiCoeff,
        IsQCAnalytic T b∧b.K≤Δ∧
        ∀z∈closedBall (0:ℂ) t,T z=(recenterDiskCoordinates D (hf j)).φ z:=by
  obtain ⟨Δ,hΔ,hQ⟩:=actual_uniform_global_target_inverse D hVb ht
  have hb:orbitPoint d c₀ 0 p∈V:=by
    rw[←D.φ0];exact D.φb.mapsTo (mem_ball_self one_pos)
  have hOrbit:ContinuousAt (fun c:ℂ=>orbitPoint d c 0 p) c₀:=
    (continuous_orbitPoint_joint d p).continuousAt.comp (continuous_id.continuousAt.prodMk continuousAt_const)
  have hv:ContinuousAt (D.ψ ∘ fun a:ℂ=>orbitPoint d a 0 p) c₀:=
    ContinuousAt.comp (g:=D.ψ) (f:=fun a:ℂ=>orbitPoint d a 0 p) (x:=c₀)
      (D.ψd.continuousOn.continuousAt (hV.mem_nhds hb)) hOrbit
  have hvLim:Tendsto (fun j=>D.ψ (orbitPoint d (c j) 0 p)) atTop (𝓝 0):=by
    change Tendsto ((D.ψ ∘ fun a:ℂ=>orbitPoint d a 0 p) ∘ c) atTop (𝓝 0)
    have he:=hv.tendsto.comp hc
    change Tendsto ((D.ψ ∘ fun a:ℂ=>orbitPoint d a 0 p) ∘ c) atTop (𝓝 (D.ψ (orbitPoint d c₀ 0 p))) at he
    rwa[D.ψ0] at he
  obtain ⟨_,T₀,b₀,hQc,hQcK,hForm₀⟩:=mem_of_mem_nhds hQ
  refine ⟨Δ,hΔ,⟨T₀,b₀,hQc,hQcK,?_⟩,?_⟩
  · intro z hz
    simpa[ActualBasinBlaschke.m] using hForm₀ z hz
  · filter_upwards[hvLim.eventually hQ] with j hj
    obtain ⟨_,T,b,hT,hK,hForm⟩:=hj
    exact ⟨T,b,hT,hK,hForm⟩

end GeneralMultibrot.ActualPrimitiveMovingTargetGlobalCharts
