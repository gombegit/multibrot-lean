/- Analytic local model multiplier on the genuine nonzero attracting
fixed-point component. In particular the model multiplier cannot
jump when the real center-to-cusp corridor label varies locally. -/
module
public import GeneralMultibrot.ActualPrimitiveAnalyticGraph
public import GeneralMultibrot.ActualPrimitiveNoncenterMultiplierGraph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveAnalyticGraph
namespace GeneralMultibrot.ActualPrimitiveModelAttractingFixedBranch
set_option maxHeartbeats 2000000

theorem actual_model_attracting_fixed_branch {d:ℕ}(hd:2≤d){y w:ℂ}
    (hw:criticalIter d y w=w)(hw0:w≠0)
    (hAtt:‖(d:ℂ)*w^(d-1)‖<1):
    ∃ζ μ:ℂ→ℂ,AnalyticAt ℂ ζ y∧ζ y=w∧AnalyticAt ℂ μ y∧
      (∀b,μ b=(d:ℂ)*(ζ b)^(d-1))∧
      (∀ᶠ b in 𝓝 y,criticalIter d b (ζ b)=ζ b∧ζ b≠0∧‖μ b‖<1):=by
  let F(t:ℂ × ℂ):ℂ:=t.2^d+t.1-t.2
  have hF:AnalyticAt ℂ F (y,w):=by
    dsimp[F]
    exact ((analyticAt_snd.pow _).add analyticAt_fst).sub analyticAt_snd
  have hF0:F (y,w)=0:=by
    change w^d+y-w=0
    exact sub_eq_zero.2 hw
  have hLine:HasDerivAt (fun v:ℂ=>(y,v)) (0,1) w:=
    (hasDerivAt_const w y).prodMk (hasDerivAt_id w)
  have hD:HasDerivAt (fun v:ℂ=>F (y,v)) ((d:ℂ)*w^(d-1)-1) w:=by
    dsimp[F]
    exact (((hasDerivAt_pow d w).add_const y).sub (hasDerivAt_id w))
  have hND:fderiv ℂ F (y,w) (0,1)≠0:=by
    rw[(hF.differentiableAt.hasFDerivAt.comp_hasDerivAt w hLine).unique hD]
    intro he
    rw [sub_eq_zero.1 he,norm_one] at hAtt
    exact lt_irrefl _ hAtt
  obtain ⟨ζ,hζ,hζ0,hGraph⟩:=impl hF hF0 hND
  let μ(b:ℂ):ℂ:=(d:ℂ)*(ζ b)^(d-1)
  have hμ:AnalyticAt ℂ μ y:=analyticAt_const.mul (hζ.pow _)
  have hζT:Tendsto (fun b=>(b,ζ b)) (𝓝 y) (𝓝 (y,w)):=by
    rw[←hζ0]
    exact (continuousAt_id.prodMk hζ.continuousAt).tendsto
  have hζN:∀ᶠ b in 𝓝 y,ζ b≠0:=hζ.continuousAt.eventually_ne (show ζ y≠0 from by rwa [hζ0])
  have hμAtt:∀ᶠ b in 𝓝 y,‖μ b‖<1:=by
    have he:‖μ y‖<1:=by simpa[μ,hζ0] using hAtt
    exact (hμ.continuousAt.norm.tendsto).eventually_mem (Iio_mem_nhds he)
  refine ⟨ζ,μ,hζ,hζ0,hμ,fun _=>rfl,?_⟩
  filter_upwards[hζT.eventually hGraph,hζN,hμAtt] with b hb hbN hbAtt
  exact ⟨sub_eq_zero.1 (hb.2 rfl),hbN,hbAtt⟩

end GeneralMultibrot.ActualPrimitiveModelAttractingFixedBranch
