/- Actual boundary convergence for arbitrary varying
logarithmic directions in a fixed genuine positive-height
cone. This works along any filter, so it can be applied to
the entire relative homotopy square at a landing endpoint. -/
module
public import GeneralMultibrot.ActualB13UniformAngularLanding
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalBoettcher
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1500000

theorem actual_cone_projection_tendsto {d:ℕ}(hd:2≤d){c u x:ℂ}
    (hc:c∈multibrotSet d)(hu:‖u‖=1)
    (hLand:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 x))
    {ι:Type*}{l:Filter ι}{W:ι→ℂ}{C:ℝ}(hC:0≤C)
    (hLim:Tendsto W l (𝓝 0))
    (hCone:∀ᶠ i in l,0<(W i).re∧‖W i‖≤C*(W i).re):
    Tendsto (fun i=>globalChi d hd c (exp (W i)*u)) l (𝓝 x):=by
  let K:Set ℂ:={z:ℂ|z.re=1∧‖z‖≤C}
  have hK:IsCompact K:=(isCompact_closedBall (0:ℂ) C).of_isClosed_subset
    ((isClosed_eq Complex.continuous_re continuous_const).inter (isClosed_le continuous_norm continuous_const))
    (fun z hz=>mem_closedBall_zero_iff.2 hz.2)
  have hKR:K⊆{z:ℂ|0<z.re}:=by intro z hz;change 0<z.re;rw[hz.1];norm_num
  have hUni:=actual_angular_landing_uniform_compact hd hc hu hLand hK hKR
  have hRe:Tendsto (fun i:ι=>(W i).re) l (𝓝[>]0):=tendsto_nhdsWithin_iff.2 ⟨
    by simpa only[Function.comp_def,Complex.zero_re] using Complex.continuous_re.continuousAt.tendsto.comp hLim,
    hCone.mono fun _ h=>h.1⟩
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards[hCone,hRe.eventually (Metric.tendstoUniformlyOn_iff.1 hUni ε hε)] with i hi hiU
  let t:ℝ:=(W i).re
  let z:=W i/(t:ℂ)
  have ht:0<t:=hi.1
  have hZ:‖z‖≤C:=by dsimp[z];rw[norm_div,norm_real,Real.norm_of_nonneg ht.le];exact (div_le_iff₀ ht).2 hi.2
  have hR:z.re=1:=by rw[show z=((t:ℂ)⁻¹)*W i by dsimp[z];ring,←ofReal_inv,re_ofReal_mul];exact inv_mul_cancel₀ ht.ne'
  have hMul:(t:ℂ)*z=W i:=by dsimp[z];field_simp [show (t:ℂ)≠0 by exact_mod_cast ht.ne']
  have hU:=hiU z ⟨hR,hZ⟩
  rw[hMul] at hU
  simpa only[dist_comm] using hU

end GeneralMultibrot.ActualNormalizedFilledEnd
