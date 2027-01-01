/- The sequential Cauchy estimate implies genuinely uniform transverse
control on a fixed Banach ball, not a compactness assumption on that ball. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingScalarTransverse
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open GeneralMultibrot.ActualPrimitiveMovingScalarTransverse
namespace GeneralMultibrot.ActualPrimitiveMovingScalarUniformTransverse
set_option autoImplicit false

theorem actual_moving_scalar_uniform_transverse
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    {p₀:E}{r B:ℝ}(hr:0<r)(hB:0≤B)
    {f:ℕ→E→ℂ}{g:E→ℂ}
    (hf:∀j,DifferentiableOn ℂ (f j) (ball p₀ r))
    (hBound:∀j p,p∈ball p₀ r→‖f j p‖≤B)
    (hg:DifferentiableOn ℂ g (ball p₀ r))
    (hPt:∀p∈ball p₀ r,Tendsto (fun j=>f j p) atTop (𝓝 (g p)))
    {v:E}{ε:ℝ}(hε:0<ε):
    ∃ R:ℝ,0<R∧R≤r∧
      ∀ᶠ j in atTop,∀q∈ball p₀ R,
        ‖fderiv ℂ (f j) q v-fderiv ℂ g p₀ v‖<ε:=by
  let Dfun:ℕ × E→ℂ:=fun w=>fderiv ℂ (f w.1) w.2 v
  have hLim:Tendsto Dfun (atTop×ˢ𝓝 p₀) (𝓝 (fderiv ℂ g p₀ v)):=by
    by_contra hn
    obtain ⟨U,hU,hbad⟩:=not_tendsto_iff_exists_frequently_notMem.1 hn
    obtain ⟨q,hq,hbadq⟩:=exists_seq_forall_of_frequently hbad
    obtain ⟨hq1,hq2⟩:=tendsto_prod_iff'.1 hq
    have hseq:=actual_moving_scalar_transverse hr hB
      (f:=fun j=>f (q j).1) (g:=g)
      (fun j=>hf _) (fun j p hp=>hBound _ _ hp) hg
      (fun p hp=>(hPt p hp).comp hq1) hq2 (v:=v)
    have he:∀ᶠ j in atTop,Dfun (q j)∈U:=hseq.eventually_mem hU
    exact (he.and (Eventually.of_forall hbadq)).exists.elim (fun _ h=>h.2 h.1)
  have hClose:∀ᶠ q in (atTop:Filter ℕ)×ˢ𝓝 p₀,
      ‖Dfun q-fderiv ℂ g p₀ v‖<ε:=by
    simpa [dist_eq_norm] using hLim.eventually_mem (ball_mem_nhds _ hε)
  obtain ⟨P,hP,Q,hQ,hClose'⟩:=eventually_prod_iff.1 hClose
  obtain ⟨R,hR,hRQ⟩:=Metric.eventually_nhds_iff_ball.1 hQ
  refine ⟨min R r,lt_min hR hr,min_le_right _ _,?_⟩
  filter_upwards[hP] with j hj
  intro q hq
  exact hClose' hj (hRQ q (ball_subset_ball (min_le_left _ _) hq))
end GeneralMultibrot.ActualPrimitiveMovingScalarUniformTransverse
