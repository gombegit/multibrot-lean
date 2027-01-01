/- Exact coordinate version of the Side.root condition.
A chart calibrated by θ/r0 outside an ordinary radius no
larger than its rim has its χ-radius-R ball within the actual
ordinary radius R*r0. The fixed bounded root host provides
one Green upper bound, hence one δ0 for both the root field
and all untouched high connectors. -/
module
public import GeneralMultibrot.ActualPhaseAB10TowerCollars
@[expose] public section
noncomputable section
open Set Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

theorem actual_calibrated_chart_ball_inside_round_collar
    {K:Set ℂ}{θ:ℂ→ℂ}(χ:ℂ≃ₜℂ){r₀ r R:ℝ}
    (hr:0<r)(hR:1<R)(hr₀:r₀≤r)
    (hχ:∀z∉K,r₀≤‖θ z‖→χ z=θ z/(r:ℂ)):
    {z|‖χ z‖<R}⊆roundInside K θ (R*r):=by
  intro z hz
  by_cases h:z∈K
  · exact Or.inl h
  · refine Or.inr ⟨h,?_⟩
    by_cases hn:r₀≤‖θ z‖
    · have H:‖θ z‖/r<R:=by
        have hz':‖χ z‖<R:=hz
        rwa[hχ z h hn,norm_div,norm_real,Real.norm_of_nonneg hr.le] at hz'
      exact (div_lt_iff₀ hr).1 H
    · exact ((lt_of_not_ge hn).trans_le hr₀).trans (by nlinarith[mul_pos (sub_pos.2 hR) hr])

theorem actual_root_bounded_host_green_high_cutoff
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R₀ γ:ℝ}
    (T:Tower hd c b B)(M:Metrics T δ R₀ γ)(i₀:Fin (T.p 0))
    (δ₀:ℝ):
    ∃H:ℝ,0<H∧δ₀≤H∧∀z∈M.D 0 i₀,greenPotential d c z<H:=by
  have hCompact:IsCompact (closure (M.D 0 i₀)):=
    isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure,(M.jordan 0 i₀).1.isBounded.closure⟩
  have hCont:Continuous (greenPotential d c):=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  obtain ⟨m,hm⟩:=(hCompact.image hCont).bddAbove
  let H:=max 0 (max δ₀ m)+1
  have hH:0<H:=by dsimp[H];have e:=le_max_left (0:ℝ) (max δ₀ m);linarith
  have hδH:δ₀≤H:=by dsimp[H];have e:δ₀≤max 0 (max δ₀ m):=(le_max_left δ₀ m).trans (le_max_right _ _);linarith
  have hmH:m<H:=by dsimp[H];have e:m≤max 0 (max δ₀ m):=(le_max_right δ₀ m).trans (le_max_right _ _);linarith
  exact ⟨H,hH,hδH,fun z hz=>(hm (mem_image_of_mem _ (subset_closure hz))).trans_lt hmH⟩

theorem actual_root_chart_green_bound_from_same_host
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R₀ γ:ℝ}
    (T:Tower hd c b B)(M:Metrics T δ R₀ γ)(i₀:Fin (T.p 0))
    (χ:ℂ≃ₜℂ){r₀ r R H:ℝ}(hr:0<r)(hR:1<R)(hCal:r₀≤r)
    (hχ:∀z∉T.K 0 i₀,r₀≤‖T.θ 0 i₀ z‖→χ z=T.θ 0 i₀ z/(r:ℂ))
    (hCollar:roundInside (T.K 0 i₀) (T.θ 0 i₀) (R*r)⊆M.D 0 i₀)
    (hBound:∀z∈M.D 0 i₀,greenPotential d c z<H):
    ∀z,‖χ z‖<R→ greenPotential d c z<H:=
  fun z hz=>hBound z (hCollar (actual_calibrated_chart_ball_inside_round_collar χ hr hR hCal hχ hz))

end GeneralMultibrot.ActualNormalizedFilledEnd
