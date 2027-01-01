/-  Uniform Side.size from actual diameter nesting, ordinary
exterior radius upper bound, and the literal χ sphere's
frontier diameter. The constants depend on fixed stride l,
not the level, absolute period, or access. -/
module
public import GeneralMultibrot.ActualB13SideHeightMargins
public import GeneralMultibrot.ActualPhaseABoundedDescendantMetrics
public import GeneralMultibrot.ActualExteriorScaleUpper
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.DiamFrontier
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric Bornology
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPhaseAB10 (orbitMark)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4500000

theorem actual_chart_sphere_diameter_dominates {K:Set ℂ}(χ:ℂ≃ₜℂ)
    {ρ:ℝ}(hρ:0<ρ)(hK:K⊆{z|‖χ z‖<ρ}):
    Metric.diam K≤Metric.diam {z:ℂ|‖χ z‖=ρ}:=by
  let U: Set ℂ:={z|‖χ z‖<ρ}
  have hU:U=χ ⁻¹' ball (0:ℂ) ρ:=by ext z; simp[U,mem_ball_zero_iff]
  have hB:U⊆χ.symm '' closedBall (0:ℂ) ρ:=by
    intro z hz
    exact ⟨χ z,mem_closedBall_zero_iff.2 (show ‖χ z‖<ρ from hz).le,χ.symm_apply_apply z⟩
  have hUb:IsBounded U:=((isCompact_closedBall (0:ℂ) ρ).image χ.symm.continuous).isBounded.subset hB
  have hF:frontier U={z:ℂ|‖χ z‖=ρ}:=by
    rw[hU,←χ.preimage_frontier,frontier_ball _ hρ.ne']
    ext z
    simp[mem_sphere_zero_iff_norm]
  exact (Metric.diam_mono hK hUb).trans (hF ▸ TauCeti.diam_le_diam_frontier hUb)

theorem actual_ordinary_collar_extent {K:Set ℂ}{φ θ:ℂ→ℂ}
    (hK:IsCompact K)(hKn:K.Nontrivial)(E:ExteriorPair K φ θ)
    {x:ℂ}(hx:x∈K){R:ℝ}(hR:1≤R):
    ∀z∈roundInside K θ R,dist z x≤R*Metric.diam K:=by
  have hD:0<Metric.diam K:=Metric.diam_pos hKn hK.isBounded
  have hBall:K⊆closedBall x (Metric.diam K):=fun z hz=>
    mem_closedBall.2 (Metric.dist_le_diam_of_mem hK.isBounded hz hx)
  intro z hz
  rcases hz with hz|hz
  · exact (Metric.dist_le_diam_of_mem hK.isBounded hz hx).trans
      (le_mul_of_one_le_left hD.le hR)
  · have H:=actual_exterior_radius_upper hK E hD hBall (E.theta_maps hz.1)
    rw[E.right _ hz.1] at H
    exact H.trans (by rw[mul_comm R];gcongr;exact hz.2.le)

theorem actual_side_uniform_size_geometry
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R₀ γ:ℝ}(T:Tower hd c b B)
    (M:Metrics T δ R₀ γ)(hc:c∈RepellingInfinite d)(hδ:0<δ)
    (χ:∀n i,ℂ≃ₜℂ)(l:ℕ){r Λ Rχ c₁:ℝ}(hr:1<r)(hΛ:0<Λ)
    (hR:1≤Rχ*(r/Λ))(hc₁:0<c₁)
    (hParK:∀n i,T.K n i⊆{z|‖χ n i z‖<1/Λ})
    (hChildK:∀n i,T.K n i⊆{z|‖χ n i z‖<1})
    (hOuter:∀n i,{z:ℂ|‖χ n i z‖<r/Λ}=
      roundInside (T.K n i) (T.θ n i) (Rχ*(r/Λ))):
    ∃Rsize:ℝ,0<Rsize∧∀n (i:Fin (T.p n)),∃x:ℂ,∃D:ℝ,0<D∧
      (∀z,Λ*‖χ n i z‖<r→‖z-x‖<Rsize*D)∧
      D/Rsize≤Metric.diam {z:ℂ|Λ*‖χ n i z‖=1}∧
      (∀v:Fin (T.p (n+l)),T.residue n l v 0=i→
        D/Rsize≤Metric.diam {z:ℂ|‖χ (n+l) v z‖=1})∧
      ∀j:Fin (T.q n),D/Rsize≤c₁*Metric.diam (T.K (n+1) (T.child n i j)):=by
  let S:=1+Rχ*(r/Λ)+(δ^l)⁻¹+(c₁*δ)⁻¹
  have hs:0<S:=by dsimp[S];positivity
  have hS1:1≤S:=by
    dsimp[S]
    linarith [show 0≤(δ^l)⁻¹ by positivity, show 0≤(c₁*δ)⁻¹ by positivity]
  have hSL:(δ^l)⁻¹≤S:=by
    dsimp[S]
    linarith [show 0≤(c₁*δ)⁻¹ by positivity]
  have hSC:(c₁*δ)⁻¹≤S:=by
    dsimp[S]
    linarith [show 0≤(δ^l)⁻¹ by positivity]
  have hSO:Rχ*(r/Λ)<S:=by
    dsimp[S]
    have h1:0≤(δ^l)⁻¹:=by positivity
    have h2:0≤(c₁*δ)⁻¹:=by positivity
    linarith
  have hL:1/S≤δ^l:=
    (one_div_le hs (by positivity)).2 (by simpa [one_div] using hSL)
  have hC:1/S≤c₁*δ:=
    (one_div_le hs (by positivity)).2 (by simpa [one_div] using hSC)
  refine ⟨S,hs,?_⟩
  intro n i
  let K:=T.K n i
  let D:=Metric.diam K
  let x:=orbitMark T n i
  have hGeo:=T.flower_geometry hc n i
  have hx:x∈K:=GeneralMultibrot.ActualPhaseAB10.actual_orbit_mark_mem_tower_flower T n i
  have hD:0<D:=Metric.diam_pos hGeo.2.2.2 hGeo.1.isBounded
  refine ⟨x,D,hD,?_,?_,?_,?_⟩
  · intro z hz
    have hχ:‖χ n i z‖<r/Λ:=(lt_div_iff₀ hΛ).2 (by simpa only[mul_comm] using hz)
    have hz':z∈roundInside K (T.θ n i) (Rχ*(r/Λ)):=hOuter n i ▸ hχ
    have H:=actual_ordinary_collar_extent hGeo.1 hGeo.2.2.2 (T.exterior n i) hx hR z hz'
    rw[←dist_eq_norm]
    exact H.trans_lt (mul_lt_mul_of_pos_right hSO hD)
  · have H:=actual_chart_sphere_diameter_dominates (χ n i) (one_div_pos.2 hΛ) (hParK n i)
    have hEq:{z:ℂ|Λ*‖χ n i z‖=1}={z:ℂ|‖χ n i z‖=1/Λ}:=by
      ext z; simp only[mem_setOf_eq]
      rw[eq_div_iff hΛ.ne',mul_comm]
    rw[hEq]
    exact (div_le_self hD.le hS1).trans H
  · intro v hv
    have hDesc:δ^l*D≤Metric.diam (T.K (n+l) v):=by
      simpa only[hv,D,K] using (M.actual_residue_descendant_nesting hδ.le n l v).2
    have hBound:=actual_chart_sphere_diameter_dominates (χ (n+l) v) one_pos (hChildK _ _)
    have h:D/S≤δ^l*D:=by
      simpa only[mul_one_div,mul_comm D (δ^l)] using (mul_le_mul_of_nonneg_left hL hD.le)
    exact h.trans (hDesc.trans hBound)
  · intro j
    have hDesc:=M.diamLower n i j
    have h:D/S≤c₁*(δ*D):=by
      have H:=mul_le_mul_of_nonneg_left hC hD.le
      rw[mul_one_div,show D*(c₁*δ)=c₁*(δ*D) by ring] at H
      exact H
    exact h.trans (mul_le_mul_of_nonneg_left hDesc hc₁.le)

end GeneralMultibrot.ActualNormalizedFilledEnd
