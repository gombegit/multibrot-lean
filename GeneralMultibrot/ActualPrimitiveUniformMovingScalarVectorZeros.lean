/- Fixed uniform ball for the moved analytic vector residual. The
canonical fixed-label scalar is only used at ONE genuine seed; it
does not need joint analyticity in the varying model parameter. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingScalarUniformTransverse
public import GeneralMultibrot.ActualPrimitiveScalarGraphVectorIdentity
public import GeneralMultibrot.ActualPrimitiveBanachAnalyticOneWayDivision
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open GeneralMultibrot.ActualPrimitiveMovingScalarUniformTransverse
open GeneralMultibrot.ActualPrimitiveScalarGraphVectorIdentity
open GeneralMultibrot.ActualPrimitiveBanachAnalyticOneWayDivision
open GeneralMultibrot.ActualPrimitiveJointHolomorphicSeries
namespace GeneralMultibrot.ActualPrimitiveUniformMovingScalarVectorZeros
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {E F:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]
    [NormedAddCommGroup F][NormedSpace ℂ F]

theorem actual_moving_scalar_vector_zero_uniform
    {p₀:E}{r B:ℝ}(hr:0<r)(hB:0≤B)
    {R:ℕ→E→F}{α:F→L[ℂ]ℂ}
    {g:E→ℂ}(hg:AnalyticOnNhd ℂ g (ball p₀ r))(hg0:g p₀=0)
    (hR:∀j,AnalyticOnNhd ℂ (R j) (ball p₀ r))
    (hBound:∀j q,q∈ball p₀ r→‖α (R j q)‖≤B)
    (hPt:∀q∈ball p₀ r,Tendsto (fun j=>α (R j q)) atTop (𝓝 (g q)))
    {v:E}(hv:fderiv ℂ g p₀ v≠0)
    {b:ℕ→E}(hb:Tendsto b atTop (𝓝 p₀))
    (hCanonical:∀ᶠ j in atTop,∃Fj:E→ℂ,
      AnalyticAt ℂ Fj (b j)∧Fj (b j)=0∧fderiv ℂ Fj (b j)≠0∧
      (∀ᶠ q in 𝓝 (b j),Fj q=0→R j q=0)):
    ∃ρ:ℝ,0<ρ∧ρ≤r∧
      ∀ᶠ j in atTop,∀q∈ball p₀ ρ,(α (R j q)=0↔R j q=0):=by
  let f:ℕ→E→ℂ:=fun j q=>α (R j q)
  let a:=fderiv ℂ g p₀ v
  have ha:a≠0:=hv
  have hap:0<‖a‖:=norm_pos_iff.2 ha
  have hf:∀j,AnalyticOnNhd ℂ (f j) (ball p₀ r):=
    fun j q hq=>(α.analyticAt _).comp (hR j q hq)
  obtain ⟨s,hs,hsr,hU⟩:=actual_moving_scalar_uniform_transverse hr hB
    (fun j=>(hf j).differentiableOn) hBound hg.differentiableOn hPt (v:=v)
    (ε:=‖a‖/4) (by positivity)
  let s':ℝ:=min s (r/2)
  have hs':0<s':=lt_min hs (half_pos hr)
  have hs's:s'≤s:=min_le_left _ _
  have hs'r:s'≤r/2:=min_le_right _ _
  let t:ℝ:=s'/(4*(‖v‖+1))
  have ht:0<t:=by dsimp[t];positivity
  have htv:t*‖v‖<s'/4:=by
    dsimp[t]
    have hpos:0<4*(‖v‖+1):=by positivity
    rw[div_mul_eq_mul_div,div_lt_iff₀ hpos]
    nlinarith[norm_nonneg v]
  let C:ℝ:=2*B/(r/2)
  have hC:0≤C:=by dsimp[C];positivity
  let ρ:ℝ:=min (s'/4) (‖a‖*t/(32*(C+1)))
  have hρ:0<ρ:=by dsimp[ρ];positivity
  have hρs:ρ≤s'/4:=min_le_left _ _
  have hρr:ρ≤r:=by linarith
  have hρC:ρ*C<‖a‖*t/16:=by
    have hle:ρ≤‖a‖*t/(32*(C+1)):=min_le_right _ _
    have hpos:0<32*(C+1):=by positivity
    have hp:ρ*(32*(C+1))≤‖a‖*t:=(le_div_iff₀ hpos).1 hle
    nlinarith[mul_nonneg hρ.le hC,mul_pos hap ht]
  have hRoom(q:E)(hq:q∈ball p₀ (r/2)):ball q (r/2)⊆ball p₀ r:=by
    intro z hz
    exact mem_ball.2 ((dist_triangle z q p₀).trans_lt
      (by linarith[mem_ball.1 hz,mem_ball.1 hq]))
  have hLip(j:ℕ)(x:E)(hx:x∈ball p₀ (r/2)):‖f j x-f j p₀‖≤C*‖x-p₀‖:=
    (convex_ball p₀ (r/2)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz=>(hf j _ (ball_subset_ball (by linarith) hz)).differentiableAt)
      (fun z hz=>actual_fderiv_norm_bound isOpen_ball (hf j).differentiableOn (half_pos hr) hB
        (hRoom z hz) (fun w hw=>hBound j w (hRoom z hz hw)))
      (mem_ball_self (half_pos hr)) hx
  have hCenter:∀ᶠ j in atTop,‖f j p₀‖<‖a‖*t/16:=by
    have h:=hPt p₀ (mem_ball_self hr)
    rw[hg0] at h
    simpa [dist_eq_norm] using h.eventually_mem (ball_mem_nhds _ (by positivity:0<‖a‖*t/16))
  have hBW:∀q∈ball p₀ ρ,∀l:ℂ,‖l‖≤t→q+l•v∈ball p₀ s':=by
    intro q hq l hl
    rw[mem_ball,dist_eq_norm]
    rw[show q+l•v-p₀=q-p₀+l•v by abel]
    refine (norm_add_le _ _).trans_lt ?_
    rw[norm_smul]
    have hq':‖q-p₀‖<ρ:=by simpa[dist_eq_norm] using mem_ball.1 hq
    have he:=mul_le_mul_of_nonneg_right hl (norm_nonneg v)
    linarith
  have hbNear:∀ᶠ j in atTop,b j∈ball p₀ ρ:=hb.eventually_mem (ball_mem_nhds _ hρ)
  refine ⟨ρ,hρ,hρr,?_⟩
  filter_upwards[hU,hCenter,hbNear,hCanonical] with j hj hcent hbj hcan
  have hHyp:∀q∈ball p₀ s',‖fderiv ℂ (f j) q v-a‖≤‖a‖/4:=
    fun q hq=>(hj q (ball_subset_ball hs's hq)).le
  have hSmall:∀q∈ball p₀ ρ,‖f j q‖<‖a‖*t/8:=by
    intro q hq
    have hqr:=ball_subset_ball (show ρ≤r/2 by linarith) hq
    have hq':‖q-p₀‖<ρ:=by simpa[dist_eq_norm] using mem_ball.1 hq
    have hTri:=norm_add_le (f j q-f j p₀) (f j p₀)
    rw[sub_add_cancel] at hTri
    have hL:=hLip j q hqr
    have hMul:=mul_le_mul_of_nonneg_left hq'.le hC
    nlinarith
  obtain ⟨Fj,hFj,hFj0,hDFj,hLocal⟩:=hcan
  have hSeedR:R j (b j)=0:=hLocal.self_of_nhds hFj0
  have hSeed:f j (b j)=0:=by simp[f,hSeedR]
  have hbW:b j∈ball p₀ s':=ball_subset_ball (by linarith) hbj
  have hDF:fderiv ℂ (f j) (b j)≠0:=by
    intro h0
    have he:=hHyp _ hbW
    simp[h0] at he
    linarith
  obtain ⟨U,hUana,hU0,hUeq⟩:=actual_banach_analytic_one_way_unit hFj
    (hf j _ (ball_subset_ball (by linarith) hbW)) hFj0 hDFj hDF
    (hLocal.mono fun q hq hqF=>by simp[f,hq hqF])
  have hLocal':∀ᶠ q in 𝓝 (b j),f j q=0→R j q=0:=by
    filter_upwards[hUeq,hUana.continuousAt.eventually_ne hU0,hLocal] with q hEq hUn hq
    intro h0
    rw[hEq] at h0
    exact hq ((mul_eq_zero.1 h0).resolve_left hUn)
  obtain ⟨Λ,hΛ,hGraph⟩:=actual_uniform_transverse_scalar_graph
    isOpen_ball (convex_ball p₀ s') ht
    ((hf j).mono (ball_subset_ball (by linarith)))
    ha hHyp hBW hSmall ⟨b j,hbj,hSeed⟩
  have hAll:=actual_scalar_graph_vector_identity ht
    ((hR j).mono (ball_subset_ball (by linarith))) hΛ hGraph hBW hbj hSeed hLocal'
  intro q hq
  exact ⟨hAll q hq,fun he=>by simp[he]⟩
end GeneralMultibrot.ActualPrimitiveUniformMovingScalarVectorZeros
