/- Nontangential uniqueness for the genuine bounded Fatou chart
in a local linearizing half-plane coordinate. The Montel argument
does not use local connectivity or a global boundary map. -/
module
public import GeneralMultibrot.UnboundedActualSiblingBoundaryMark
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedSiblingAngularAccess
open UnboundedPLYLin
set_option maxHeartbeats 1800000

theorem inward_angular_sequence {L ψ:ℂ→ℂ} {z:ℂ}
    (hL:AnalyticAt ℂ L 0)
    (hIn:∀ᶠ w:ℂ in 𝓝 0,w.im<0→L w∈ball (0:ℂ) 1)
    (hψ:DifferentiableOn ℂ ψ (ball 0 1))
    {B:ℝ} (hBound:∀w∈ball (0:ℂ) 1,‖ψ w‖≤B)
    (hLand:Tendsto (fun t:ℝ=>ψ (L (-I*(t:ℂ)))) (𝓝[>] (0:ℝ)) (𝓝 z))
    {s:ℕ→ℝ} (hs:∀ j,0<s j) (hs0:Tendsto s atTop (𝓝 0))
    {v:ℂ} (hv:v.im<0):
    Tendsto (fun j=>ψ (L ((s j:ℂ)*v))) atTop (𝓝 z) := by
  let U:Set ℂ:={w|w.im<0}
  have hU:IsOpen U:=isOpen_lt continuous_im continuous_const
  have hConv:Convex ℝ U:=by
    change Convex ℝ (imLm ⁻¹' Iio 0)
    exact (convex_Iio 0).linear_preimage imLm
  let F:ℕ→ℂ→ℂ:=fun j w=>ψ (L ((s j:ℂ)*w))
  obtain ⟨δ,hδ,hN⟩:=Metric.eventually_nhds_iff_ball.1 (hL.eventually_analyticAt.and hIn)
  have hLoc:∀ x∈U,∃ r>0,∃ B:ℝ,∀ᶠ j in atTop,
      DifferentiableOn ℂ (F j) (ball x r) ∧ ∀ w∈ball x r,‖F j w‖≤B := by
    intro x hx
    obtain ⟨r,hr,hSub⟩:=Metric.isOpen_iff.1 hU x hx
    let C:ℝ:=‖x‖+r
    have hC:0<C:=by dsimp [C];positivity
    refine ⟨r,hr,B,?_⟩
    filter_upwards [hs0.eventually_lt_const (div_pos hδ hC)] with j hj
    have hNear(w:ℂ)(hw:w∈ball x r):((s j:ℂ)*w)∈ball 0 δ:=by
      rw [mem_ball_iff_norm] at hw
      have hn:=norm_add_le (w-x) x
      rw [sub_add_cancel] at hn
      have hW:‖w‖<C:=by dsimp [C];linarith
      rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hs j).le]
      exact (mul_lt_mul_of_pos_left hW (hs j)).trans ((lt_div_iff₀ hC).1 hj)
    have hInside(w:ℂ)(hw:w∈ball x r):L ((s j:ℂ)*w)∈ball 0 1:=by
      have hNeg:w.im<0:=hSub hw
      exact (hN _ (hNear w hw)).2 (by simp [Complex.mul_im];exact mul_neg_of_pos_of_neg (hs j) hNeg)
    refine ⟨hψ.comp ?_ hInside,fun w hw=>hBound _ (hInside w hw)⟩
    intro w hw
    exact (((hN _ (hNear w hw)).1.differentiableAt.comp w
      (show DifferentiableAt ℂ (fun y:ℂ=>(s j:ℂ)*y) w by fun_prop))).differentiableWithinAt
  let S:Set ℂ:={w|∃ a:ℝ,0<a∧w= -I*(a:ℂ)}
  have hFreq:∃ᶠ x in 𝓝[≠] (-I:ℂ),x∈S:=by
    let a:ℕ→ℝ:=fun j=>1+1/((j:ℝ)+1)
    have ha:Tendsto a atTop (𝓝 1):=by simpa [a] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1:ℝ)
    have hAC:Tendsto (fun j=> -I*(a j:ℂ)) atTop (𝓝 (-I:ℂ)):=by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp ha).const_mul (-I)
    have hNe:∀ j,-I*(a j:ℂ)≠-I:=by
      intro j he
      have h:=congrArg Complex.im he
      simp at h
      dsimp [a] at h
      linarith [show 0<(1:ℝ)/((j:ℝ)+1) by positivity]
    have hAC':Tendsto (fun j=> -I*(a j:ℂ)) atTop (𝓝[≠] (-I:ℂ)):=tendsto_nhdsWithin_iff.2 ⟨hAC,Eventually.of_forall hNe⟩
    exact hAC'.frequently (Frequently.of_forall fun j=>⟨a j,by dsimp [a];positivity,rfl⟩)
  have hOn:∀ x∈S,Tendsto (fun j=>F j x) atTop (𝓝 z):=by
    rintro x ⟨a,ha,rfl⟩
    have hT:Tendsto (fun j=>s j*a) atTop (𝓝[>] (0:ℝ)):=tendsto_nhdsWithin_iff.2
      ⟨by simpa using hs0.mul_const a,Eventually.of_forall fun j=>mul_pos (hs j) ha⟩
    apply (hLand.comp hT).congr'
    filter_upwards [] with j
    change ψ (L (-I*((s j*a:ℝ):ℂ)))=ψ (L ((s j:ℂ)*(-I*(a:ℂ))))
    push_cast
    congr 2
    ring
  have hLim:=tendstoLocallyUniformlyOn_const hU hConv.isPreconnected hLoc
    (x₀:=(-I:ℂ)) (by simp [U]) hFreq hOn
  exact hLim.tendsto_at hv

end GeneralMultibrot.UnboundedSiblingAngularAccess
