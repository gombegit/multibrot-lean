/- Uniform relative height of a marked anchor in a genuine inner
half-funnel, from the exact normalized hole's exterior coordinate.
The ordinary logarithm is taken on the actual end strip, not at a
boundary extension; the checked strip maximum principle suffices. -/
module
public import GeneralMultibrot.ActualOuterHalfFunnelRadius
public import GeneralMultibrot.ActualExteriorInverseScale
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

theorem actual_half_funnel_harmonic_anchor_height {h C u₀:ℝ}(hh:0<h)(hC:0<C)(hu:0<u₀)
    {f:ℂ→ℂ}(hfd:DifferentiableOn ℂ f (S (h/2)))
    (hPos:∀z∈S (h/2),0<(f z).im)
    (hBound:∀z∈S (h/2),(f z).im≤C)
    (hLow:∀η>0,∃δ>0,∀z∈S (h/2),z.im<δ→(f z).im<η)
    {z:ℂ}(hz:z∈S (h/2))(hu₀:u₀≤(f z).im):
    u₀*h/(4*C)≤z.im:=by
  have hMap:MapsTo f (S (h/2)) (S (2*C)):=fun w hw=>⟨hPos _ hw,by linarith [hBound _ hw]⟩
  have H:=actual_strip_low_ratio (half_pos hh) (by positivity :0<2*C) hfd hMap hLow z hz
  have hL:u₀/(2*C)≤z.im/(h/2):=(div_le_div_of_nonneg_right hu₀ (by positivity)).trans H
  have H':u₀/(2*C)*(h/2)≤z.im:=(le_div_iff₀ (half_pos hh)).1 hL
  convert H' using 1 <;> ring

theorem actual_inner_funnel_anchor_height {K Y:Set ℂ}
    (hK:IsCompact K)(hKn:K.Nonempty)(hKD:K⊆ball (0:ℂ) 1)
    (hYD:Y⊆ball (0:ℂ) 1)(hYK:Y⊆Kᶜ)
    {φ θ P:ℂ→ℂ}{h:ℝ}(E:ExteriorPair K φ θ)
    (A:UniversalEnd Y (𝓝ˢ K) θ P h)
    {δ ρ:ℝ}(hδ:0<δ)(hDia:δ≤Metric.diam K)(hρ:1<ρ):
    let C:=Real.log (max 2 (64/δ))
    ∀z∈S (h/2),ρ≤‖θ (P z)‖→Real.log ρ*h/(4*C)≤z.im:=by
  intro C
  have hC:0<C:=Real.log_pos (one_lt_two.trans_le (le_max_left _ _))
  obtain ⟨p,hp⟩:=hKn
  obtain ⟨l,ld,le,lp⟩:=A.log_mark
  let f:ℂ→ℂ:=fun z=>I*l z
  have hh:0<h:=A.af.h_pos
  have hSub:S (h/2)⊆S h:=CanonicalIdeal.half_sub hh
  have hfd:DifferentiableOn ℂ f (S (h/2)):=(ld.mono hSub).const_mul _
  have hIm:∀z∈S (h/2),(f z).im=Real.log ‖θ (P z)‖:=by
    intro z hz
    have hEq:=congrArg norm (le _ (hSub hz))
    rw [norm_exp] at hEq
    rw [←hEq,Real.log_exp]
    simp [f,mul_im]
  have hPos:∀z∈S (h/2),0<(f z).im:=fun z hz=>by
    rw [hIm _ hz]
    exact Real.log_pos (E.theta_maps (hYK (A.af.maps (hSub hz))))
  have hBound:∀z∈S (h/2),(f z).im≤C:=by
    intro z hz
    let w:=P z
    have hwY:w∈Y:=A.af.maps (hSub hz)
    have hwK:w∉K:=hYK hwY
    have hD:0<Metric.diam K:=hδ.trans_le hDia
    have hθ:=actual_exterior_norm_upper_from_diameter E hp hD hwK
    have hdist:dist w p≤2:=by
      have H:=dist_triangle w 0 p
      rw [dist_zero_right,dist_zero_left] at H
      linarith [mem_ball_zero_iff.1 (hYD hwY),mem_ball_zero_iff.1 (hKD hp)]
    have hFrac:32*dist w p/Metric.diam K≤64/δ:=by
      apply div_le_div₀ (by positivity) (by linarith) (by positivity) hDia
    have hNorm:‖θ w‖≤max 2 (64/δ):=hθ.trans (max_le_max le_rfl hFrac)
    rw [hIm _ hz]
    exact Real.log_le_log (one_pos.trans (E.theta_maps hwK)) hNorm
  have hLow:∀η>0,∃s>0,∀z∈S (h/2),z.im<s→(f z).im<η:=by
    intro η hη
    let O:=K∪{x:ℂ|‖θ x‖<Real.exp η}
    have hO:O∈𝓝ˢ K:=by
      rw [mem_nhdsSet_iff_forall]
      intro x hx
      filter_upwards [E.near hx (Real.one_lt_exp_iff.2 hη)] with w hw
      by_cases H:w∈K
      · exact Or.inl H
      · exact Or.inr (hw H)
    obtain ⟨s,hs,H⟩:=A.af.low O hO
    refine ⟨s,hs,fun z hz hzs=>?_⟩
    have hY':P z∈Y:=A.af.maps (hSub hz)
    have hK':P z∉K:=hYK hY'
    have hNorm:‖θ (P z)‖<Real.exp η:=by
      rcases H _ (hSub hz) hzs with hK|hN
      · exact (hK' hK).elim
      · exact hN
    rw [hIm _ hz,←Real.log_exp η]
    exact Real.log_lt_log (one_pos.trans (E.theta_maps hK')) hNorm
  intro z hz hρz
  have hU:Real.log ρ≤(f z).im:=by
    rw [hIm _ hz]
    exact Real.log_le_log (one_pos.trans hρ) hρz
  exact actual_half_funnel_harmonic_anchor_height hh hC (Real.log_pos hρ) hfd hPos hBound hLow hz hU

end GeneralMultibrot.ActualNormalizedFilledEnd
