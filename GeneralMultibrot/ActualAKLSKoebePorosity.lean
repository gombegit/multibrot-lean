/- A quantitative genuine exterior hole produced by a univalent
inverse branch: actual Koebe distortion, growth and quarter
theorem give a fixed relative hole in a shrinking physical ball.
No dynamical expansion assertion enters the estimate. -/
module
public import GeneralMultibrot.UnboundedKoebeGrowth
public import GeneralMultibrot.KoebeQuarter

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedKoebeGrowth
namespace GeneralMultibrot.ActualAKLSKoebePorosity
set_option maxHeartbeats 2500000

/-- The actual image of a fixed small exterior disk under a
univalent normalized disk chart contains a round exterior hole
of definite proportional radius, within a ball about the marked
center of radius three times the center derivative. -/
theorem actual_univalent_relative_hole {K:Set ℂ}{g:ℂ→ℂ}
    (hg:DifferentiableOn ℂ g (ball (0:ℂ) 1))(hi:InjOn g (ball (0:ℂ) 1))
    {w:ℂ}(hw:‖w‖≤1/2){β:ℝ}(hβ:0<β)(hβ₁:β≤1/4)
    (hOut:g '' ball w β⊆Kᶜ):
    let a:=‖deriv g 0‖
    0<a ∧ ball (g w) (β*a/32)⊆Kᶜ ∩ closedBall (g 0) (3*a):=by
  let a:=‖deriv g 0‖
  have ha:0<a:=norm_pos_iff.2
    (GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hg hi (mem_ball_self one_pos))
  have hw₁:‖w‖<1:=hw.trans_lt (by norm_num)
  have hBall:ball w β⊆ball (0:ℂ) 1:=by
    intro z hz
    rw [mem_ball_zero_iff]
    have he:=norm_add_le (z-w) w
    rw [sub_add_cancel] at he
    have hz':‖z-w‖<β:=by simpa only [mem_ball,dist_eq_norm] using hz
    linarith
  have hDist:=distortion hg hi hw₁
  have hDen:0<(1+‖w‖)^3:=by positivity
  have hLow:a/8≤‖deriv g w‖:=by
    refine (show a/8≤a*(1-‖w‖)/(1+‖w‖)^3 from ?_).trans hDist.2
    apply (le_div_iff₀ hDen).2
    have hD:(1+‖w‖)^3≤4:=by
      have h1:1+‖w‖≤(3/2:ℝ):=by linarith
      have h2:=pow_le_pow_left₀ (by positivity:0≤1+‖w‖) h1 3
      norm_num at h2
      linarith
    calc
      a/8*(1+‖w‖)^3≤a/8*4:=mul_le_mul_of_nonneg_left hD (by positivity)
      _=a/2:=by ring
      _≤a*(1-‖w‖):=by nlinarith
  have hNear:‖g w-g 0‖≤2*a:=by
    refine (growth hg hi hw₁).trans ?_
    apply (div_le_iff₀ (sq_pos_of_pos (sub_pos.2 hw₁))).2
    have hD:(1/2:ℝ)^2≤(1-‖w‖)^2:=pow_le_pow_left₀ (by norm_num) (by linarith) 2
    calc
      a*‖w‖≤a/2:=by nlinarith
      _=2*a*((1/2:ℝ)^2):=by ring
      _≤2*a*(1-‖w‖)^2:=mul_le_mul_of_nonneg_left hD (by positivity)
  have hQ:=GeneralMultibrot.KoebeQuarter.quarter' hβ (hg.mono hBall) (hi.mono hBall)
  have hRad:β*a/32≤β*‖deriv g w‖/4:=by
    have hh:=mul_le_mul_of_nonneg_left hLow hβ.le
    linarith
  have hHole:ball (g w) (β*a/32)⊆Kᶜ:=
    (ball_subset_ball hRad).trans (hQ.trans hOut)
  refine ⟨ha,fun z hz=>⟨hHole hz,?_⟩⟩
  have hDistz:dist z (g w)<β*a/32:=mem_ball.1 hz
  have hDistw:dist (g w) (g 0)≤2*a:=by simpa only [dist_eq_norm] using hNear
  have he:=dist_triangle z (g w) (g 0)
  have hR:β*a/32≤a:=by nlinarith [mul_le_mul_of_nonneg_right hβ₁ ha.le]
  exact mem_closedBall.2 (by linarith)

end GeneralMultibrot.ActualAKLSKoebePorosity
