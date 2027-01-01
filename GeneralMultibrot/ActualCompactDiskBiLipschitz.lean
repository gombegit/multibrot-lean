/- Two-point Koebe comparison on a fixed compact subdisk. The
lower bound uses an actual omitted image point and the quarter
theorem on a small disk, so no straight segment in the image is
presumed. Both constants are independent of the function. -/
module
public import GeneralMultibrot.UnboundedKoebeGrowth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_compact_disk_bilip {r:ℝ}(hr:0≤r)(hr1:r<1)
    {f:ℂ→ℂ}(hf:DifferentiableOn ℂ f (ball (0:ℂ) 1))
    (hi:InjOn f (ball (0:ℂ) 1)):
    let α:=(1-r)^2/(8*(1+r)^3)
    let β:=(1+r)/(1-r)^3
    0<α∧0<β∧∀x∈closedBall (0:ℂ) r,∀y∈closedBall (0:ℂ) r,
      α*‖deriv f 0‖*dist x y≤dist (f x) (f y)∧
      dist (f x) (f y)≤β*‖deriv f 0‖*dist x y:=by
  intro α β
  have hα:0<α:=by dsimp[α]; positivity
  have hβ:0<β:=by dsimp[β]; positivity
  have hrSub:closedBall (0:ℂ) r⊆ball (0:ℂ) 1:=closedBall_subset_ball hr1
  have hDer:∀x∈closedBall (0:ℂ) r,
      ‖deriv f 0‖*(1-r)/(1+r)^3≤‖deriv f x‖∧‖deriv f x‖≤β*‖deriv f 0‖:=by
    intro x hx
    have hxr:=mem_closedBall_zero_iff.1 hx
    have hx1:=hxr.trans_lt hr1
    have H:=UnboundedKoebeGrowth.distortion hf hi hx1
    constructor
    · refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
        (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 3)).trans H.2
    · refine H.1.trans ?_
      dsimp[β]
      rw [div_mul_eq_mul_div, mul_comm (1+r)]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
        (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) 3)
  refine ⟨hα,hβ,?_⟩
  intro x hx y hy
  constructor
  · by_cases hxy:x=y
    · subst y
      simp
    have hdist:0<dist x y:=dist_pos.2 hxy
    have hdist2:dist x y≤2*r:=by
      have H:=dist_triangle x 0 y
      rw [dist_zero_right,dist_zero_left] at H
      linarith [mem_closedBall_zero_iff.1 hx,mem_closedBall_zero_iff.1 hy]
    let ρ:ℝ:=(1-r)*dist x y/2
    have hρ:0<ρ:=by dsimp[ρ];positivity
    have hρGap:ρ≤1-r:=by
      dsimp[ρ]
      nlinarith [mul_le_mul_of_nonneg_left (show dist x y≤2 by linarith) (show 0≤1-r by linarith)]
    have hρdist:ρ≤dist x y:=by
      dsimp[ρ]
      nlinarith [mul_le_mul_of_nonneg_right (show 1-r≤2 by linarith) hdist.le]
    have hBall:ball x ρ⊆ball (0:ℂ) 1:=by
      intro w hw
      have H:=dist_triangle w x 0
      rw [dist_zero_right,dist_zero_right] at H
      exact mem_ball_zero_iff.2 (by linarith [mem_ball.1 hw,mem_closedBall_zero_iff.1 hx])
    have hOmit:f y∉f '' ball x ρ:=by
      rintro ⟨w,hw,he⟩
      have heq:=hi (hBall hw) (hrSub hy) he
      subst w
      exact not_lt_of_ge (by simpa [dist_comm] using hρdist) (mem_ball.1 hw)
    have hQ:=KoebeQuarter.quarter' hρ (hf.mono hBall) (hi.mono hBall)
    have hLow:ρ*‖deriv f x‖/4≤dist (f x) (f y):=by
      by_contra! h
      exact hOmit (hQ (mem_ball.2 (by simpa [dist_comm] using h)))
    have hMix:=mul_le_mul_of_nonneg_left (hDer x hx).1 hρ.le
    calc
      α*‖deriv f 0‖*dist x y=ρ*(‖deriv f 0‖*(1-r)/(1+r)^3)/4:=by dsimp[α,ρ];field_simp <;> ring
      _≤ρ*‖deriv f x‖/4:=div_le_div_of_nonneg_right hMix (by norm_num)
      _≤dist (f x) (f y):=hLow
  · rw [dist_eq_norm,dist_eq_norm]
    exact (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
      (fun z hz=>(hf.differentiableAt (isOpen_ball.mem_nhds (hrSub hz))))
      (fun z hz=>(hDer z hz).2) hy hx

end GeneralMultibrot.ActualNormalizedFilledEnd
