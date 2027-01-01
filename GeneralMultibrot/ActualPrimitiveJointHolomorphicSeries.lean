/- Complex Banach holomorphic series with a uniform summable
function bound. The joint derivative estimate is obtained along
literal complex lines by Schwarz, then actual smooth-series
calculus. This removes the need to assume a Hartogs theorem for
the two-variable Koenigs family. -/
module
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Schwarz

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualPrimitiveJointHolomorphicSeries
set_option maxHeartbeats 2200000

theorem actual_fderiv_norm_bound {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    {O:Set E}(hO:IsOpen O){f:E→ℂ}(hf:DifferentiableOn ℂ f O)
    {x:E}{r M:ℝ}(hr:0<r)(hM:0≤M)(hB:ball x r⊆O)
    (hBound:∀z∈ball x r,‖f z‖≤M):
    ‖fderiv ℂ f x‖≤2*M/r:=by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v=>?_
  by_cases hv:v=0
  · simp[hv]
  have hvN:0<‖v‖:=norm_pos_iff.2 hv
  let ρ:=r/‖v‖
  have hρ:0<ρ:=div_pos hr hvN
  let a(t:ℂ):E:=x+t•v
  have hMap:MapsTo a (ball 0 ρ) (ball x r):=by
    intro t ht
    rw[mem_ball,dist_eq_norm]
    have h:‖a t-x‖=‖t‖*‖v‖:=by simp[a,norm_smul]
    rw[h]
    exact (lt_div_iff₀ hvN).1 (mem_ball_zero_iff.1 ht)
  have hAd:Differentiable ℂ a:=by
    dsimp [a]
    fun_prop
  have hFd:DifferentiableOn ℂ (f∘a) (ball 0 ρ):=hf.comp hAd.differentiableOn (hMap.mono_right hB)
  have h0a:a 0=x:=by simp[a]
  have hMap2:MapsTo (f∘a) (ball 0 ρ) (closedBall ((f∘a) 0) (2*M)):=by
    intro t ht
    rw[mem_closedBall,dist_eq_norm,Function.comp_apply,Function.comp_apply,h0a]
    exact (norm_sub_le _ _).trans (by linarith[hBound _ (hMap ht), hBound x (mem_ball_self hr)])
  have hD:=Complex.norm_deriv_le_div_of_mapsTo_ball hFd hMap2 hρ
  have hLine:HasDerivAt a v 0:=by
    simpa[a] using ((hasDerivAt_id (0:ℂ)).smul_const v).const_add x
  have hxO:x∈O:=hB (mem_ball_self hr)
  have hdF:HasFDerivAt f (fderiv ℂ f x) (a 0):=by
    rw [h0a]
    exact (hf.differentiableAt (hO.mem_nhds hxO)).hasFDerivAt
  have hd:=hdF.comp_hasDerivAt 0 hLine
  rw[hd.deriv] at hD
  simpa only[ρ,div_div_eq_mul_div,div_mul_eq_mul_div] using hD

theorem actual_joint_holomorphic_tsum {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    {O:Set E}(hO:IsOpen O){f:ℕ→E→ℂ}{M:ℕ→ℝ}
    (hM:Summable M)(hMn:∀n,0≤M n)
    (hf:∀n,DifferentiableOn ℂ (f n) O)(hBound:∀n x,x∈O→‖f n x‖≤M n):
    DifferentiableOn ℂ (fun x:E=>∑' n,f n x) O:=by
  intro x hx
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.1 (hO.mem_nhds hx)
  let s:=r/2
  have hs:0<s:=half_pos hr
  have hB:ball x s⊆O:= (ball_subset_ball (by dsimp[s];linarith)).trans hR
  have hAround(y:E)(hy:y∈ball x s):ball y s⊆O:=by
    intro z hz
    apply hR
    have hy':dist y x<s:=mem_ball.1 hy
    have hz':dist z y<s:=mem_ball.1 hz
    exact mem_ball.2 ((dist_triangle z y x).trans_lt (by dsimp[s] at *;linarith))
  have hDer(n:ℕ)(y:E)(hy:y∈ball x s):HasFDerivAt (f n) (fderiv ℂ (f n) y) y:=
    ((hf n).differentiableAt (hO.mem_nhds (hB hy))).hasFDerivAt
  have hD(n:ℕ)(y:E)(hy:y∈ball x s):‖fderiv ℂ (f n) y‖≤(2/s)*M n:=by
    have he:=actual_fderiv_norm_bound hO (hf n) hs (hMn n) (hAround y hy)
      (fun z hz=>hBound n z (hAround y hy hz))
    convert he using 1 <;> ring
  have hS:Summable (fun n=>f n x):=.of_norm_bounded hM fun n=>hBound n x hx
  exact (hasFDerivAt_tsum_of_isPreconnected (hM.mul_left (2/s)) isOpen_ball
    (convex_ball x s).isPreconnected hDer hD (mem_ball_self hs) hS (mem_ball_self hs)).differentiableAt.differentiableWithinAt

end GeneralMultibrot.ActualPrimitiveJointHolomorphicSeries
