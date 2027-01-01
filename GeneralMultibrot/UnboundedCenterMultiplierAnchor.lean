/-
A fixed inward radial child parameter (depending only on the degree
and true uniform near-root chart constants) lies in the actual
positive logarithmic anchor range. No period-dependent radius.
-/
module
public import GeneralMultibrot.UnboundedCenterMultiplierTransfer

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedParameterChart
namespace GeneralMultibrot.UnboundedCenterMultiplierAnchor
set_option maxHeartbeats 1700000

theorem exists_uniform_log_anchor {m:ℕ} (hm:0<m) {η C:ℝ} (hη:0<η) (hC:0<C):
    ∃ β r l B:ℝ,0<β∧0<r∧r<1∧0<l∧0<B ∧
      (r:ℂ)∈ball 1 β ∧
      (∀w∈ball (1:ℂ) β,w^m∈ball 1 η) ∧
      ∀ Z:ℂ→ℂ,AnalyticOnNhd ℂ Z (ball 1 η)→Z 1=0→deriv Z 1= -1→
        (∀μ∈ball (1:ℂ) η,‖Z μ‖≤C*‖μ-1‖)→
        l≤(Z ((r:ℂ)^m)).re ∧ ‖Z ((r:ℂ)^m)‖≤B:=by
  have hpow:Continuous (fun w:ℂ=>w^m):=continuous_id.pow m
  obtain ⟨β,hβ,hβpow⟩:=Metric.eventually_nhds_iff_ball.1
    (hpow.continuousAt.eventually (show ball (1:ℂ) η∈𝓝 ((1:ℂ)^m) by simp [ball_mem_nhds _ hη]))
  let δ:=min η (η/(2*(C+1)))
  have hδ:0<δ:=lt_min hη (by positivity)
  have hR₁:∀ᶠ t:ℝ in 𝓝[<](1:ℝ),t∈Ioo 0 1:=Ioo_mem_nhdsLT zero_lt_one
  have hR₂:∀ᶠ t:ℝ in 𝓝[<](1:ℝ),(t:ℂ)∈ball 1 β:=
    ((Complex.continuous_ofReal.continuousAt.tendsto (x:=1)).eventually
      (show ball (1:ℂ) β∈𝓝 ((1:ℝ):ℂ) by simpa using ball_mem_nhds (1:ℂ) hβ)).filter_mono nhdsWithin_le_nhds
  have hsmall:∀ᶠ t:ℝ in 𝓝[<](1:ℝ),1-t^m<δ:=by
    have hh:Continuous (fun t:ℝ=>1-t^m):=continuous_const.sub (continuous_id.pow _)
    have hT₀ : Tendsto (fun t:ℝ=>1-t^m) (𝓝 (1:ℝ)) (𝓝 ((fun t:ℝ=>1-t^m) 1)):=hh.continuousAt
    have hT:Tendsto (fun t:ℝ=>1-t^m) (𝓝[<](1:ℝ)) (𝓝 0):=by simpa using hT₀.mono_left nhdsWithin_le_nhds
    exact hT.eventually (Iio_mem_nhds hδ)
  obtain ⟨r,⟨hr,hrβ⟩,hrS⟩:=((hR₁.and hR₂).and hsmall).exists
  let s:=1-r^m
  have hrpow:0<r^m:=pow_pos hr.1 _
  have hs:0<s:=sub_pos.mpr (pow_lt_one₀ hr.1.le hr.2 hm.ne')
  have hsη:s<η:=hrS.trans_le (min_le_left _ _)
  have hsC:s<η/(2*(C+1)):=hrS.trans_le (min_le_right _ _)
  have hrμ:(r:ℂ)^m=1-(s:ℂ):=by dsimp [s];push_cast;ring
  have hw:(-(s:ℂ))∈ball (0:ℂ) η:=by
    rw [mem_ball_zero_iff,norm_neg,Complex.norm_real,Real.norm_of_nonneg hs.le]
    exact hsη
  refine ⟨β,r,s/2,C*η,hβ,hr.1,hr.2,by positivity,by positivity,hrβ,hβpow,?_⟩
  intro Z hZ hZ0 hZd hZB
  let F:=fun w:ℂ=>Z (1+w)
  have hF:DifferentiableOn ℂ F (ball 0 η):=by
    apply hZ.differentiableOn.comp (differentiableOn_id.const_add 1)
    intro w hw
    change 1+w∈ball 1 η
    rw [mem_ball_iff_norm,show 1+w-1=w by ring]
    exact mem_ball_zero_iff.1 hw
  have hF0:F 0=0:=by unfold F;rw [add_zero,hZ0]
  have hFd:deriv F 0= -1:=by
    have hZ1:HasDerivAt Z (deriv Z 1) (1+0):=by simpa using (hZ 1 (mem_ball_self hη)).differentiableAt.hasDerivAt
    have hh:=(hZ1.comp 0 ((hasDerivAt_id' (0:ℂ)).const_add 1)).deriv
    change deriv (Z ∘ fun w:ℂ=>1+w) 0= -1
    simpa [hZd] using hh
  have hFB:∀w∈ball (0:ℂ) η,‖F w‖≤C*η:=by
    intro w hw
    have hw':1+w∈ball (1:ℂ) η:=by rw [mem_ball_iff_norm,show 1+w-1=w by ring];exact mem_ball_zero_iff.1 hw
    exact (hZB _ hw').trans (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hw').le hC.le)
  have hrem:=holomorphic_quadratic_remainder hη hF hF0 hFd hFB hw
  have hrem':‖Z ((r:ℂ)^m)-(s:ℂ)‖≤((C*η+η)/η^2)*s^2:=by
    rw [hrμ]
    simpa [F,norm_neg,Complex.norm_real,Real.norm_of_nonneg hs.le,sub_eq_add_neg] using hrem
  have hRhs:((C*η+η)/η^2)*s^2≤s/2:=by
    have hh:2*(C+1)*s≤η:=by
      have h: s*(2*(C+1))≤η:=(le_div_iff₀ (by positivity:0<2*(C+1))).1 hsC.le
      simpa [mul_comm] using h
    have hcoef:(C*η+η)/η^2=(C+1)/η:=by field_simp
    rw [hcoef,div_mul_eq_mul_div,div_le_iff₀ hη]
    nlinarith [mul_le_mul_of_nonneg_right hh hs.le]
  have hre:|(Z ((r:ℂ)^m)).re-s|≤s/2:=by
    have h : |(Z ((r:ℂ)^m)-(s:ℂ)).re|≤‖Z ((r:ℂ)^m)-(s:ℂ)‖:=abs_re_le_norm _
    rw [sub_re,ofReal_re] at h
    exact h.trans (hrem'.trans hRhs)
  have hμB:((r:ℂ)^m)∈ball (1:ℂ) η:=hβpow _ hrβ
  exact ⟨by linarith [(abs_le.1 hre).1],
    (hZB _ hμB).trans (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hμB).le hC.le)⟩

end GeneralMultibrot.UnboundedCenterMultiplierAnchor
