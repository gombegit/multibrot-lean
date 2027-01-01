/- A genuine holomorphic-motion time map transports small puncture
relative balls into half relative balls. True analytic lifting to a
universal disk gives a bounded hyperbolic endpoint cost for such a
path segment. These are the local steps of physical passage. -/
module
public import GeneralMultibrot.ActualMotionQuasisymmetry
public import GeneralMultibrot.UnboundedDiskMetric
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualMotionQuasisymmetry
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1000000

theorem actual_motion_relative_ball :
    ∃ δ:ℝ,0<δ∧δ≤1∧∀ M:GeneralMultibrot.Slod.Motion,∀ E:Set ℂ,
      E.Nonempty→∀ a z:ℂ,‖z-a‖≤δ*infDist a E→∀ s:ℂ,‖s‖≤1/2→
      ‖M.H s z-M.H s a‖≤ infDist (M.H s a) (M.H s '' E)/2:=by
  obtain ⟨δ,hδ,hδ1,hQ⟩:=actual_motion_small_time_ratio
  refine ⟨δ,hδ,hδ1,?_⟩
  intro M E hE a z hz s hs
  rw [le_div_iff₀ two_pos]
  apply (le_infDist (hE.image (M.H s))).2
  rintro _ ⟨b,hb,rfl⟩
  have hh:‖z-a‖≤δ*‖b-a‖:=hz.trans (mul_le_mul_of_nonneg_left
    (by rw [←dist_eq_norm,dist_comm];exact infDist_le_dist_of_mem hb) hδ.le)
  have h:=hQ M a b z hh s hs
  rw [dist_comm,dist_eq_norm]
  linarith

/-- A short physical path lying in a half relative ball has a lift
with prescribed initial lift. Its endpoints are at most log 3 apart
in the hyperbolic metric of the true universal covering disk. -/
theorem actual_half_ball_path_lift {X:Set ℂ}{Q:ℂ→ℂ}(hQ:Univ X Q){a:ℂ}{r:ℝ}
    (hr:0<r)(hBall:ball a r⊆X)
    (c:unitInterval→ℂ)(hc:Continuous c)(hc0:c 0=a)
    (hcBall:∀ t,‖c t-a‖≤r/2)
    {v:ℂ}(hv:‖v‖<1)(hva:Q v=a):
    ∃ l:unitInterval→ℂ,Continuous l∧l 0=v∧
      (∀ t,‖l t‖<1∧Q (l t)=c t)∧dd v (l 1)≤Real.log 3:=by
  let F:ℂ→ℂ:=fun z=>a+r*z
  have hF: DifferentiableOn ℂ F (ball 0 1):=by dsimp [F];fun_prop
  have hFm:MapsTo F (ball 0 1) X:=by
    intro z hz
    apply hBall
    rw [mem_ball_iff_norm]
    dsimp [F]
    rw [add_sub_cancel_left,norm_mul,norm_real,Real.norm_of_nonneg hr.le,mul_lt_iff_lt_one_right hr]
    exact mem_ball_zero_iff.1 hz
  have hvB:v∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 hv
  obtain ⟨P,hPd,hPm,hPQ,hP0⟩:=hQ.lift F hF hFm 0 (mem_ball_self one_pos) v hvB (by simpa [F] using hva)
  let u:unitInterval→ℂ:=fun t=>(c t-a)/r
  have hu:∀ t,‖u t‖≤1/2:=by
    intro t
    dsimp [u]
    rw [norm_div,norm_real,Real.norm_of_nonneg hr.le,div_le_iff₀ hr]
    linarith [hcBall t]
  have huB:∀ t,u t∈ball (0:ℂ) 1:=fun t=>mem_ball_zero_iff.2 ((hu t).trans_lt (by norm_num))
  have huc:Continuous u:= (hc.sub continuous_const).div_const _
  let l:unitInterval→ℂ:=P∘u
  have hrc:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
  refine ⟨l,hPd.continuousOn.comp_continuous huc huB,?_,?_,?_⟩
  · change P (u 0)=v
    rw [show u 0=0 by simp [u,hc0],hP0]
  · intro t
    change ‖P (u t)‖<1 ∧ Q (P (u t))=c t
    refine ⟨mem_ball_zero_iff.1 (hPm (huB t)),?_⟩
    rw [hPQ _ (huB t)]
    dsimp [u,F]
    field_simp [hrc]
    ring
  · have h:=dd_map hPd hPm (a:=0) (b:=u 1) (by simp) (mem_ball_zero_iff.1 (huB 1))
    rw [hP0] at h
    have h0:dd 0 (u 1)≤dd 0 (1/2:ℂ):=dd_le_dd (by simp) (by norm_num) (by
      simpa [pd_zero] using hu 1)
    have he:dd 0 (1/2:ℂ)=Real.log 3:=by
      unfold dd
      rw [pd_zero]
      norm_num
    exact h.trans (h0.trans_eq he)
end GeneralMultibrot.ActualMotionQuasisymmetry
