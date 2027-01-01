/- Uniform logarithm oscillation on true bounded hyperbolic balls
of a normalized universal disk. No assumption that the normalized
physical basepoint equals the critical origin: the actual separation
‖p(0)-y‖ is used explicitly. -/
module
public import GeneralMultibrot.UnboundedDiskMetric
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2300000

theorem actual_norm_of_dd {u:ℂ}(hu:‖u‖<1){D:ℝ}(hD:dd 0 u≤D):
    1/(1-‖u‖)≤Real.exp D:=by
  have H:=Real.exp_le_exp.2 hD
  rw[exp_dd_zero hu,Pick.E] at H
  have hpos:0<1-‖u‖:=by linarith
  exact (div_le_div_of_nonneg_right (by linarith[norm_nonneg u]) hpos.le).trans H

theorem actual_marked_log_bound {p N:ℂ→ℂ}
    (hp:MapsTo p (ball (0:ℂ) 1) (ball 0 1))
    {y:ℂ}{ρ:ℝ}(hρ:0<ρ)(hy:ρ≤‖p 0-y‖)(hy1:‖y‖<1)
    (hN:DifferentiableOn ℂ N (ball 0 1))(hNe:∀u∈ball (0:ℂ) 1,exp (N u)=p u-y)
    {u:ℂ}(hu:‖u‖<1){D:ℝ}(hD:dd 0 u≤D):
    ‖N u-N 0‖≤2*(Real.log 2+1-Real.log ρ)*Real.exp D:=by
  have hb:(0:ℂ)∈ball 0 1:=mem_ball_self one_pos
  have hre:∀u∈ball (0:ℂ) 1,(N u).re=Real.log ‖p u-y‖:=fun u hu=>by rw[←hNe u hu,norm_exp,Real.log_exp]
  have hpos:∀u∈ball (0:ℂ) 1,0<‖p u-y‖:=fun u hu=>by
    rw[←hNe u hu];exact norm_pos_iff.2 (exp_ne_zero _)
  let f:ℂ→ℂ:=fun u=>(Real.log 2+1:ℝ)-N u
  have hfre:∀u∈ball (0:ℂ) 1,0<(f u).re:=by
    intro u hu
    have h1:‖p u-y‖≤2:=(norm_sub_le _ _).trans (by linarith[mem_ball_zero_iff.1 (hp hu)])
    have h2:=Real.log_le_log (hpos u hu) h1
    simp only[f,sub_re,ofReal_re,hre u hu];linarith
  have hF0:(f 0).re≤Real.log 2+1-Real.log ρ:=by
    have h:=Real.log_le_log hρ hy
    simp only[f,sub_re,ofReal_re,hre 0 hb];linarith
  let a:=f 0
  have ha:0<a.re:=hfre 0 hb
  have hDen:∀w:ℂ,0<w.re→w+conj a≠0:=by
    intro w hw h
    have H:=congrArg Complex.re h
    simp at H
    linarith
  let g:ℂ→ℂ:=fun u=>(f u-a)/(f u+conj a)
  have hfd:DifferentiableOn ℂ f (ball 0 1):=(differentiableOn_const _).sub hN
  have hgd:DifferentiableOn ℂ g (ball 0 1):=(hfd.sub_const _).div (hfd.add_const _) (fun u hu=>hDen _ (hfre u hu))
  have hgm:MapsTo g (ball (0:ℂ) 1) (ball 0 1):=by
    intro u hu
    have H:=hfre u hu
    apply mem_ball_zero_iff.2
    dsimp[g]
    rw[norm_div,div_lt_one (norm_pos_iff.2 (hDen _ H)),←sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
      ←normSq_eq_norm_sq,←normSq_eq_norm_sq,normSq_apply,normSq_apply]
    simp
    nlinarith[mul_pos H ha]
  have hg0:g 0=0:=by simp[g,a]
  have h1:‖g u‖≤‖u‖:=Complex.norm_le_norm_of_mapsTo_ball hgd (hgm.mono_right ball_subset_closedBall) hg0 hu
  have huB:u∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 hu
  have h2:‖f u-a‖≤‖u‖*‖f u+conj a‖:=by
    dsimp[g] at h1
    rwa[norm_div,div_le_iff₀ (norm_pos_iff.2 (hDen _ (hfre u huB)))] at h1
  have h3:‖f u+conj a‖≤‖f u-a‖+2*a.re:=by
    have he:f u+conj a=(f u-a)+((2*a.re:ℝ):ℂ):=by
      rw[show ((2*a.re:ℝ):ℂ)=a+conj a from (add_conj a).symm];ring
    rw[he]
    refine (norm_add_le _ _).trans ?_
    rw[Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  have h4:‖N u-N 0‖=‖f u-a‖:=by
    dsimp[a,f];rw[←norm_neg];congr 1;ring
  have hu1:0<1-‖u‖:=by linarith
  have h5:‖f u-a‖≤2*a.re*(1/(1-‖u‖)):=by
    rw[mul_one_div,le_div_iff₀ hu1]
    nlinarith[norm_nonneg u,mul_le_mul_of_nonneg_left h3 (norm_nonneg u)]
  rw[h4]
  exact h5.trans (mul_le_mul (by linarith) (actual_norm_of_dd hu hD) (by positivity) (by linarith))

end GeneralMultibrot.ActualNormalizedFilledEnd
