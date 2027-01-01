/- The actual angular landing theorem is strengthened to
uniform convergence on every compact part of the right
half-plane. The same bounded holomorphic family estimates
control an ENTIRE non-tangential interpolation, not only its
two endpoint accesses. No local connectivity is invoked. -/
module
public import GeneralMultibrot.RepellingAccessAngular
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.RationalRayLanding
open GeneralMultibrot.RepellingAccessibility GeneralMultibrot.RayNormalFamily
open GeneralMultibrot.ExteriorCovering
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

theorem actual_angular_landing_locally_uniform {d:ℕ}(hd:2≤d){c u x:ℂ}
    (hc:c∈multibrotSet d)(hu:‖u‖=1)
    (hLand:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 x)):
    TendstoLocallyUniformlyOn (fun (t:ℝ)(z:ℂ)=>globalChi d hd c (exp ((t:ℂ)*z)*u))
      (fun _=>x) (𝓝[>]0) {z:ℂ|0<z.re}:=by
  let C:=globalChart d hd
  let U:Set ℂ:={z|0<z.re}
  let F:=fun (t:ℝ)(z:ℂ)=>globalChi d hd c (exp ((t:ℂ)*z)*u)
  have hU:IsOpen U:=isOpen_lt continuous_const Complex.continuous_re
  have hTarget(t:ℝ)(ht:0<t)(z:ℂ)(hz:z∈U):
      (c,exp ((t:ℂ)*z)*u)∈dynamicalRound d:=by
    change Real.exp (greenPotential d c 0)<‖exp ((t:ℂ)*z)*u‖
    rw[greenPotential_zero_of_mem hd hc,Real.exp_zero,norm_mul,hu,mul_one,norm_exp,
      Real.one_lt_exp_iff,re_ofReal_mul]
    exact mul_pos ht hz
  have hGreen(t:ℝ)(ht:0<t)(z:ℂ)(hz:z∈U):greenPotential d c (F t z)=t*z.re:=by
    have h:=C.phi_norm _ (C.chi_maps _ (hTarget t ht z hz))
    have he:=C.phi_chi _ (hTarget t ht z hz)
    change ‖globalPhi d hd c (F t z)‖=Real.exp (greenPotential d c (F t z)) at h
    change globalPhi d hd c (F t z)=exp ((t:ℂ)*z)*u at he
    rw[he,norm_mul,hu,mul_one,norm_exp,Real.exp_eq_exp,re_ofReal_mul] at h
    exact h.symm
  have hBound(z:ℂ)(hz:z∈U):
      ∃r>0,∃B:ℝ,0≤B∧ball z r⊆U∧
      ∀ᶠ t in 𝓝[>] (0:ℝ),DifferentiableOn ℂ (F t) (ball z r)∧∀w∈ball z r,‖F t w‖≤B:=by
    obtain ⟨r,hr,hsub⟩:=Metric.isOpen_iff.1 hU z hz
    let B:=‖z‖+r
    refine ⟨r,hr,Real.exp (B+Real.log (1+‖c‖)),(Real.exp_pos _).le,hsub,?_⟩
    filter_upwards[Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    refine ⟨?_,fun w hw=>?_⟩
    · apply (inverse_differentiableOn hd C hc).comp
        (show DifferentiableOn ℂ (fun w:ℂ=>exp ((t:ℂ)*w)*u) (ball z r) from (by fun_prop:Differentiable ℂ _).differentiableOn)
      intro w hw
      have he:=hTarget t ht.1 w (hsub hw)
      change Real.exp (greenPotential d c 0)<‖exp ((t:ℂ)*w)*u‖ at he
      rwa[greenPotential_zero_of_mem hd hc,Real.exp_zero] at he
    · have hwre:w.re≤B:=by
        have he:=norm_sub_norm_le w z
        rw[mem_ball_iff_norm] at hw
        dsimp[B]
        linarith[Complex.re_le_norm w]
      have hpos:0<w.re:=hsub hw
      have hG:greenPotential d c (F t w)≤B:=by
        rw[hGreen t ht.1 w (hsub hw)]
        exact (mul_le_of_le_one_left hpos.le ht.2.le).trans hwre
      exact mem_closedBall_zero_iff.1 (greenSet_subset_closedBall hd c
        (I:=Iic B) (t:=B) (fun _ h=>h) hG)
  change TendstoLocallyUniformlyOn F (fun _=>x) (𝓝[>]0) U
  rw[Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  obtain ⟨r,hr,B,hB,hBU,hE⟩:=hBound z hz
  let L:=2*B/r+1
  have hL:0<L:=by dsimp[L];positivity
  let δ:=min r (ε/(2*L))
  have hδ:0<δ:=lt_min hr (by positivity)
  have hZ:Tendsto (fun t:ℝ=>F t z) (𝓝[>]0) (𝓝 x):=
    angular_landing hd C hc hu hz hLand
  refine ⟨ball z δ∩U,inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)) self_mem_nhdsWithin,?_⟩
  filter_upwards[equiLip hE,hZ.eventually (ball_mem_nhds x (half_pos hε))] with t ht ht'
  intro w hw
  have hwR:w∈ball z r:=ball_subset_ball (min_le_left _ _) hw.1
  have hD:=ht w hwR
  have hW:dist w z<ε/(2*L):=(mem_ball.1 hw.1).trans_le (min_le_right _ _)
  have hC:(2*B/r)*dist w z≤L*dist w z:=by
    gcongr
    dsimp[L]
    linarith
  have hC':L*dist w z<ε/2:=by
    calc
      L*dist w z<L*(ε/(2*L)):=mul_lt_mul_of_pos_left hW hL
      _=ε/2:=by field_simp
  have he:dist (F t w) x<ε:=by
    calc
      dist (F t w) x≤dist (F t w) (F t z)+dist (F t z) x:=dist_triangle _ _ _
      _<ε:=by have h:=mem_ball.1 ht';linarith
  simpa[dist_comm] using he

theorem actual_angular_landing_uniform_compact {d:ℕ}(hd:2≤d){c u x:ℂ}
    (hc:c∈multibrotSet d)(hu:‖u‖=1)
    (hLand:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 x))
    {K:Set ℂ}(hK:IsCompact K)(hRight:K⊆{z:ℂ|0<z.re}):
    TendstoUniformlyOn (fun (t:ℝ)(z:ℂ)=>globalChi d hd c (exp ((t:ℂ)*z)*u))
      (fun _=>x) (𝓝[>]0) K:=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    ((actual_angular_landing_locally_uniform hd hc hu hLand).mono hRight)

end GeneralMultibrot.ActualNormalizedFilledEnd
