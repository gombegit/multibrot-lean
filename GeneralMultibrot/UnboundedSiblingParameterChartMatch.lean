/- Uniform reciprocal-log genuine chart, and agreement of independently
constructed physical inverse multiplier branches through positive radial
conformal coordinate ζ. -/
module
public import GeneralMultibrot.UnboundedSiblingParameterStartTail
public import GeneralMultibrot.UnboundedSibling19ActualDisk
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedNearRoot.Cyc (diskRad sJ)
open ParamRays (Full coord)
open ActualSibling19
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

theorem uniform_reciprocal_chart {r:ℝ}(hr:0<r):
    ∃ RT:ℝ,0<RT∧∀ ψ:ℂ→ℂ,InjOn ψ (ball 1 r)→DifferentiableOn ℂ ψ (ball 1 r)→
      InjOn (coord ψ) {T:ℂ|RT<‖T‖}∧DifferentiableOn ℂ (coord ψ) {T:ℂ|RT<‖T‖}:=by
  have h0:ContinuousAt Complex.exp 0:=Complex.continuous_exp.continuousAt
  have hEv:∀ᶠ v in 𝓝 (0:ℂ),exp v∈ball (1:ℂ) r:=
    h0.tendsto.eventually (show ball (1:ℂ) r∈𝓝 (Complex.exp 0) by rw [Complex.exp_zero];exact ball_mem_nhds _ hr)
  obtain ⟨η,hη,hSmall⟩:=Metric.mem_nhds_iff.1 hEv
  let e:=min η 1
  have he:0<e:=lt_min hη one_pos
  let RT:=2*π/e
  have hRT:0<RT:=by dsimp [RT];positivity
  have hT:∀ T:ℂ,RT<‖T‖→‖2*π*I/T‖<e:=by
    intro T hT
    have hN:0<‖T‖:=hRT.trans hT
    rw [norm_div,Passage.norm_tpi,div_lt_iff₀ hN]
    have h1:RT*e<‖T‖*e:=mul_lt_mul_of_pos_right hT he
    dsimp [RT] at h1
    rw [div_mul_cancel₀ _ he.ne'] at h1
    simpa [mul_comm] using h1
  have hMem:∀ T:ℂ,RT<‖T‖→exp (2*π*I/T)∈ball (1:ℂ) r:=fun T h=>
    hSmall (mem_ball_zero_iff.2 ((hT T h).trans_le (min_le_left _ _)))
  refine ⟨RT,hRT,?_⟩
  intro ψ hi hd
  refine ⟨?_,?_⟩
  · intro T hTT S hST hEq
    have hTn:0<‖T‖:=hRT.trans hTT
    have hSn:0<‖S‖:=hRT.trans hST
    have hE:=hi (hMem T hTT) (hMem S hST) hEq
    obtain ⟨k,hk⟩:=Complex.exp_eq_exp_iff_exists_int.1 hE
    have hV:2*π*I/T-2*π*I/S=Complex.ofReal (k:ℝ)*(2*π*I):=by rw [hk];push_cast;ring
    have hN:‖2*π*I/T-2*π*I/S‖<2:= (norm_sub_le _ _).trans_lt (by linarith [((hT T hTT).trans_le (min_le_right _ _)),((hT S hST).trans_le (min_le_right _ _))])
    rw [hV,norm_mul,Passage.norm_tpi,Complex.norm_real] at hN
    have hk0:k=0:=by
      by_contra! hk0
      have ha:(1:ℝ)≤|(k:ℝ)|:=by
        rcases lt_or_gt_of_ne hk0 with h|h
        · rw [abs_of_neg (by exact_mod_cast h)]
          have h1:k≤-1:=by omega
          have h2:(k:ℝ)≤-1:=by exact_mod_cast h1
          linarith
        · rw [abs_of_pos (by exact_mod_cast h)]
          exact_mod_cast (show 1≤k by omega)
      rw [Real.norm_eq_abs] at hN
      nlinarith [Real.pi_gt_three,mul_le_mul_of_nonneg_right ha (show 0≤2*π by positivity)]
    rw [hk0,Int.cast_zero,zero_mul,add_zero] at hk
    have hnz: (2*π*I:ℂ)≠0:=Complex.two_pi_I_ne_zero
    have e1:= (div_eq_div_iff (norm_pos_iff.1 hTn) (norm_pos_iff.1 hSn)).1 hk
    exact (mul_left_cancel₀ hnz e1).symm
  · intro T hTT
    have h0:T≠0:=norm_pos_iff.1 (hRT.trans hTT)
    exact ((hd.differentiableAt (isOpen_ball.mem_nhds (hMem T hTT))).comp T
      ((differentiableAt_const _).div differentiableAt_id h0).cexp).differentiableWithinAt

lemma diskRad_pow_eq {J:ℝ}(hJ:0<J):
    (diskRad J:ℂ)^(Deg.d-1)=Real.exp (-1/J):=by
  have hd:0<((Deg.d-1:ℕ):ℝ):=by exact_mod_cast (show 0<Deg.d-1 by have:=Deg.hd;omega)
  rw [←Complex.ofReal_pow]
  congr 1
  unfold diskRad
  rw [←Real.exp_nat_mul]
  congr 1
  field_simp [hd.ne',hJ.ne']

theorem diskRad_tendsto : Tendsto (fun J:ℝ=>(diskRad J:ℂ)) atTop (𝓝 1):=by
  have hd:0<((Deg.d-1:ℕ):ℝ):=by exact_mod_cast (show 0<Deg.d-1 by have:=Deg.hd;omega)
  have hT:Tendsto (fun J:ℝ=>((Deg.d-1:ℕ):ℝ)*J) atTop atTop:=tendsto_id.const_mul_atTop hd
  have hi:Tendsto (fun J:ℝ=>-1/(((Deg.d-1:ℕ):ℝ)*J)) atTop (𝓝 0):=hT.const_div_atTop (-1)
  have he: Tendsto (fun J:ℝ=>Real.exp (-1/(((Deg.d-1:ℕ):ℝ)*J))) atTop (𝓝 (Real.exp 0)):=
    Real.continuous_exp.continuousAt.tendsto.comp hi
  have hCo:Tendsto (fun x:ℝ=>(x:ℂ)) (𝓝 (Real.exp 0)) (𝓝 ((Real.exp 0):ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto
  simpa only [diskRad,Real.exp_zero,Complex.ofReal_one,Function.comp_def] using hCo.comp he

theorem root_branch_agreement_of_radial (X:Full C Λ){A P:ℂ→ℂ}{R s:ℝ}
    (hR:0<R)(hs:0<s)(hP:AnalyticOnNhd ℂ P (ball 1 R))
    (hPower:EqOn (fun ζ:ℂ=>P (ζ^(Deg.d-1))) A (ball 1 s∩ball 0 1))
    (hRad:∀ J:ℝ,0<J→(sJ J).re<Λ→X.Y.ψ (Real.exp (-1/J))=A (diskRad J)):
    EqOn P X.Y.ψ (ball (1:ℂ) (min R (Real.exp Λ))):=by
  have hμR:Tendsto (fun J:ℝ=>Real.exp (-1/J)) atTop (𝓝 1):=by
    have hT:Tendsto (fun J:ℝ=>-1/J) atTop (𝓝 0):=tendsto_id.const_div_atTop (-1)
    have hh:Tendsto Real.exp (𝓝 (0:ℝ)) (𝓝 (Real.exp 0)):=Real.continuous_exp.continuousAt.tendsto
    simpa only [Real.exp_zero,Function.comp_def] using hh.comp hT
  have hμ:Tendsto (fun J:ℝ=>(Real.exp (-1/J):ℂ)) atTop (𝓝 1):=by
    have hCo:Tendsto (fun x:ℝ=>(x:ℂ)) (𝓝 (1:ℝ)) (𝓝 ((1:ℝ):ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto
    simpa only [Complex.ofReal_one,Function.comp_def] using hCo.comp hμR
  have hμ':Tendsto (fun J:ℝ=>(Real.exp (-1/J):ℂ)) atTop (𝓝[≠](1:ℂ)):=by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hμ,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with J hJ h
    have he:Real.exp (-1/J)=1:=Complex.ofReal_injective (by simpa using h)
    have hlt:Real.exp (-1/J)<1:=Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by norm_num) hJ)
    exact hlt.ne he
  obtain ⟨J₀,hJ₀,hCap⟩:=large_real_cap Λ
  have hEv:∀ᶠ J in atTop,P (Real.exp (-1/J))=X.Y.ψ (Real.exp (-1/J)):=by
    filter_upwards [eventually_ge_atTop J₀,(diskRad_tendsto (Deg:=Deg)).eventually (ball_mem_nhds (1:ℂ) hs)] with J hJ hζ
    have h0:0<J:=by linarith
    have hPow:=hPower ⟨hζ,diskRad_mem_pos h0⟩
    change P ((diskRad J:ℂ)^(Deg.d-1))=A (diskRad J) at hPow
    rw [diskRad_pow_eq h0] at hPow
    exact hPow.trans (hRad J h0 (hCap J hJ)).symm
  let t:=min R (Real.exp Λ)
  have ht:0<t:=lt_min hR (Real.exp_pos _)
  have hA:AnalyticOnNhd ℂ X.Y.ψ (ball 1 t):=X.Y.ψ_diff.analyticOnNhd isOpen_ball |>.mono (ball_subset_ball (min_le_right _ _))
  exact (hP.mono (ball_subset_ball (min_le_left _ _))).eqOn_of_preconnected_of_frequently_eq hA
    (convex_ball 1 t).isPreconnected (mem_ball_self ht) (hμ'.frequently hEv.frequently)

end GeneralMultibrot.ActualSibling21
