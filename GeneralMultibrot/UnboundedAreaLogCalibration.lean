/- Genuine winding calibration at the designated root in normalized
conformal coordinates. An actual angular expansion upper C/(1−|ζ|)
is enough for the area bound, even if beta is unbounded at that root. -/
module
public import GeneralMultibrot.UnboundedAreaLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedAreaLog GeneralMultibrot.UnboundedPLYLin
namespace GeneralMultibrot.UnboundedAreaLogCalibration
set_option maxHeartbeats 1700000

theorem calibrated_interior_old_log {k:ℕ}(hk:0<k){ξ:ℂ}(hξ:ξ^k=1)
    {mm:ℂ→ℂ}{beta:ℂ→ℝ}{E:ℂ→ℂ→ℂ}(hA:AreaMap k mm beta E)
    (hmm:AnalyticOnNhd ℂ mm (ball 0 1))(hRep:∀μ∈ball (0:ℂ) 1,1<‖mm μ‖)
    {r C D:ℝ}(hr:0<r)(hr1:r≤1/2)(hC:1≤C)(hD:0≤D)
    {Zn:ℂ→ℂ}(hZn:AnalyticOnNhd ℂ Zn (ball 1 r))(hZero:Zn 1=0)
    (hLoc:∀μ∈ball (1:ℂ) r∩ball 0 1,mm μ=ξ*exp (Zn μ/(k:ℂ)^2))
    (hBnd:∀μ∈ball (1:ℂ) r,‖Zn μ‖≤D*‖μ-1‖)
    (hβ:∀μ∈ball (0:ℂ) 1,beta μ≤C/(1-‖μ‖)):
    ∃Z:ℂ→ℂ,AnalyticOnNhd ℂ Z (ball 0 1)∧EqOn Z Zn (ball 1 r∩ball 0 1)∧
      (∀μ∈ball (0:ℂ) 1,mm μ=ξ*exp (Z μ/(k:ℂ)^2))∧
      ∀μ∈ball (0:ℂ) 1,‖Z μ‖^2≤2*Real.log (beta μ)*(Z μ).re:=by
  have hk0:(0:ℝ)<k:=by exact_mod_cast hk
  have hkC:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  have hξN:‖ξ‖=1:=norm_eq_one_of_pow_eq_one hξ hk.ne'
  have hξ0:ξ≠0:=norm_ne_zero_iff.1 (by rw[hξN];norm_num)
  let μ₀:ℂ:=((1-r/2:ℝ):ℂ)
  have hμ0:μ₀∈ball (1:ℂ) r∩ball 0 1:=by
    constructor
    · rw [mem_ball_iff_norm,show μ₀-1=((-(r/2):ℝ):ℂ) by dsimp[μ₀];push_cast;ring,Complex.norm_real,Real.norm_of_nonpos (by linarith)];linarith
    · rw [mem_ball_zero_iff,show ‖μ₀‖=1-r/2 by dsimp[μ₀];rw [Complex.norm_real,Real.norm_of_nonneg (by linarith)]];linarith
  have hNe:∀μ∈ball (0:ℂ) 1,mm μ≠0:=fun μ hμ=>norm_ne_zero_iff.1 (one_pos.trans (hRep μ hμ)).ne'
  obtain ⟨l,hl,hexp⟩:=exists_log isOpen_ball (convex_ball (0:ℂ) 1) ⟨0,mem_ball_self one_pos⟩ hmm.differentiableOn hNe
  let Z:=fun μ=>(k:ℂ)^2*(l μ-l μ₀)+Zn μ₀
  have hZa:AnalyticOnNhd ℂ Z (ball 0 1):=
    (((hl.sub_const _).const_mul _).add_const _).analyticOnNhd isOpen_ball
  have hZexp(μ:ℂ)(hμ:μ∈ball (0:ℂ) 1):mm μ=ξ*exp (Z μ/(k:ℂ)^2):=by
    have he:Z μ/(k:ℂ)^2=(l μ-l μ₀)+Zn μ₀/(k:ℂ)^2:=by dsimp[Z];field_simp <;> ring
    rw [he,exp_add,exp_sub,hexp μ hμ,hexp μ₀ hμ0.2]
    have h:=hLoc μ₀ hμ0
    field_simp [hNe μ₀ hμ0.2]
    rw [h] <;> ring
  have hZlocal:EqOn Z Zn (ball (1:ℂ) r∩ball 0 1):=by
    let U:=ball (1:ℂ) r∩ball (0:ℂ) 1
    have hL:ContinuousOn (fun μ=>Z μ/(k:ℂ)^2-Zn μ/(k:ℂ)^2) U:=
      ((hZa.continuousOn.mono inter_subset_right).div_const _).sub ((hZn.continuousOn.mono inter_subset_left).div_const _)
    have hExp(μ:ℂ)(hμ:μ∈U):exp (Z μ/(k:ℂ)^2-Zn μ/(k:ℂ)^2)=1:=by
      rw [exp_sub]
      have h:=hZexp μ hμ.2
      rw [hLoc μ hμ] at h
      rw [←mul_left_cancel₀ hξ0 h,div_self (exp_ne_zero _)]
    intro μ hμ
    have he:=lift_sub_log ((convex_ball (1:ℂ) r).inter (convex_ball 0 1)).isPreconnected
      (L:=fun μ=>Z μ/(k:ℂ)^2-Zn μ/(k:ℂ)^2) (v:=fun _=>1)
      (κ:=1) hL continuousOn_const (fun _ _=>one_mem_slitPlane)
      (fun x hx=>by rw [hExp x hx,one_mul]) hμ hμ0
    have hm:Z μ₀=Zn μ₀:=by simp [Z]
    simp only [hm,sub_self] at he
    have hh:Z μ/(k:ℂ)^2=Zn μ/(k:ℂ)^2:=sub_eq_zero.1 (by simpa using he)
    exact (div_left_inj₀ (pow_ne_zero _ hkC)).1 hh
  let γ:ℝ→ℂ:=fun t=>((1-t:ℝ):ℂ)
  let L:=Filter.map γ (𝓝[>] (0:ℝ))
  haveI:L.NeBot:=by dsimp[L];infer_instance
  have hγT:Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 (1:ℂ)):=by simpa [γ] using ((by fun_prop:Continuous γ).tendsto 0).mono_left nhdsWithin_le_nhds
  have hEv:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),0<t∧t<r:=Ioo_mem_nhdsGT hr
  have hγin(t:ℝ)(ht:0<t∧t<r):γ t∈ball (1:ℂ) r∩ball 0 1:=by
    constructor
    · rw [mem_ball_iff_norm,show γ t-1=(((-t):ℝ):ℂ) by dsimp[γ];push_cast;ring,Complex.norm_real,Real.norm_of_nonpos (by linarith),neg_neg]
      exact ht.2
    · rw [mem_ball_zero_iff,show ‖γ t‖=1-t by dsimp[γ];rw [Complex.norm_real,Real.norm_of_nonneg (by linarith [ht.2,hr1])]]
      linarith [ht.1]
  have hZlim:Tendsto Z L (𝓝 0):=by
    change Tendsto (Z∘γ) (𝓝[>] (0:ℝ)) (𝓝 0)
    have h:= (hZn 1 (mem_ball_self hr)).continuousAt.tendsto.comp hγT
    rw [hZero] at h
    apply h.congr'
    filter_upwards [hEv] with t ht
    exact (hZlocal (hγin t ht)).symm
  have hLin:Tendsto (fun μ=>2*Real.log ‖mm μ‖*lb beta μ) L (𝓝 0):=by
    change Tendsto (fun t:ℝ=>2*Real.log ‖mm (γ t)‖*Real.log (beta (γ t))) (𝓝[>] (0:ℝ)) (𝓝 0)
    let K:=2*D/(k:ℝ)^2
    have hK:0≤K:=by dsimp[K];positivity
    have hlog:Tendsto (fun t:ℝ=>K*(t*Real.log C-t*Real.log t)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
      have hT:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id'.2 nhdsWithin_le_nhds
      have hL:=tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
      simp only [Real.rpow_one] at hL
      have h:=((hT.mul_const (Real.log C)).sub (hL.congr (fun t=>mul_comm _ _))).const_mul K
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog ?_ ?_
    · filter_upwards [hEv] with t ht
      have hγ:=hγin t ht
      positivity [Real.log_nonneg (hRep _ hγ.2).le,Real.log_nonneg (hA.beta_gt _ hγ.2).le]
    · filter_upwards [hEv] with t ht
      have hγ:=hγin t ht
      have hnorm:‖γ t-1‖=t:=by rw [show γ t-1=(((-t):ℝ):ℂ) by dsimp[γ];push_cast;ring,Complex.norm_real,Real.norm_of_nonpos (by linarith),neg_neg]
      have hnorm2:‖γ t‖=1-t:=by dsimp[γ];rw [Complex.norm_real,Real.norm_of_nonneg (by linarith [ht.2,hr1])]
      have hOld:Real.log ‖mm (γ t)‖≤D*t/(k:ℝ)^2:=by
        rw [hLoc _ hγ,norm_mul,hξN,one_mul,Complex.norm_exp,Real.log_exp]
        have he:Zn (γ t)/(k:ℂ)^2=((1/(k:ℝ)^2:ℝ):ℂ)*Zn (γ t):=by push_cast;ring
        rw [he,Complex.re_ofReal_mul]
        have hh:= (le_abs_self (Zn (γ t)).re).trans (Complex.abs_re_le_norm _)
        have he2:= (hBnd (γ t) hγ.1).trans_eq (by rw [hnorm])
        simpa only [one_div,mul_comm ((k:ℝ)^2)⁻¹,←div_eq_mul_inv] using mul_le_mul_of_nonneg_left (hh.trans he2) (show 0≤1/(k:ℝ)^2 by positivity)
      have hBeta:Real.log (beta (γ t))≤Real.log C-Real.log t:=by
        have h:=hβ (γ t) hγ.2
        rw [hnorm2,show 1-(1-t)=t by ring] at h
        have hh:=Real.log_le_log (one_pos.trans (hA.beta_gt _ hγ.2)) h
        rwa [Real.log_div (by linarith:C≠0) ht.1.ne'] at hh
      have hB0:0≤Real.log (beta (γ t)):=Real.log_nonneg (hA.beta_gt _ hγ.2).le
      have hO0:0≤Real.log ‖mm (γ t)‖:=Real.log_nonneg (hRep _ hγ.2).le
      have hD0:0≤D*t/(k:ℝ)^2:=div_nonneg (mul_nonneg hD ht.1.le) (sq_nonneg _)
      calc
        _≤2*(D*t/(k:ℝ)^2)*(Real.log C-Real.log t):=by gcongr
        _=K*(t*Real.log C-t*Real.log t):=by dsimp[K];ring
  have hLmem:∀ᶠ μ in L,μ∈ball (0:ℂ) 1:=hEv.mono (fun t ht=>(hγin t ht).2)
  exact ⟨Z,hZa,hZlocal,hZexp,calibrated_area_bound hk hξ hA hRep hZa.continuousOn hZexp hLmem hZlim hLin⟩
end GeneralMultibrot.UnboundedAreaLogCalibration
