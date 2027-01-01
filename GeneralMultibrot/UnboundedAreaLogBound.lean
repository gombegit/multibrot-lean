/- Borel-Carathéodory via the actual elementary Cayley/Schwarz
estimate. A lower real-part bound and an area-controlled center
give the whole normalized logarithm on a smaller collar. -/
module
public import GeneralMultibrot.UnboundedMovingSatFunctionAux
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
namespace GeneralMultibrot.UnboundedAreaLogBound
set_option maxHeartbeats 1000000

theorem positive_real_norm_bound {f:ℂ→ℂ}{R r B:ℝ}(hR:0<R)(hr:0≤r)(hrR:r<R)
    (hf:DifferentiableOn ℂ f (ball 0 R))(hp:∀w∈ball (0:ℂ) R,0<(f w).re)
    (hB:‖f 0‖≤B):∀w∈closedBall (0:ℂ) r,‖f w‖≤(R+r)/(R-r)*B:=by
  have h0:0∈ball (0:ℂ) R:=mem_ball_self hR
  have hne(w:ℂ)(hw:w∈ball (0:ℂ) R):f w+starRingEnd ℂ (f 0)≠0:=by
    intro he
    have h:=congrArg Complex.re he
    simp only [add_re,conj_re,zero_re] at h
    linarith [hp w hw,hp 0 h0]
  have hC(w:ℂ)(hw:w∈ball (0:ℂ) R):‖(f w-f 0)/(f w+starRingEnd ℂ (f 0))‖≤1:=by
    rw [norm_div,div_le_one (norm_pos_iff.2 (hne w hw)),←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm,normSq_apply,normSq_apply]
    simp only [sub_re,add_re,conj_re,sub_im,add_im,conj_im]
    nlinarith [hp w hw,hp 0 h0]
  intro w hw
  have hwR:=closedBall_subset_ball hrR hw
  have hS:=dist_le_div_mul_dist_of_mapsTo_ball (R₂:=1)
    (f:=fun z=>(f z-f 0)/(f z+starRingEnd ℂ (f 0)))
    ((hf.sub_const _).div (hf.add_const _) hne) (fun z hz=>by simpa using hC z hz) hwR
  simp only [sub_self,zero_div,dist_zero_right,one_div] at hS
  rw [norm_div] at hS
  have hProd:‖f w-f 0‖≤(R⁻¹*‖w‖)*‖f w+starRingEnd ℂ (f 0)‖:=
    (div_le_iff₀ (norm_pos_iff.2 (hne w hwR))).1 hS
  have hlam:0≤R⁻¹*‖w‖:=by positivity
  have hN:=norm_sub_le (f w-f 0) (-f 0)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at hN
  have hD:‖f w+starRingEnd ℂ (f 0)‖≤‖f w‖+‖f 0‖:=by
    simpa only [Complex.norm_conj] using norm_add_le (f w) (starRingEnd ℂ (f 0))
  have hW:‖w‖≤r:=mem_closedBall_zero_iff.1 hw
  have hlam':R⁻¹*‖w‖≤r/R:=by rw [div_eq_mul_inv,mul_comm r];gcongr
  have hI:‖f w-f 0‖≤r/R*(‖f w‖+‖f 0‖):=
    hProd.trans ((mul_le_mul_of_nonneg_left hD hlam).trans (mul_le_mul_of_nonneg_right hlam' (by positivity)))
  have hM:0≤R+r:=by positivity
  have hRR:0<R-r:=sub_pos.2 hrR
  have hLin:‖f w‖≤r/R*(‖f w‖+‖f 0‖)+‖f 0‖:=hN.trans (add_le_add hI le_rfl)
  have hX:‖f w‖*R≤(r/R*(‖f w‖+‖f 0‖)+‖f 0‖)*R:=mul_le_mul_of_nonneg_right hLin hR.le
  have he:r/R*(‖f w‖+‖f 0‖)*R=r*(‖f w‖+‖f 0‖):=by field_simp <;> ring
  rw [add_mul,he] at hX
  have hSimple:‖f w‖*(R-r)≤(R+r)*B:=by nlinarith [mul_le_mul_of_nonneg_left hB hM]
  calc ‖f w‖≤((R+r)*B)/(R-r):=(le_div_iff₀ hRR).2 hSimple
       _=_:=by ring

/-- For a uniformly nonzero calibrated old multiplier over the whole
collar, all degree dependence enters fixed constants. -/
theorem calibrated_log_whole_collar_bound {k:ℕ}{K e ε B:ℝ}(hk:0<k)(hkK:(k:ℝ)≤K)
    (he:0<e)(hε:0<ε)(hε1:ε<1)(hB:0≤B)
    {ξ:ℂ}(hξ:‖ξ‖=1){mm Z:ℂ→ℂ}
    (hZ:AnalyticOnNhd ℂ Z (ball (0:ℂ) (1+e))) (hZ0:‖Z 0‖≤B)
    (hExp:∀w∈ball (0:ℂ) (1+e),mm w=ξ*exp (Z w/(k:ℂ)^2))
    (hLow:∀w∈ball (0:ℂ) (1+e),ε≤‖mm w‖):
    ∀w∈closedBall (0:ℂ) (1+e/2),‖Z w‖≤
      ( (1+e+(1+e/2))/(1+e-(1+e/2)) )*(B+1-K^2*Real.log ε)+1-K^2*Real.log ε:=by
  let M:=1-K^2*Real.log ε
  have hlog:Real.log ε<0:=Real.log_neg hε hε1
  have hM:0<M:=by dsimp[M];nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg K) hlog.le]
  let f:=fun w=>Z w+(M:ℂ)
  have hFa:DifferentiableOn ℂ f (ball 0 (1+e)):=hZ.differentiableOn.add_const _
  have hFpos:∀w∈ball (0:ℂ) (1+e),0<(f w).re:=by
    intro w hw
    have h:=Real.log_le_log hε (hLow w hw)
    rw [hExp w hw,norm_mul,hξ,one_mul,Complex.norm_exp,Real.log_exp] at h
    have hkR:0<(k:ℝ):=by exact_mod_cast hk
    have hRe:((Z w/(k:ℂ)^2)).re=(Z w).re/(k:ℝ)^2:=by
      rw [←Complex.ofReal_natCast,←Complex.ofReal_pow,Complex.div_ofReal_re]
    rw [hRe,le_div_iff₀ (sq_pos_of_pos hkR)] at h
    have hK:0≤K:=hkR.le.trans hkK
    have hKK:(k:ℝ)^2≤K^2:=by gcongr
    have hMult:=mul_le_mul_of_nonpos_left hKK hlog.le
    change 0<(Z w+(M:ℂ)).re
    rw [add_re,ofReal_re]
    dsimp[M]
    nlinarith
  have hF0:‖f 0‖≤B+M:=by
    dsimp[f]
    calc ‖Z 0+(M:ℂ)‖≤‖Z 0‖+‖(M:ℂ)‖:=norm_add_le _ _
      _=‖Z 0‖+M:=by rw [Complex.norm_real,Real.norm_of_nonneg hM.le]
      _≤B+M:=add_le_add hZ0 le_rfl
  intro w hw
  have hF:=positive_real_norm_bound (R:=1+e) (r:=1+e/2) (B:=B+M)
    (by linarith) (by linarith) (by linarith) hFa hFpos hF0 w hw
  have hTriangle:=norm_sub_le (f w) (M:ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg hM.le] at hTriangle
  have hZf:f w-(M:ℂ)=Z w:=by simp[f]
  rw [hZf] at hTriangle
  exact hTriangle.trans (by dsimp[M] at hF ⊢;linarith)
end GeneralMultibrot.UnboundedAreaLogBound
