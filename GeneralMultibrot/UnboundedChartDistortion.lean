/-
Private GeneralMultibrot research development.
Degree-independent normalized chart distortion using the actual
Koebe quarter theorem and positive-real harmonic Harnack estimates.
-/
module

public import GeneralMultibrot.UnboundedMarkedMultiplierCover
public import GeneralMultibrot.RayHarnack
public import GeneralMultibrot.KoebeQuarter

@[expose] public section

noncomputable section

open Filter Topology Set Function Metric Complex
namespace GeneralMultibrot.UnboundedChartDistortion
open GeneralMultibrot.RayHarnack GeneralMultibrot.UnboundedMarkedMultiplierCover

/-- Harmonic log-modulus Harnack for a lower-bounded actual holomorphic
function on a disk. An actual analytic logarithm is constructed. -/
theorem logNorm_harnack_lower {g : ℂ→ℂ} {a z : ℂ} {R b : ℝ} (hR : 0<R) (hb : 0<b)
    (hg : AnalyticOnNhd ℂ g (ball a R)) (hlow : ∀ w∈ball a R,b≤‖g w‖)
    (hz : z∈ball a R) :
    (R-‖z-a‖)*(1+Real.log ‖g z‖-Real.log b)≤(R+‖z-a‖)*(1+Real.log ‖g a‖-Real.log b) ∧
    (R-‖z-a‖)*(1+Real.log ‖g a‖-Real.log b)≤(R+‖z-a‖)*(1+Real.log ‖g z‖-Real.log b) := by
  let U := ball a R
  have ha : a∈U := mem_ball_self hR
  let _ : ContractibleSpace U := (convex_ball a R).contractibleSpace ⟨a,ha⟩
  have hSimply : IsSimplyConnected U := inferInstanceAs (SimplyConnectedSpace U)
  have hgne : ∀ w∈U,g w≠0 := fun w hw=>norm_ne_zero_iff.1 ((hb.trans_le (hlow w hw)).ne')
  obtain ⟨L,hL,hExp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hSimply isOpen_ball hg.continuousOn
    (by rintro ⟨w,hw,hzero⟩;exact hgne w hw hzero)
  have hLd : DifferentiableOn ℂ L U := by
    intro w hw
    have hh : (fun t=>Complex.exp (L t))=ᶠ[𝓝 w] g :=
      (isOpen_ball.eventually_mem hw).mono hExp
    exact (HasDerivAt.of_comp_left (hL.continuousAt (isOpen_ball.mem_nhds hw))
      (Complex.hasDerivAt_exp (L w)) ((hg w hw).differentiableAt.hasDerivAt)
      (Complex.exp_ne_zero _) hh).differentiableAt.differentiableWithinAt
  let H := fun w : ℂ=>L w+(1-Real.log b:ℝ)
  have hHd : DifferentiableOn ℂ H U := hLd.add_const _
  have hRe : ∀ w∈U,(H w).re=1+Real.log ‖g w‖-Real.log b := by
    intro w hw
    have hh := congrArg norm (hExp hw)
    change ‖Complex.exp (L w)‖=‖g w‖ at hh
    rw [Complex.norm_exp] at hh
    have hlog : (L w).re=Real.log ‖g w‖ := by rw [← hh,Real.log_exp]
    unfold H
    rw [Complex.add_re,Complex.ofReal_re,hlog]
    ring
  have hpos : ∀ w∈U,0<(H w).re := by
    intro w hw
    rw [hRe w hw]
    have h := Real.log_le_log hb (hlow w hw)
    linarith
  have h := re_bounds (hpos a ha) (hpos z hz) (norm_nonneg _) (mem_ball_iff_norm.1 hz)
    (schwarz_half hHd hpos hz)
  rwa [hRe a ha,hRe z hz] at h

/-- Koebe quarter on the disk of radius |w| gives the exact global
lower secant bound for schlicht maps, with no growth theorem assumed. -/
theorem schlicht_difference_lower {f : ℂ→ℂ} (hf : AnalyticOnNhd ℂ f (ball (0:ℂ) 1))
    (hinj : InjOn f (ball (0:ℂ) 1)) {w : ℂ} (hw : w∈ball (0:ℂ) 1) :
    ‖w‖*‖deriv f 0‖/4≤‖f w-f 0‖ := by
  by_cases hn : w=0
  · rw [hn,norm_zero,zero_mul,sub_self,norm_zero,zero_div]
  · have hr : 0<‖w‖ := norm_pos_iff.2 hn
    have hr1 : ‖w‖≤1 := (mem_ball_zero_iff.1 hw).le
    let U := ball (0:ℂ) ‖w‖
    have hsub : U⊆ball (0:ℂ) 1 := ball_subset_ball hr1
    have hquarter := KoebeQuarter.quarter' hr (hf.differentiableOn.mono hsub) (hinj.mono hsub)
    by_contra! hlt
    obtain ⟨u,hu,heq⟩ := hquarter (mem_ball.2 (by rwa [dist_eq_norm]))
    have he := hinj (hsub hu) hw heq
    subst u
    exact (lt_irrefl _) (mem_ball_zero_iff.1 hu)

/-- Explicit normalized interior growth, obtained using the actual
Koebe lower secant inequality and the log-modulus Harnack theorem.
This avoids any external distortion theorem or normal-family axiom. -/
theorem schlicht_difference_upper {f : ℂ→ℂ} (hf : AnalyticOnNhd ℂ f (ball (0:ℂ) 1))
    (hinj : InjOn f (ball (0:ℂ) 1)) {ρ : ℝ} (_hρ : 0≤ρ) (hρ1 : ρ<1)
    {w : ℂ} (hw : ‖w‖≤ρ) :
    ‖f w-f 0‖≤‖deriv f 0‖*Real.exp (((1+ρ)/(1-ρ))*(1-Real.log (1/4:ℝ))) := by
  have hzero : (0:ℂ)∈ball (0:ℂ) 1 := mem_ball_self one_pos
  have hd : deriv f 0≠0 := ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hf.differentiableOn hinj hzero
  have hs : 0<‖deriv f 0‖ := norm_pos_iff.2 hd
  let g := fun w : ℂ=>dslope f 0 w/deriv f 0
  have hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1) := by
    intro z hz
    by_cases hz0 : z=0
    · rw [hz0];exact ((hf 0 hzero).dslope 0).fun_div analyticAt_const hd
    · have h : AnalyticAt ℂ (fun w : ℂ=>(f w-f 0)/w/deriv f 0) z :=
        ((hf z hz).fun_sub analyticAt_const |>.fun_div analyticAt_id hz0).fun_div analyticAt_const hd
      apply h.congr
      filter_upwards [isOpen_ne.mem_nhds hz0] with u hu
      unfold g
      rw [dslope_of_ne _ hu,slope_def_field,sub_zero]
  have hg0 : g 0=1 := by unfold g;rw [dslope_same,div_self hd]
  have hlow : ∀ z∈ball (0:ℂ) 1,(1/4:ℝ)≤‖g z‖ := by
    intro z hz
    by_cases hz0 : z=0
    · rw [hz0,hg0,norm_one];norm_num
    · have hpos : 0<‖z‖ := norm_pos_iff.2 hz0
      have he := schlicht_difference_lower hf hinj hz
      unfold g
      rw [dslope_of_ne _ hz0,slope_def_field,sub_zero,norm_div,norm_div]
      apply (le_div_iff₀ hs).2
      apply (le_div_iff₀ hpos).2
      nlinarith
  have hwB : w∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 (hw.trans_lt hρ1)
  have hlog := (logNorm_harnack_lower (R:=1) (b:=(1/4:ℝ)) one_pos (by norm_num) hga hlow hwB).1
  rw [sub_zero,hg0,norm_one,Real.log_one,add_zero] at hlog
  let A := (1-Real.log (1/4:ℝ))
  let B := 1+Real.log ‖g w‖-Real.log (1/4:ℝ)
  have hA : 0<A := by unfold A;have h := Real.log_nonpos (by norm_num : (0:ℝ)≤1/4) (by norm_num : (1/4:ℝ)≤1);linarith
  have hB : 0<B := by unfold B;have h := Real.log_le_log (by norm_num : (0:ℝ)<1/4) (hlow w hwB);linarith
  have hρp : 0<1-ρ := sub_pos.2 hρ1
  have hBB : (1-ρ)*B≤(1+ρ)*A := calc
    _ ≤ (1-‖w‖)*B := by gcongr
    _ ≤ (1+‖w‖)*A := hlog
    _ ≤ (1+ρ)*A := by gcongr
  have hBupper : B≤((1+ρ)/(1-ρ))*A := by
    calc B ≤ (1+ρ)*A/(1-ρ) := by apply (le_div_iff₀ hρp).2;simpa [mul_comm] using hBB
      _=((1+ρ)/(1-ρ))*A := by ring
  have hlogg : Real.log ‖g w‖≤((1+ρ)/(1-ρ))*A := by
    have hl : Real.log (1/4:ℝ)≤0 := Real.log_nonpos (by norm_num) (by norm_num)
    unfold B at hBupper
    linarith
  have hgn : 0<‖g w‖ := (by norm_num : (0:ℝ)<1/4).trans_le (hlow w hwB)
  have hgUpper : ‖g w‖≤Real.exp (((1+ρ)/(1-ρ))*A) := by
    rw [← Real.exp_log hgn]
    exact Real.exp_le_exp.2 hlogg
  by_cases hw0 : w=0
  · rw [hw0,sub_self,norm_zero];positivity
  · have he : f w-f 0=w*(g w*deriv f 0) := by
      unfold g
      rw [dslope_of_ne _ hw0,slope_def_field,sub_zero,div_mul_cancel₀ _ hd,mul_comm w,div_mul_cancel₀ _ hw0]
    rw [he,norm_mul,norm_mul]
    have hw1 : ‖w‖≤1 := hw.trans hρ1.le
    calc
      ‖w‖*(‖g w‖*‖deriv f 0‖) ≤ 1*(Real.exp (((1+ρ)/(1-ρ))*A)*‖deriv f 0‖) := by gcongr
      _=‖deriv f 0‖*Real.exp (((1+ρ)/(1-ρ))*(1-Real.log (1/4:ℝ))) := by unfold A;ring

/-- Lower omission plus one controlled anchor give a uniform
normalized upper bound on half of a disk. The proof is an explicit
two-point harmonic Harnack argument, not compactness of a hypothetical
family of extended charts. -/
theorem normalized_extension_upper {P : ℂ→ℂ} {a c D : ℂ} {R b A : ℝ}
    (hR : 0<R) (hb : 0<b) (hb1 : b≤1) (_hA : 0<A) (hD : D≠0)
    (hP : AnalyticOnNhd ℂ P (ball a R))
    (hlow : ∀ w∈ball a R,b*‖D‖≤‖P w-c‖)
    {u z : ℂ} (hu : ‖u-a‖≤R/4) (huA : ‖P u-c‖≤A*‖D‖)
    (hz : ‖z-a‖≤R/2) :
    ‖P z-c‖≤‖D‖*Real.exp (5*(1+Real.log A-Real.log b)) := by
  let g := fun w : ℂ=>(P w-c)/D
  have hga : AnalyticOnNhd ℂ g (ball a R) := fun w hw=>((hP w hw).fun_sub analyticAt_const).fun_div analyticAt_const hD
  have hDn : 0<‖D‖ := norm_pos_iff.2 hD
  have hlowg : ∀ w∈ball a R,b≤‖g w‖ := by
    intro w hw
    unfold g
    rw [norm_div]
    exact (le_div_iff₀ hDn).2 (hlow w hw)
  have huB : u∈ball a R := mem_ball_iff_norm.2 (by linarith)
  have hzB : z∈ball a R := mem_ball_iff_norm.2 (by linarith)
  have haB : a∈ball a R := mem_ball_self hR
  let U := 1+Real.log ‖g u‖-Real.log b
  let V := 1+Real.log ‖g a‖-Real.log b
  let Z := 1+Real.log ‖g z‖-Real.log b
  have hpos : ∀ w∈ball a R,0<1+Real.log ‖g w‖-Real.log b := by
    intro w hw
    have h := Real.log_le_log hb (hlowg w hw)
    linarith
  have hU : 0<U := hpos _ huB
  have hV : 0<V := hpos _ haB
  have hZ : 0<Z := hpos _ hzB
  have hUV : (R-‖u-a‖)*V≤(R+‖u-a‖)*U := (logNorm_harnack_lower hR hb hga hlowg huB).2
  have hVZ : (R-‖z-a‖)*Z≤(R+‖z-a‖)*V := (logNorm_harnack_lower hR hb hga hlowg hzB).1
  have h1 : (3*R/4)*V≤(5*R/4)*U := calc
    _ ≤ (R-‖u-a‖)*V := by gcongr;linarith
    _ ≤ (R+‖u-a‖)*U := hUV
    _ ≤ (5*R/4)*U := by gcongr;linarith
  have h2 : (R/2)*Z≤(3*R/2)*V := calc
    _ ≤ (R-‖z-a‖)*Z := by gcongr;linarith
    _ ≤ (R+‖z-a‖)*V := hVZ
    _ ≤ (3*R/2)*V := by gcongr;linarith
  have hVU : 3*V≤5*U := (mul_le_mul_iff_of_pos_left hR).1 (by nlinarith)
  have hZV : Z≤3*V := (mul_le_mul_iff_of_pos_left hR).1 (by nlinarith)
  have hgU : ‖g u‖≤A := by unfold g;rw [norm_div];exact (div_le_iff₀ hDn).2 huA
  have hlU : 0<‖g u‖ := hb.trans_le (hlowg u huB)
  have hCap : U≤1+Real.log A-Real.log b := by
    have hh := Real.log_le_log hlU hgU
    unfold U
    linarith
  have hlog : Real.log ‖g z‖≤5*(1+Real.log A-Real.log b) := by
    have hlogb : Real.log b≤0 := Real.log_nonpos hb.le hb1
    have hh : Z≤5*U := hZV.trans hVU
    unfold Z at hh
    linarith
  have hzpos : 0<‖g z‖ := hb.trans_le (hlowg z hzB)
  have hgZ : ‖g z‖≤Real.exp (5*(1+Real.log A-Real.log b)) := by
    rw [← Real.exp_log hzpos];exact Real.exp_le_exp.2 hlog
  unfold g at hgZ
  rw [norm_div] at hgZ
  exact (div_le_iff₀ hDn).1 hgZ |>.trans_eq (mul_comm _ _)

/-- Actual inverse chart normalized upper estimate near multiplier one,
assuming only the explicit period-independent omission of the inner
center disk. The anchor and all distortion constants depend on d,R,
not on the actual component or its period. -/
theorem actual_neutral_chart_upper_of_center_omission {d n : ℕ} (hd : 2≤d) {R : ℝ} (hR : 0<R)
    {c ζ : ℂ} (A : HyperbolicMultiplierChart d n c) (hζ : ‖ζ‖=1) (hζp : ζ^(d-1)=1)
    {P : ℂ→ℂ} (hP : AnalyticOnNhd ℂ P (ball (1:ℂ) R))
    (hMatch : EqOn (fun w : ℂ=>P (w^(d-1))) A.ψ
      (ball ζ (min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1))))∩ball 0 1))
    (hOmit : ∀ μ∈ball (1:ℂ) R,P μ∉A.ψ '' ball (0:ℂ) (1/2)) :
    let δ := min (1/4:ℝ) (R/(8*(((d-1:ℕ):ℝ)*2^(d-1))))
    let K := Real.exp (((2-δ)/δ)*(1-Real.log (1/4:ℝ)))
    ∀ μ : ℂ,‖μ-1‖≤R/2→
      ‖P μ-A.ψ 0‖≤‖deriv A.ψ 0‖*Real.exp (5*(1+Real.log K-Real.log (1/8:ℝ))) := by
  dsimp
  let r := min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1)))
  let δ := min (1/4:ℝ) (R/(8*(((d-1:ℕ):ℝ)*2^(d-1))))
  let K := Real.exp (((2-δ)/δ)*(1-Real.log (1/4:ℝ)))
  have hden : 0<((d-1:ℕ):ℝ)*2^(d-1) := by have h : 0<((d-1:ℕ):ℝ) := Nat.cast_pos.2 (by omega);positivity
  have hδ : 0<δ := lt_min (by norm_num) (div_pos hR (by positivity))
  have hδ4 : δ≤1/4 := min_le_left _ _
  have hδr : δ<r := by
    apply lt_min
    · linarith
    · calc
        δ≤R/(8*(((d-1:ℕ):ℝ)*2^(d-1))) := min_le_right _ _
        _ < R/(((d-1:ℕ):ℝ)*2^(d-1)) := by apply div_lt_div_of_pos_left hR hden;linarith
  let w := ((1-δ:ℝ):ℂ)*ζ
  have hwN : ‖w‖=1-δ := by unfold w;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith),hζ,mul_one]
  have hwD : ‖w-ζ‖=δ := by
    unfold w
    rw [show ((1-δ:ℝ):ℂ)*ζ-ζ=(-((δ:ℝ):ℂ))*ζ by push_cast;ring,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ,hζ,mul_one]
  have hw01 : w∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 (by rw [hwN];linarith)
  have hwcap : w∈ball ζ r∩ball (0:ℂ) 1 := ⟨mem_ball_iff_norm.2 (hwD ▸ hδr),hw01⟩
  let u := w^(d-1)
  have huD : ‖u-1‖≤R/4 := by
    have he := norm_pow_sub_pow_le_two (show ‖w‖≤2 by rw [hwN];linarith) (show ‖ζ‖≤2 by rw [hζ];norm_num) (d-1)
    rw [hζp,hwD] at he
    calc
      _ ≤ ((d-1:ℕ):ℝ)*2^(d-1)*δ := he
      _ ≤ ((d-1:ℕ):ℝ)*2^(d-1)*(R/(8*(((d-1:ℕ):ℝ)*2^(d-1)))) := by gcongr;exact min_le_right _ _
      _ = R/8 := by field_simp; exact div_self (Nat.cast_ne_zero.2 (by omega))
      _ ≤ R/4 := by linarith
  have hInj : InjOn A.ψ (ball (0:ℂ) 1) := fun x hx y hy h=>by rw [← A.left_inverse hx,← A.left_inverse hy,h]
  have hD0 : deriv A.ψ 0≠0 := A.ψ_deriv_ne 0 (mem_ball_self one_pos)
  have hlow : ∀ μ∈ball (1:ℂ) R,(1/8:ℝ)*‖deriv A.ψ 0‖≤‖P μ-A.ψ 0‖ := by
    intro μ hμ
    by_contra! hh
    have hsub : ball (0:ℂ) (1/2)⊆ball (0:ℂ) 1 := ball_subset_ball (by norm_num)
    have hquarter := KoebeQuarter.quarter' (by norm_num : 0<(1/2:ℝ)) (A.ψ_analytic.differentiableOn.mono hsub) (hInj.mono hsub)
    apply hOmit μ hμ
    apply hquarter
    rw [mem_ball,dist_eq_norm]
    linarith
  have hupper0 : ‖P u-A.ψ 0‖≤K*‖deriv A.ψ 0‖ := by
    have hq := schlicht_difference_upper A.ψ_analytic hInj (show 0≤1-δ by linarith) (show 1-δ<1 by linarith)
      (w:=w) (by rw [hwN])
    change ‖P (w^(d-1))-A.ψ 0‖≤_
    have hh : P (w^(d-1))=A.ψ w := hMatch hwcap
    rw [hh]
    have he : (1+(1-δ))/(1-(1-δ))=(2-δ)/δ := by ring_nf
    rw [he] at hq
    exact hq.trans_eq (mul_comm _ _)
  intro μ hμ
  exact normalized_extension_upper hR (by norm_num : (0:ℝ)<1/8) (by norm_num) (Real.exp_pos _) hD0 hP hlow huD hupper0 hμ

/-- Uniform Schwarz derivative bound on a smaller disk from a
normalized value bound. -/
theorem analytic_derivative_bound_on_subdisk {f : ℂ→ℂ} {a b : ℂ} {R S K : ℝ}
    (hR : 0<R) (_hS : 0≤S) (_hK : 0≤K) (hf : AnalyticOnNhd ℂ f (ball a R))
    (hB : ∀ w∈ball a R,‖f w-b‖≤K*S) {w : ℂ} (hw : ‖w-a‖≤R/2) :
    ‖deriv f w‖≤(4*K/R)*S := by
  have hsub : ball w (R/2)⊆ball a R := by
    intro v hv
    apply mem_ball_iff_norm.2
    have hh := norm_sub_le (v-w) (a-w)
    rw [show v-w-(a-w)=v-a by ring,norm_sub_rev a w] at hh
    have hvw := mem_ball_iff_norm.1 hv
    linarith
  have hwB : w∈ball a R := mem_ball_iff_norm.2 (by linarith)
  have hmap : MapsTo f (ball w (R/2)) (closedBall (f w) (2*K*S)) := by
    intro v hv
    apply mem_closedBall_iff_norm.2
    have hh := norm_sub_le (f v-b) (f w-b)
    rw [show f v-b-(f w-b)=f v-f w by ring] at hh
    exact hh.trans (by nlinarith [hB v (hsub hv),hB w hwB])
  have h := Complex.norm_deriv_le_div_of_mapsTo_ball (hf.differentiableOn.mono hsub) hmap (half_pos hR)
  calc
    _ ≤ 2*K*S/(R/2) := h
    _=(4*K/R)*S := by ring

/-- A nonvanishing holomorphic normalized derivative cannot vanish
quantitatively near the central half disk when there is a uniform
upper bound and one positive lower anchor. This is a direct Harnack
argument applied to its reciprocal. -/
theorem nonvanishing_lower_of_upper_anchor {g : ℂ→ℂ} {a u z : ℂ} {R M m : ℝ}
    (hR : 0<R) (hM : 1≤M) (hm : 0<m)
    (hg : AnalyticOnNhd ℂ g (ball a R))
    (hne : ∀ w∈ball a R,g w≠0)
    (hupper : ∀ w∈ball a R,‖g w‖≤M)
    (hu : ‖u-a‖≤R/4) (hanchor : m≤‖g u‖)
    (hz : ‖z-a‖≤R/2) :
    Real.exp (-(5*(1+Real.log m⁻¹-Real.log M⁻¹)))≤‖g z‖ := by
  let f := fun w : ℂ=>(g w)⁻¹
  have hf : AnalyticOnNhd ℂ f (ball a R) := fun w hw=>(hg w hw).fun_inv (hne w hw)
  have hMp : 0<M := one_pos.trans_le hM
  have hlow : ∀ w∈ball a R,M⁻¹*‖(1:ℂ)‖≤‖f w-0‖ := by
    intro w hw
    simp only [norm_one,mul_one,sub_zero,f,norm_inv]
    exact inv_anti₀ (norm_pos_iff.2 (hne w hw)) (hupper w hw)
  have hA : ‖f u-0‖≤m⁻¹*‖(1:ℂ)‖ := by
    simp only [norm_one,mul_one,sub_zero,f,norm_inv]
    exact inv_anti₀ hm hanchor
  have hM1 : M⁻¹≤1 := inv_le_one_of_one_le₀ hM
  have he := normalized_extension_upper hR (inv_pos.2 hMp) hM1 (inv_pos.2 hm) one_ne_zero hf hlow hu hA hz
  simp only [norm_one,one_mul,sub_zero,f,norm_inv] at he
  rw [Real.exp_neg]
  have hpos : 0<‖g z‖ := norm_pos_iff.2 (hne z (mem_ball_iff_norm.2 (by linarith)))
  simpa only [inv_inv] using inv_anti₀ (inv_pos.2 hpos) he

/-- Lower derivative bound for actual schlicht maps on every interior
compact radius, from the checked growth proof and Harnack on the
nonvanishing derivative. -/
theorem schlicht_derivative_lower {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ<1) :
    ∃ l : ℝ,0<l ∧ ∀ f : ℂ→ℂ, AnalyticOnNhd ℂ f (ball (0:ℂ) 1) → InjOn f (ball (0:ℂ) 1) →
      ∀ w : ℂ,‖w‖≤ρ→l*‖deriv f 0‖≤‖deriv f w‖ := by
  -- Use a larger disk about the origin. A direct positive-real
  -- logarithmic Harnack gives the lower estimate at the specified
  -- radius, with no need to put that radius in half a disk.
  let r := (1+ρ)/2
  let s := (1+r)/2
  have hr : 0<r := by unfold r;linarith
  have hrs : r<s := by unfold s r;linarith
  have hs : s<1 := by unfold s r;linarith
  have hρr : ρ<r := by unfold r;linarith
  let E := Real.exp (((1+s)/(1-s))*(1-Real.log (1/4:ℝ)))
  have hE : 0<E := Real.exp_pos _
  let M := max 1 (2*E/(s-r))
  have hM : 1≤M := le_max_left _ _
  have hMp : 0<M := one_pos.trans_le hM
  let A := 1-Real.log M⁻¹
  let C := (r+ρ)/(r-ρ)*A
  have hA : 0<A := by
    unfold A
    have h := Real.log_nonpos (inv_pos.2 hMp).le (inv_le_one_of_one_le₀ hM)
    linarith
  let l := Real.exp (-C)
  refine ⟨l,Real.exp_pos _,?_⟩
  intro f hf hinj w hw
  have h0 : (0:ℂ)∈ball (0:ℂ) 1 := mem_ball_self one_pos
  let D := deriv f 0
  have hD : D≠0 := ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hf.differentiableOn hinj h0
  have hDn := norm_pos_iff.2 hD
  let g := fun w : ℂ=>deriv f w/D
  have hga : AnalyticOnNhd ℂ g (ball (0:ℂ) r) := by
    intro w hw
    exact ((hf.deriv_of_isOpen isOpen_ball) _ (ball_subset_ball (hrs.le.trans hs.le) hw)).fun_div analyticAt_const hD
  have hgne : ∀ w∈ball (0:ℂ) r,g w≠0 := fun w hw=>
    div_ne_zero (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hf.differentiableOn hinj (ball_subset_ball (hrs.le.trans hs.le) hw)) hD
  have hUpper : ∀ w∈ball (0:ℂ) r,‖g w‖≤M := by
    intro w hw
    have hwN := mem_ball_zero_iff.1 hw
    have hsub : ball w (s-r)⊆ball (0:ℂ) 1 := by
      intro v hv
      have h := norm_sub_le (v-w) (-w)
      rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h
      have hv' := mem_ball_iff_norm.1 hv
      exact mem_ball_zero_iff.2 (by linarith)
    have hmap : MapsTo f (ball w (s-r)) (closedBall (f w) (2*‖D‖*E)) := by
      intro v hv
      have hv' : ‖v‖≤s := by
        have hh := norm_sub_le (v-w) (-w)
        rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at hh
        have hh' := mem_ball_iff_norm.1 hv
        linarith
      have h1 := schlicht_difference_upper hf hinj (show 0≤s by linarith) hs hv'
      have h2 := schlicht_difference_upper hf hinj (show 0≤s by linarith) hs (w:=w) (by linarith)
      apply mem_closedBall_iff_norm.2
      have hh := norm_sub_le (f v-f 0) (f w-f 0)
      rw [show f v-f 0-(f w-f 0)=f v-f w by ring] at hh
      exact hh.trans (by change _≤2*‖D‖*E; change ‖f v-f 0‖≤‖D‖*E at h1;change ‖f w-f 0‖≤‖D‖*E at h2;nlinarith)
    have h := Complex.norm_deriv_le_div_of_mapsTo_ball (hf.differentiableOn.mono hsub) hmap (sub_pos.2 hrs)
    unfold g
    rw [norm_div]
    apply (div_le_iff₀ hDn).2
    exact h.trans (by
      calc
        _=(2*E/(s-r))*‖D‖ := by ring
        _≤M*‖D‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hg0 : g 0=1 := by unfold g D;rw [div_self (show deriv f 0≠0 from hD)]
  let j := fun w=>(g w)⁻¹
  have hj : AnalyticOnNhd ℂ j (ball (0:ℂ) r) := fun w hw=>(hga w hw).fun_inv (hgne w hw)
  have hlow : ∀ w∈ball (0:ℂ) r,M⁻¹≤‖j w‖ := by
    intro w hw
    unfold j
    rw [norm_inv]
    exact inv_anti₀ (norm_pos_iff.2 (hgne w hw)) (hUpper w hw)
  have hwB : w∈ball (0:ℂ) r := mem_ball_zero_iff.2 (hw.trans_lt hρr)
  have hj0 : j 0=1 := by unfold j;rw [hg0,inv_one]
  have hh := (logNorm_harnack_lower hr (inv_pos.2 hMp) hj hlow hwB).1
  rw [sub_zero,hj0,norm_one,Real.log_one,add_zero] at hh
  let B := 1+Real.log ‖j w‖-Real.log M⁻¹
  have hB : 0<B := by unfold B;have h := Real.log_le_log (inv_pos.2 hMp) (hlow w hwB);linarith
  have he : (r-ρ)*B≤(r+ρ)*A := calc
    _≤(r-‖w‖)*B := by gcongr
    _≤(r+‖w‖)*A := hh
    _≤_ := by gcongr
  have hBupper : B≤C := by
    unfold C
    calc
      B≤(r+ρ)*A/(r-ρ) := (le_div_iff₀ (sub_pos.2 hρr)).2 (by nlinarith)
      _=_ := by ring
  have hlog : Real.log ‖j w‖≤C := by
    have h := Real.log_nonpos (inv_pos.2 hMp).le (inv_le_one_of_one_le₀ hM)
    unfold B at hBupper
    linarith
  have hjp : 0<‖j w‖ := (inv_pos.2 hMp).trans_le (hlow w hwB)
  have hbound : ‖j w‖≤Real.exp C := by rw [← Real.exp_log hjp];exact Real.exp_le_exp.2 hlog
  unfold j at hbound
  rw [norm_inv] at hbound
  have hlower : l≤‖g w‖ := by
    unfold l;rw [Real.exp_neg]
    simpa only [inv_inv] using inv_anti₀ (inv_pos.2 (norm_pos_iff.2 (hgne w hwB))) hbound
  unfold g at hlower
  rw [norm_div] at hlower
  exact (le_div_iff₀ hDn).1 hlower

end GeneralMultibrot.UnboundedChartDistortion
