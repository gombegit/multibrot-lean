/- Degree-neutral true correction at the positive child parameter.
The involutive chi-coordinate centers the Riemann chart at the
physical critical point. The explicit physical log path avoids that
point, hence can be exchanged for the true half-radius path. -/
module
public import GeneralMultibrot.ActualStageCLogPath
public import GeneralMultibrot.ActualBasinRadialInvariant
public import GeneralMultibrot.ActualCriticalStageE
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real unitInterval
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1800000

lemma chi_holo {q:ℝ}(hq:0<q)(hq1:q≤1):
    DifferentiableOn ℂ (chi q) (ball 0 1):=by
  unfold chi
  exact (by fun_prop : DifferentiableOn ℂ (fun b:ℂ=>(1-b)-q*(1+b)) (ball 0 1)).div
    (by fun_prop) (fun b hb=>chi_den_ne hq hq1 (mem_ball_zero_iff.1 hb).le)

lemma chi_open {q:ℝ}(hq:0<q)(hq1:q≤1){b:ℂ}(hb:‖b‖<1):‖chi q b‖<1:=by
  have he:=normSq_chi hq hq1 hb.le
  have hd:0<‖(1-b)+q*(1+b)‖^2:=pow_pos (norm_pos_iff.2 (chi_den_ne hq hq1 hb.le)) _
  have hb':0<1-‖b‖^2:=by nlinarith [norm_nonneg b]
  have hp:0<4*q*(1-‖b‖^2):=by positivity
  rw [←he] at hp
  have hh:=pos_of_mul_pos_right hp hd.le
  -- The factor ordering is handled by the positive physical denominator.
  nlinarith [norm_nonneg (chi q b)]

lemma chi_open_bij {q:ℝ}(hq:0<q)(hq1:q≤1):
    BijOn (chi q) (ball 0 1) (ball 0 1):=by
  refine ⟨fun b hb=>mem_ball_zero_iff.2 (chi_open hq hq1 (mem_ball_zero_iff.1 hb)),?_,?_⟩
  · intro x hx y hy he
    have h:=congrArg (chi q) he
    rwa [chi_chi hq hq1 (mem_ball_zero_iff.1 hx).le,chi_chi hq hq1 (mem_ball_zero_iff.1 hy).le] at h
  · intro x hx
    exact ⟨chi q x,mem_ball_zero_iff.2 (chi_open hq hq1 (mem_ball_zero_iff.1 hx)),chi_chi hq hq1 (mem_ball_zero_iff.1 hx).le⟩

lemma chi_centered_chart {B:ℂ→ℂ}(hB:JordanChart B){q:ℝ}(hq:0<q)(hq1:q≤1):
    JordanChart (B∘chi q):=by
  have hMaps:MapsTo (chi q) (closedBall 0 1) (closedBall 0 1):=
    fun z hz=>mem_closedBall_zero_iff.2 (norm_chi_le hq hq1 (mem_closedBall_zero_iff.1 hz))
  refine ⟨hB.cont.comp ?_ hMaps,?_,hB.diff.comp (chi_holo hq hq1) (chi_open_bij hq hq1).mapsTo⟩
  · unfold chi
    exact (by fun_prop : ContinuousOn (fun b:ℂ=>(1-b)-q*(1+b)) (closedBall 0 1)).div
      (by fun_prop) (fun b hb=>chi_den_ne hq hq1 (mem_closedBall_zero_iff.1 hb))
  · intro x hx y hy he
    have h:=hB.inj (hMaps hx) (hMaps hy) he
    have hh:=congrArg (chi q) h
    rwa [chi_chi hq hq1 (mem_closedBall_zero_iff.1 hx),chi_chi hq hq1 (mem_closedBall_zero_iff.1 hy)] at hh

/-- Physical Christ-centered radial replacement. The initial
log leg starts away from both 0 and the unit circle by δ. -/
theorem actual_positive_stage_E_geometry {U:Set ℂ}{B:ℂ→ℂ}(hB:JordanChart B)
    (hBo:BijOn B (ball 0 1) U)
    {q δ:ℝ}(hq:0<q)(hq1:q≤1)(hδ:0<δ)(hδ1:δ≤1/2)
    {b₀ b u L:ℂ}{θ:ℝ}(hb₀:‖b₀‖≤1)(hb:‖b‖≤1)(hu:‖u‖=1)
    (hcrit:B b₀=0)(hzero:chi q b₀=0)
    (hL:L.re≤0)(hLog:exp L=chi q b)(hθ:exp (θ*Complex.I)=chi q u)
    (hLow:δ≤‖exp L‖)(hHigh:‖exp L‖≤1-δ)
    {E:Set ℂ}(hEn:E.Nonempty)
    (hOnly:∀ v∈closedBall (0:ℂ) 1,v≠b₀→B v∉E)
    (D:ClosedBasinDisc U 0)
    {y:ℂ}(R:Path (B u) y)(hR:∀t,R t∉E)
    {ℓ:ℝ}(hℓ:0≤ℓ)
    (hShort:Short Eᶜ (ed E)
      ((mapOn (kapP hq hq1 hL hb hu.le hLog hθ) hB.cont
        (fun t=>mem_closedBall_zero_iff.2 (kap_norm hq hq1 hL t.property.1))).trans R) ℓ):
      ∃ u':ℂ,∃ hu':‖u'‖=1, D.Ψ u'=B u∧
      ∃ R':Path (D.Ψ u') y,(∀t,R' t=R t)∧
        Short Eᶜ (ed E) ((D.jordan.rad (q:=1/2) (by norm_num) (by norm_num) hu').trans R')
        ((16*(256*(2*‖π*Complex.I-L‖+2*|θ-π|+1)/δ+2)+1)*(1+ℓ)):=by
  let C:=B∘chi q
  let hC:=chi_centered_chart hB hq hq1
  have hCo:BijOn C (ball 0 1) U:=hBo.comp (chi_open_bij hq hq1)
  have hChi0:chi q 0=b₀:=by rw [←hzero,chi_chi hq hq1 hb₀]
  have hC0:C 0=0:=by dsimp [C];rw [hChi0,hcrit]
  have hD0:=closedDisc_zero D
  have hOnlyC (v:ℂ)(hv:v∈closedBall 0 1)(hv0:v≠0):C v∉E:=by
    apply hOnly _ (mem_closedBall_zero_iff.2 (norm_chi_le hq hq1 (mem_closedBall_zero_iff.1 hv)))
    intro he
    have hh:=congrArg (chi q) he
    rw [chi_chi hq hq1 (mem_closedBall_zero_iff.1 hv),hzero] at hh
    exact hv0 hh
  let w:=chi q u
  have hw:‖w‖=1:=norm_chi_eq hq hq1 hu
  have hLand:C w=B u:=by dsimp [C,w];rw [chi_chi hq hq1 hu.le]
  let R₁:Path (C w) y:=R.cast hLand rfl
  let κ₂:Path (exp L) w:=⟨⟨fun t=>exp (ell L θ t),by unfold ell;fun_prop⟩,
    by simp [ell_zero],by change exp (ell L θ (1:ℝ))=w;rw [ell_one,hθ]⟩
  have hκ₂ (t:unitInterval):κ₂ t∈closedBall (0:ℂ) 1:=
    mem_closedBall_zero_iff.2 (norm_exp_le (ell_re (θ:=θ) hL t.property.1).2)
  have hκ₂low (t:unitInterval):δ≤‖κ₂ t‖:=by
    change δ≤‖exp (ell L θ t)‖
    rw [norm_exp] at hLow ⊢
    exact hLow.trans (Real.exp_le_exp.2 (ell_re (θ:=θ) hL t.property.1).1)
  let κ₁:Path ((1/2:ℝ)*w) w:=⟨⟨fun t=>rd (1/2) w t,by unfold rd;fun_prop⟩,
    by simp [rd_zero],by simp [rd_one]⟩
  have hκ₁ (t:unitInterval):κ₁ t∈closedBall (0:ℂ) 1:=rd_mem (by norm_num) (by norm_num) hw t
  let Λ:=2*‖π*Complex.I-L‖+2*|θ-π|+1
  have hΛ:1≤Λ:=by dsimp [Λ];linarith [norm_nonneg (π*Complex.I-L),abs_nonneg (θ-π)]
  have hLip1 (s t:unitInterval):‖κ₁ s-κ₁ t‖≤Λ*|(s:ℝ)-t|:=
    (rd_sub (by norm_num) (by norm_num) hw s t).trans (le_mul_of_one_le_left (abs_nonneg _) hΛ)
  have hLip2 (s t:unitInterval):‖κ₂ s-κ₂ t‖≤Λ*|(s:ℝ)-t|:=by
    apply (exp_sub_le (ell_re (θ:=θ) hL s.property.1).2 (ell_re (θ:=θ) hL t.property.1).2).trans
    apply (ell_sub L θ s t).trans
    exact mul_le_mul_of_nonneg_right (by dsimp [Λ];linarith) (abs_nonneg _)
  have hShort':Short Eᶜ (ed E) ((mapOn κ₂ hC.cont hκ₂).trans R₁) ℓ:=by
    refine short_of_eq ?_ hShort
    intro t
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs <;> rfl
  have hSwap:=swap hC hEn (P:=({0}:Set ℂ)) (fun v hv he=>hOnlyC v hv (by simpa using he))
    κ₁ κ₂ hδ (hδ1.trans (by norm_num)) (by linarith [hΛ]) hκ₁ hκ₂
    (fun t z hz=>by rw [mem_singleton_iff.1 hz,sub_zero];exact hδ1.trans (rd_norm (by norm_num) (by norm_num) hw t.property).1)
    (fun t z hz=>by rw [mem_singleton_iff.1 hz,sub_zero];exact hκ₂low t)
    (by rw [norm_mul,hw,norm_real];norm_num;linarith)
    (hHigh.trans (by linarith)) hLip1 hLip2 (fun t=>hR t) hℓ hShort'
  have hRad:Short Eᶜ (ed E) ((hC.rad (q:=1/2) (by norm_num) (by norm_num) hw).trans R₁)
      (16*(256*Λ/δ+2)+ℓ):=hSwap
  have hDo:BijOn D.Ψ (ball 0 1) U:=D.ψbij.congr (fun z hz=>(D.eqOpen hz).symm)
  obtain ⟨ω,hω,hRot⟩:=actual_closed_chart_rotation hC D.jordan hCo hDo (hC0.trans hD0.symm)
  let u':=ω*w
  have hu':‖u'‖=1:=by dsimp [u'];rw [norm_mul,hω,hw,mul_one]
  have hLand':D.Ψ u'=B u:=(hRot w (mem_closedBall_zero_iff.2 hw.le)).symm.trans hLand
  let R':Path (D.Ψ u') y:=R.cast hLand' rfl
  have hRadEq:=actual_same_center_radial_path hC D.jordan hCo hDo (hC0.trans hD0.symm)
    hw hu' (hLand.trans hLand'.symm)
  have hFinal:Short Eᶜ (ed E) ((D.jordan.rad (q:=1/2) (by norm_num) (by norm_num) hu').trans R')
      (16*(256*Λ/δ+2)+ℓ):=by
    refine short_of_eq ?_ hRad
    intro t
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs
    · exact hRadEq _
    · rfl
  refine ⟨u',hu',hLand',R',fun _=>rfl,hFinal.mono ?_⟩
  dsimp [Λ]
  have hPos:0≤16*(256*(2*‖π*Complex.I-L‖+2*|θ-π|+1)/δ+2):=by positivity
  nlinarith [mul_nonneg hPos hℓ]

end GeneralMultibrot.ActualMotionQuasisymmetry
