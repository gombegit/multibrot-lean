/- Actual power-form Schottky estimate for small physical round capture.
No unproved exponent or complex-analytic input. -/
module
public import GeneralMultibrot.ActualMotionQuasisymmetry
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ElementarySchottkyConsequences
open GeneralMultibrot.UnboundedDelaySchottky
namespace GeneralMultibrot.UnboundedActualCaptureSchottkyPower
set_option maxHeartbeats 2400000

theorem actual_capture_schottky_power :
    ∃ E:ℝ,1≤E∧∀q:ℂ → ℂ,DifferentiableOn ℂ q (ball 0 1) →
      (∀s∈ball (0:ℂ) 1,q s≠0∧q s≠1) →
      ∀a:ℝ,0<a → a≤1/3 → ‖q 0‖≤a^E → ∀s∈ball (0:ℂ) (1/2),‖q s‖<a:=by
  obtain ⟨S,hS⟩:=schottky.along 1 (1/8:ℝ) (3/4:ℝ) (by norm_num)
  obtain ⟨T,hT,hH⟩:=harnack_log (R:=3/4) (ρ:=1/2) (by norm_num) (by norm_num)
  let M:=max 1 S+1
  have hM1:1≤M:=by dsimp [M];linarith [le_max_left (1:ℝ) S]
  have hM:0<M:=by linarith
  let E:=T+T*Real.log M/Real.log 3+1
  have hlogM:0≤Real.log M:=Real.log_nonneg hM1
  have hlog3:0<Real.log 3:=Real.log_pos (by norm_num)
  have hE1:1≤E:=by
    unfold E
    have h:=div_nonneg (mul_nonneg (show 0≤T by linarith) hlogM) hlog3.le
    linarith
  refine ⟨E,hE1,?_⟩
  intro g hg h01 a ha ha1 hg0 s hs
  have haOne:a≤1:=ha1.trans (by norm_num)
  have haPow:a^E≤1:=Real.rpow_le_one ha.le haOne (by linarith)
  have hg01:‖g 0‖≤1:=hg0.trans haPow
  have hs':‖s‖≤1/2:=(mem_ball_zero_iff.1 hs).le
  have hBg:∀ z∈ball (0:ℂ) (3/4),‖g z‖<M:=by
    intro z hz
    have hz1:‖z‖≤3/4:=(mem_ball_zero_iff.1 hz).le
    have hgB:∀ x∈segment ℝ (0:ℂ) z,ball x (1/8)⊆ball 0 1:=by
      intro x hx w hw
      rw [segment_eq_image'] at hx
      obtain ⟨t,ht,rfl⟩:=hx
      simp only [sub_zero,zero_add] at hw
      rw [mem_ball_iff_norm] at hw
      have htN:‖(t:ℝ) • z‖≤3/4:=by
        rw [norm_smul,Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz1
      rw [mem_ball_zero_iff]
      linarith [norm_le_norm_sub_add w (t•z)]
    have hh:=hS g 0 z (by simpa using hz1)
      (fun x hx=>⟨hg.mono (hgB x hx),fun v hv=>h01 v (hgB x hx hv)⟩) hg01
    exact hh.trans_lt (by dsimp [M];linarith [le_max_right (1:ℝ) S])
  have hg' := hg.mono (ball_subset_ball (by norm_num : (3/4:ℝ)≤1))
  have hN:∀ z∈ball (0:ℂ) (3/4),g z≠0∧‖g z‖<M:=fun z hz=>
    ⟨(h01 z (ball_subset_ball (by norm_num : (3/4:ℝ)≤1) hz)).1,hBg z hz⟩
  have h0B:(0:ℂ)∈ball (0:ℂ) (3/4):=mem_ball_self (by norm_num)
  have hsB:s∈ball (0:ℂ) (3/4):=mem_ball_zero_iff.2 (hs'.trans_lt (by norm_num))
  have h0pos:0<‖g 0‖:=norm_pos_iff.2 (hN 0 h0B).1
  have hspos:0<‖g s‖:=norm_pos_iff.2 (hN s hsB).1
  have hHH:=hH g M hM hg' hN 0 s (by simp) hs' (Or.inl rfl)
  have hlogA:Real.log a≤-Real.log 3:=by
    have hh:=Real.log_le_log ha ha1
    rwa [one_div,Real.log_inv] at hh
  have hAlog:0 < -Real.log a:=by linarith only [hlogA,hlog3]
  have hGlog:Real.log ‖g 0‖≤E*Real.log a:=by
    have hh:=Real.log_le_log h0pos hg0
    rw [Real.log_rpow ha] at hh
    linarith only [hh]
  have hExtra:T*Real.log M≤(T*Real.log M/Real.log 3)*(-Real.log a):=by
    have hCoeff:0≤T*Real.log M/Real.log 3:=by positivity
    have h1:=mul_le_mul_of_nonneg_left (show Real.log 3≤-Real.log a by linarith only [hlogA]) hCoeff
    have he:(T*Real.log M/Real.log 3)*Real.log 3=T*Real.log M:=by field_simp
    rw [he] at h1
    exact h1
  have hGain:T*(Real.log M-Real.log a)<Real.log M-Real.log ‖g 0‖:=by
    unfold E at hGlog
    linarith only [hGlog,hExtra,hAlog,hlogM]
  rw [Real.log_div hM.ne' h0pos.ne',Real.log_div hM.ne' hspos.ne'] at hHH
  have hFinal:Real.log M-Real.log a<Real.log M-Real.log ‖g s‖:=by
    have hh:=hGain.trans_le hHH
    apply lt_of_not_ge
    intro hh'
    have hh'' := mul_le_mul_of_nonneg_left hh' (show 0≤T by linarith)
    linarith only [hh,hh'']
  exact (Real.log_lt_log_iff hspos ha).1 (by linarith only [hFinal])

end GeneralMultibrot.UnboundedActualCaptureSchottkyPower
