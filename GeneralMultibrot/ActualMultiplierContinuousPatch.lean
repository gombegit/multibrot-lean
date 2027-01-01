/- Private GeneralMultibrot research development.
A genuine local inverse in the multiplier variable can be patched
continuously into the hyperbolic component on the entire unit disk.
For d>2 this is NOT an asserted global holomorphic inverse multiplier.
The cutoff uses the actual conformal coordinate of the component. -/
module
public import GeneralMultibrot.UnboundedParameterChart
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualMultiplierContinuousPatch
set_option maxHeartbeats 1000000

theorem actual_continuous_multiplier_patch {d:ℕ} (hd:2≤d)
    {P A:ℂ→ℂ} {s:ℝ} (hs:0<s)
    (hA:ContinuousOn A (ball (0:ℂ) 1))
    (hEq:EqOn (fun ζ:ℂ=>P (ζ^(d-1))) A (ball 1 s∩ball 0 1)) :
    ∃ r:ℝ,0<r ∧ r≤1/2 ∧ ∃ ψ:ℂ→ℂ,
      EqOn ψ P (ball 1 r) ∧ ContinuousOn ψ (ball 0 1) ∧
      ψ '' ball 0 1⊆A '' ball 0 1 ∧ ψ 0=A 0 := by
  classical
  let Q : ℂ→ℂ := fun μ=>Complex.ofReal (max (1/2:ℝ) μ.re)+I*(μ.im:ℂ)
  have hQc : Continuous Q := by dsimp [Q];fun_prop
  have hQr (μ:ℂ) : 0<(Q μ).re := by
    simp only [Q,add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
    exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ _)
  have hQone : Q 1=1 := by norm_num [Q]
  have hQeq {μ:ℂ} (h:‖μ-1‖<1/2) : Q μ=μ := by
    have hx := (Complex.abs_re_le_norm (μ-1)).trans_lt h
    rw [sub_re,one_re] at hx
    have hm : (1/2:ℝ)≤μ.re := by linarith [(abs_lt.mp hx).1]
    have hm' : (2:ℝ)⁻¹≤μ.re := by simpa [one_div] using hm
    apply Complex.ext <;> simp [Q,max_eq_right hm,max_eq_right hm']
  let B : ℂ→ℂ := fun μ=>exp (log (Q μ)/((d-1:ℕ):ℂ))
  have hD : ((d-1:ℕ):ℂ)≠0 := Nat.cast_ne_zero.2 (by omega)
  have hBc : Continuous B := by
    apply continuous_iff_continuousAt.2
    intro μ
    have hlog : ContinuousAt log (Q μ) := (Complex.hasDerivAt_log (Or.inl (hQr μ))).continuousAt
    exact (continuous_exp.continuousAt.comp ((hlog.comp hQc.continuousAt).div_const _))
  have hB1 : B 1=1 := by simp [B,hQone]
  have hPow {μ:ℂ} (h:‖μ-1‖<1/2) : (B μ)^(d-1)=μ := by
    have hμnz : μ≠0 := by
      intro he;rw [he,zero_sub,norm_neg,norm_one] at h;norm_num at h
    unfold B
    rw [←exp_nat_mul,hQeq h]
    have he : ((d-1:ℕ):ℂ)*(log μ/((d-1:ℕ):ℂ))=log μ := mul_div_cancel₀ _ hD
    rw [he,exp_log hμnz]
  have hBD {μ:ℂ} (h:‖μ-1‖<1/2) (hm:μ∈ball (0:ℂ) 1) : B μ∈ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff] at hm ⊢
    by_contra! hb
    have hp := one_le_pow₀ hb (n:=d-1)
    rw [←norm_pow,hPow h] at hp
    exact (not_le_of_gt hm) hp
  have hnear : ∀ᶠ μ in 𝓝 (1:ℂ),B μ∈ball (1:ℂ) s := by
    have h := hBc.continuousAt.eventually (ball_mem_nhds (B 1) hs)
    simpa [hB1] using h
  obtain ⟨ρ,hρ,hρB⟩ := Metric.mem_nhds_iff.1 (show {μ:ℂ | B μ∈ball 1 s}∈𝓝 (1:ℂ) from hnear)
  let R := min (1/2:ℝ) ρ
  let r := R/2
  have hR : 0<R := lt_min (by norm_num) hρ
  have hr : 0<r := by dsimp [r];positivity
  have hRr : r<R := by dsimp [r];linarith
  have hRhalf : R≤1/2 := min_le_left _ _
  have hrhalf : r≤1/2 := hRr.le.trans hRhalf
  have hRρ : R≤ρ := min_le_right _ _
  let cutoff : ℂ→ℝ := fun μ=>min 1 (max 0 ((R-‖μ-1‖)/(R-r)))
  have hcutoffc : Continuous cutoff := by dsimp [cutoff];fun_prop
  have hcutoff0 (μ:ℂ) : 0≤cutoff μ := by unfold cutoff;exact le_min zero_le_one (le_max_left _ _)
  have hcutoff1 (μ:ℂ) : cutoff μ≤1 := min_le_left _ _
  have hcutoffzero {μ:ℂ} (h:R≤‖μ-1‖) : cutoff μ=0 := by
    have hq : (R-‖μ-1‖)/(R-r)≤0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hRr.le)
    simp [cutoff,max_eq_left hq]
  have hcutoffone {μ:ℂ} (h:‖μ-1‖≤r) : cutoff μ=1 := by
    have hq : 1≤(R-‖μ-1‖)/(R-r) := by
      rw [le_div_iff₀ (sub_pos.mpr hRr),one_mul]
      linarith
    exact min_eq_left (hq.trans (le_max_right _ _))
  let Z : ℂ→ℂ := fun μ=>(cutoff μ:ℂ)*B μ
  have hZc : Continuous Z := by dsimp [Z];fun_prop
  have hZm : MapsTo Z (ball (0:ℂ) 1) (ball 0 1) := by
    intro μ hm
    by_cases h:R≤‖μ-1‖
    · simp [Z,hcutoffzero h,mem_ball_zero_iff]
    · have hclose : ‖μ-1‖<1/2 := (lt_of_not_ge h).trans_le hRhalf
      have hb := mem_ball_zero_iff.1 (hBD hclose hm)
      rw [mem_ball_zero_iff,show Z μ=(cutoff μ:ℂ)*B μ from rfl,norm_mul,norm_real,Real.norm_of_nonneg (hcutoff0 μ)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hcutoff1 μ)).trans_lt hb
  let ψ : ℂ→ℂ := fun μ=>if μ∈ball 1 r then P μ else A (Z μ)
  have hψP : EqOn ψ P (ball 1 r) := fun μ h=>by simp only [ψ,if_pos h]
  have hψZ : EqOn ψ (A∘Z) (ball 0 1) := by
    intro μ hm
    by_cases h:μ∈ball (1:ℂ) r
    · have hnorm : ‖μ-1‖<r := mem_ball_iff_norm.1 h
      have hclose : ‖μ-1‖<1/2 := hnorm.trans_le hrhalf
      have hZB : Z μ=B μ := by simp [Z,hcutoffone hnorm.le]
      have hBρ : μ∈ball (1:ℂ) ρ := mem_ball_iff_norm.2
        (hnorm.trans_le (hRr.le.trans hRρ))
      have hBmem : B μ∈ball (1:ℂ) s∩ball (0:ℂ) 1 := ⟨hρB hBρ,hBD hclose hm⟩
      have he := hEq hBmem
      change P ((B μ)^(d-1))=A (B μ) at he
      rw [hPow hclose] at he
      change ψ μ=A (Z μ)
      rw [hψP h,hZB];exact he
    · simp only [ψ,if_neg h,Function.comp_apply]
  have hψc : ContinuousOn ψ (ball 0 1) := (hA.comp hZc.continuousOn hZm).congr hψZ
  have hψim : ψ '' ball 0 1⊆A '' ball 0 1 := by
    rintro _ ⟨μ,hm,rfl⟩
    exact ⟨Z μ,hZm hm,(hψZ hm).symm⟩
  have hψ0 : ψ 0=A 0 := by
    have h0 : (0:ℂ)∈ball (0:ℂ) 1 := mem_ball_self one_pos
    rw [hψZ h0,Function.comp_apply]
    have hcutoffz : cutoff 0=0 := hcutoffzero (by simpa using hRhalf.trans (by norm_num : (1/2:ℝ)≤1))
    simp [Z,hcutoffz]
  exact ⟨r,hr,hrhalf,ψ,hψP,hψc,hψim,hψ0⟩


theorem actual_uniform_continuous_multiplier_patch {d:ℕ} (hd:2≤d)
    {s:ℝ} (hs:0<s) :
    ∃ r:ℝ,0<r ∧ r≤1/2 ∧ ∀ P A:ℂ→ℂ,
      ContinuousOn A (ball (0:ℂ) 1) →
      EqOn (fun ζ:ℂ=>P (ζ^(d-1))) A (ball 1 s∩ball 0 1) → ∃ ψ:ℂ→ℂ,
      EqOn ψ P (ball 1 r) ∧ ContinuousOn ψ (ball 0 1) ∧
      ψ '' ball 0 1⊆A '' ball 0 1 ∧ ψ 0=A 0 := by
  classical
  let Q : ℂ→ℂ := fun μ=>Complex.ofReal (max (1/2:ℝ) μ.re)+I*(μ.im:ℂ)
  have hQc : Continuous Q := by dsimp [Q];fun_prop
  have hQr (μ:ℂ) : 0<(Q μ).re := by
    simp only [Q,add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
    exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ _)
  have hQone : Q 1=1 := by norm_num [Q]
  have hQeq {μ:ℂ} (h:‖μ-1‖<1/2) : Q μ=μ := by
    have hx := (Complex.abs_re_le_norm (μ-1)).trans_lt h
    rw [sub_re,one_re] at hx
    have hm : (1/2:ℝ)≤μ.re := by linarith [(abs_lt.mp hx).1]
    have hm' : (2:ℝ)⁻¹≤μ.re := by simpa [one_div] using hm
    apply Complex.ext <;> simp [Q,max_eq_right hm,max_eq_right hm']
  let B : ℂ→ℂ := fun μ=>exp (log (Q μ)/((d-1:ℕ):ℂ))
  have hD : ((d-1:ℕ):ℂ)≠0 := Nat.cast_ne_zero.2 (by omega)
  have hBc : Continuous B := by
    apply continuous_iff_continuousAt.2
    intro μ
    have hlog : ContinuousAt log (Q μ) := (Complex.hasDerivAt_log (Or.inl (hQr μ))).continuousAt
    exact (continuous_exp.continuousAt.comp ((hlog.comp hQc.continuousAt).div_const _))
  have hB1 : B 1=1 := by simp [B,hQone]
  have hPow {μ:ℂ} (h:‖μ-1‖<1/2) : (B μ)^(d-1)=μ := by
    have hμnz : μ≠0 := by
      intro he;rw [he,zero_sub,norm_neg,norm_one] at h;norm_num at h
    unfold B
    rw [←exp_nat_mul,hQeq h]
    have he : ((d-1:ℕ):ℂ)*(log μ/((d-1:ℕ):ℂ))=log μ := mul_div_cancel₀ _ hD
    rw [he,exp_log hμnz]
  have hBD {μ:ℂ} (h:‖μ-1‖<1/2) (hm:μ∈ball (0:ℂ) 1) : B μ∈ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff] at hm ⊢
    by_contra! hb
    have hp := one_le_pow₀ hb (n:=d-1)
    rw [←norm_pow,hPow h] at hp
    exact (not_le_of_gt hm) hp
  have hnear : ∀ᶠ μ in 𝓝 (1:ℂ),B μ∈ball (1:ℂ) s := by
    have h := hBc.continuousAt.eventually (ball_mem_nhds (B 1) hs)
    simpa [hB1] using h
  obtain ⟨ρ,hρ,hρB⟩ := Metric.mem_nhds_iff.1 (show {μ:ℂ | B μ∈ball 1 s}∈𝓝 (1:ℂ) from hnear)
  let R := min (1/2:ℝ) ρ
  let r := R/2
  have hR : 0<R := lt_min (by norm_num) hρ
  have hr : 0<r := by dsimp [r];positivity
  have hRr : r<R := by dsimp [r];linarith
  have hRhalf : R≤1/2 := min_le_left _ _
  have hrhalf : r≤1/2 := hRr.le.trans hRhalf
  have hRρ : R≤ρ := min_le_right _ _
  let cutoff : ℂ→ℝ := fun μ=>min 1 (max 0 ((R-‖μ-1‖)/(R-r)))
  have hcutoffc : Continuous cutoff := by dsimp [cutoff];fun_prop
  have hcutoff0 (μ:ℂ) : 0≤cutoff μ := by unfold cutoff;exact le_min zero_le_one (le_max_left _ _)
  have hcutoff1 (μ:ℂ) : cutoff μ≤1 := min_le_left _ _
  have hcutoffzero {μ:ℂ} (h:R≤‖μ-1‖) : cutoff μ=0 := by
    have hq : (R-‖μ-1‖)/(R-r)≤0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hRr.le)
    simp [cutoff,max_eq_left hq]
  have hcutoffone {μ:ℂ} (h:‖μ-1‖≤r) : cutoff μ=1 := by
    have hq : 1≤(R-‖μ-1‖)/(R-r) := by
      rw [le_div_iff₀ (sub_pos.mpr hRr),one_mul]
      linarith
    exact min_eq_left (hq.trans (le_max_right _ _))
  let Z : ℂ→ℂ := fun μ=>(cutoff μ:ℂ)*B μ
  have hZc : Continuous Z := by dsimp [Z];fun_prop
  have hZm : MapsTo Z (ball (0:ℂ) 1) (ball 0 1) := by
    intro μ hm
    by_cases h:R≤‖μ-1‖
    · simp [Z,hcutoffzero h,mem_ball_zero_iff]
    · have hclose : ‖μ-1‖<1/2 := (lt_of_not_ge h).trans_le hRhalf
      have hb := mem_ball_zero_iff.1 (hBD hclose hm)
      rw [mem_ball_zero_iff,show Z μ=(cutoff μ:ℂ)*B μ from rfl,norm_mul,norm_real,Real.norm_of_nonneg (hcutoff0 μ)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hcutoff1 μ)).trans_lt hb
  refine ⟨r,hr,hrhalf,?_⟩
  intro P A hA hEq
  let ψ : ℂ→ℂ := fun μ=>if μ∈ball 1 r then P μ else A (Z μ)
  have hψP : EqOn ψ P (ball 1 r) := fun μ h=>by simp only [ψ,if_pos h]
  have hψZ : EqOn ψ (A∘Z) (ball 0 1) := by
    intro μ hm
    by_cases h:μ∈ball (1:ℂ) r
    · have hnorm : ‖μ-1‖<r := mem_ball_iff_norm.1 h
      have hclose : ‖μ-1‖<1/2 := hnorm.trans_le hrhalf
      have hZB : Z μ=B μ := by simp [Z,hcutoffone hnorm.le]
      have hBρ : μ∈ball (1:ℂ) ρ := mem_ball_iff_norm.2
        (hnorm.trans_le (hRr.le.trans hRρ))
      have hBmem : B μ∈ball (1:ℂ) s∩ball (0:ℂ) 1 := ⟨hρB hBρ,hBD hclose hm⟩
      have he := hEq hBmem
      change P ((B μ)^(d-1))=A (B μ) at he
      rw [hPow hclose] at he
      change ψ μ=A (Z μ)
      rw [hψP h,hZB];exact he
    · simp only [ψ,if_neg h,Function.comp_apply]
  have hψc : ContinuousOn ψ (ball 0 1) := (hA.comp hZc.continuousOn hZm).congr hψZ
  have hψim : ψ '' ball 0 1⊆A '' ball 0 1 := by
    rintro _ ⟨μ,hm,rfl⟩
    exact ⟨Z μ,hZm hm,(hψZ hm).symm⟩
  have hψ0 : ψ 0=A 0 := by
    have h0 : (0:ℂ)∈ball (0:ℂ) 1 := mem_ball_self one_pos
    rw [hψZ h0,Function.comp_apply]
    have hcutoffz : cutoff 0=0 := hcutoffzero (by simpa using hRhalf.trans (by norm_num : (1/2:ℝ)≤1))
    simp [Z,hcutoffz]
  exact ⟨ψ,hψP,hψc,hψim,hψ0⟩

end GeneralMultibrot.ActualMultiplierContinuousPatch
