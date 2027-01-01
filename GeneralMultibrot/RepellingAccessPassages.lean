module

public import GeneralMultibrot.RepellingAccessLifts
public import GeneralMultibrot.RepellingAccessRayLength

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RationalRayLanding

namespace GeneralMultibrot.RepellingAccessibility

set_option maxHeartbeats 1000000

/-- Data of the true first-exit passages for inverse iterates, with
exact phase, time and path-lifting identities. -/
structure AccessPassages {d : ℕ} (n : ℕ) (χ : ℂ × ℂ → ℂ)
    (c x w : ℂ) (g : ℂ → ℂ) (r B : ℝ)
    (u : ℕ → ℂ) (s τ : ℕ → ℝ) : Prop where
  norm_phase : ∀ j,‖u j‖=1
  phase_step : ∀ j,(u (j+1))^(d^n)=u j
  time_step : ∀ j,s (j+1)=s j-(n:ℝ)*Real.log d
  time_bound : ∀ j,s j<τ j ∧ τ j<B
  start : ∀ j,logRay χ c (u j) (s j:ℂ)=g^[j] w
  exit : ∀ j,‖logRay χ c (u j) (τ j:ℂ)-x‖=r
  inside : ∀ j,∀ t∈Icc (s j) (τ j),logRay χ c (u j) (t:ℂ)∈closedBall x r
  lift_step : ∀ j,∀ t∈Icc (s j) (τ j),
    logRay χ c (u (j+1)) ((t-(n:ℝ)*Real.log d:ℝ):ℂ)=g (logRay χ c (u j) (t:ℂ))
  exit_step : ∀ j,τ j-(n:ℝ)*Real.log d<τ (j+1)

theorem actual_inverse_ray_passages {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ) {c x w : ℂ}
    (hc : c∈multibrotSet d) {g : ℂ→ℂ} {r L B : ℝ}
    (hr : 0<r) (hL : 1<L)
    (hg : ContinuousOn g (closedBall x r))
    (hinv : ∀ z∈closedBall x r,(criticalIter d c)^[n] (g z)=z)
    (hcon : ∀ z∈closedBall x r,‖g z-x‖≤‖z-x‖/L)
    (hlow : ∀ z∈closedBall x r,greenPotential d c z<Real.exp B)
    (hw : w∈ball x r) (hwG : 0<greenPotential d c w) :
    ∃ u s τ,AccessPassages (d:=d) n χ c x w g r B u s τ := by
  let a := (n:ℝ)*Real.log d
  have hd1 : (1:ℝ)<d := by exact_mod_cast (show 1<d by omega)
  have hd0 : (0:ℝ)<d := zero_lt_one.trans hd1
  have hexa : Real.exp a=(d:ℝ)^n := by
    dsimp [a]
    rw [Real.exp_nat_mul,Real.exp_log hd0]
  have hL0 : 0<L := lt_trans zero_lt_one hL
  have hi (j : ℕ) := inverse_iterate_estimate hL hinv hcon (ball_subset_closedBall hw) j
  have hG : ∀ j,0<greenPotential d c (g^[j] w) := by
    intro j
    have hh := greenPotential_iterate d hd c (g^[j] w) (n*j)
    rw [(hi j).2.2] at hh
    have hp : 0<(d:ℝ)^(n*j)*greenPotential d c (g^[j] w) := hh ▸ hwG
    exact pos_of_mul_pos_right hp (pow_nonneg hd0.le _)
  let s : ℕ→ℝ := fun j=>Real.log (greenPotential d c (g^[j] w))
  have hsstep : ∀ j,s (j+1)=s j-a := by
    intro j
    have hh := greenPotential_iterate d hd c (g^[j+1] w) n
    rw [Function.iterate_succ_apply',hinv _ (hi j).1] at hh
    rw [← Function.iterate_succ_apply' g j w] at hh
    change Real.log (greenPotential d c (g^[j+1] w))=Real.log (greenPotential d c (g^[j] w))-a
    rw [hh,Real.log_mul (pow_pos hd0 _).ne' (hG (j+1)).ne',Real.log_pow]
    dsimp [a]
    ring
  choose u hu huEq using fun j=>exists_log_ray_of_green_pos hd C hc (hG j)
  have huEq' : ∀ j,logRay χ c (u j) (s j:ℂ)=g^[j] w := huEq
  have hphase : ∀ j,(u (j+1))^(d^n)=u j := by
    intro j
    have hmap := map_iterate_ray hd C hc (hu (j+1)) (Real.exp_pos (s (j+1))) n
    rw [← logRay_real,huEq' (j+1),Function.iterate_succ_apply',hinv _ (hi j).1,
      ← huEq' j,logRay_real,hsstep,Real.exp_sub,hexa] at hmap
    have hform : (d:ℝ)^n*(Real.exp (s j)/(d:ℝ)^n)=Real.exp (s j) := by
      exact mul_div_cancel₀ _ (pow_pos hd0 _).ne'
    rw [hform] at hmap
    have h₁ := ray_phi hd C hc (hu j) (Real.exp_pos (s j))
    have hu' : ‖u (j+1)^(d^n)‖=1 := by rw [norm_pow,hu,one_pow]
    have h₂ := ray_phi hd C hc hu' (Real.exp_pos (s j))
    rw [hmap,h₂] at h₁
    have hzero : (Real.exp (Real.exp (s j)):ℂ)≠0 := by exact_mod_cast (Real.exp_pos _).ne'
    exact mul_left_cancel₀ hzero h₁
  have hGlog : ∀ (j : ℕ) (t : ℝ),greenPotential d c (logRay χ c (u j) (t:ℂ))=Real.exp t := by
    intro j t
    rw [logRay_real,ray_green hd C hc (hu j) (Real.exp_pos t)]
  have hB : ∀ j,s j<B := by
    intro j
    exact (Real.log_lt_iff_lt_exp (hG j)).2 (hlow _ (hi j).1)
  have hstart : ∀ j,‖logRay χ c (u j) (s j:ℂ)-x‖<r := by
    intro j
    rw [huEq' j]
    exact (hi j).2.1.trans_lt ((div_le_self (norm_nonneg _) (one_le_pow₀ hL.le)).trans_lt
      (mem_ball_iff_norm.1 hw))
  have hstop : ∀ j,r<‖logRay χ c (u j) (B:ℂ)-x‖ := by
    intro j
    by_contra! h
    have hlow' := hlow _ (mem_closedBall_iff_norm.2 h)
    rw [hGlog] at hlow'
    exact lt_irrefl _ hlow'
  choose τ hτ hrad hsmall using fun j=> first_exit
    (((logRay_real_continuous hd C hc (hu j)).sub continuous_const).norm)
    (hB j) (hstart j) (hstop j)
  have hrad' : ∀ j,‖logRay χ c (u j) (τ j:ℂ)-x‖=r := by
    intro j
    exact hrad j
  have hinside : ∀ j,∀ t∈Icc (s j) (τ j),logRay χ c (u j) (t:ℂ)∈closedBall x r := by
    intro j t ht
    rw [mem_closedBall_iff_norm]
    rcases ht.2.eq_or_lt with he|he
    · rw [he,hrad']
    · exact (hsmall j t ⟨ht.1,he⟩).le
  have hstep : ∀ j,∀ t∈Icc (s j) (τ j),
      logRay χ c (u (j+1)) ((t-a:ℝ):ℂ)=g (logRay χ c (u j) (t:ℂ)) := by
    intro j
    apply exterior_lift_eqOn (n:=n) hd hc isPreconnected_Icc
      (f:=fun t : ℝ=>logRay χ c (u j) (t:ℂ))
      ((logRay_real_continuous hd C hc (hu (j+1))).comp (continuous_id.sub continuous_const)).continuousOn
      (hg.comp (logRay_real_continuous hd C hc (hu j)).continuousOn (hinside j))
    · intro t ht
      change (criticalIter d c)^[n] (logRay χ c (u (j+1)) ((t-a:ℝ):ℂ))=logRay χ c (u j) (t:ℂ)
      rw [logRay_real,map_iterate_ray hd C hc (hu (j+1)) (Real.exp_pos _) n,hphase,
        Real.exp_sub,hexa,show (d:ℝ)^n*(Real.exp t/(d:ℝ)^n)=Real.exp t by
          exact mul_div_cancel₀ _ (pow_pos hd0 _).ne',← logRay_real]
    · exact fun t ht=>hinv _ (hinside j t ht)
    · exact fun t _=>by rw [hGlog]; positivity
    · exact left_mem_Icc.2 (hτ j).1.le
    · change logRay χ c (u (j+1)) ((s j-a:ℝ):ℂ)=g (logRay χ c (u j) (s j:ℂ))
      rw [← hsstep,huEq',huEq',Function.iterate_succ_apply']
  have hτstep : ∀ j,τ j-a<τ (j+1) := by
    intro j
    by_contra! h
    have hi' : τ (j+1)+a∈Icc (s j) (τ j) := by
      have h' := (hτ (j+1)).1
      rw [hsstep] at h'
      exact ⟨by linarith,by linarith⟩
    have hcon' := hcon _ (hinside j _ hi')
    rw [← hstep j _ hi', add_sub_cancel_right, hrad'] at hcon'
    have hnorm := mem_closedBall_iff_norm.1 (hinside j _ hi')
    have hlt : r/L<r := div_lt_self hr hL
    exact not_lt_of_ge (hcon'.trans (div_le_div_of_nonneg_right hnorm hL0.le)) hlt
  exact ⟨u,s,τ,hu,hphase,hsstep,hτ,huEq',hrad',hinside,hstep,hτstep⟩

end GeneralMultibrot.RepellingAccessibility
