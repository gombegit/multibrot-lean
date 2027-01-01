/-
Private GeneralMultibrot research development.
Actual large-isolation contradiction after vanishing-defect
identity extraction. The genuinely nonlinear general-degree power
limit cannot have an inverse tending to the identity.
-/
module
public import GeneralMultibrot.UnboundedLargeIsolationResidues
public import GeneralMultibrot.UnboundedNearNeutralExtraction

@[expose] public section
noncomputable section
open Filter Topology Set Function Metric Complex
namespace GeneralMultibrot.UnboundedLargeIsolationContradiction
open UnboundedLargeIsolationReturn UnboundedLargeIsolationModel UnboundedLargeIsolationResidues
open UnboundedNearNeutralExtraction GeneralMultibrot.RayNormalFamily

/-- For a genuine large-isolation family with true normalized
period returns, local convergence of a true inverse branch to
the identity contradicts the actual all-degree return model.
The univalence radius T tends to infinity. No assumed convergence
of the polynomial model: angular parameters are extracted from
the actual orbit itself. -/
theorem actual_large_isolation_inverse_identity_impossible
    {ι : Type*} {𝒰 : Ultrafilter ι} {d : ℕ} (hd : 2≤d)
    (p : ι→ℕ) (c z : ι→ℂ) (hp : ∀ n,ExactPeriodicPoint d (c n) (z n) (p n))
    (hz : ∀ n,z n≠0)
    (hμ : Tendsto (fun n=>cycleMultiplier d (c n) (z n) (p n)) 𝒰 (𝓝 1))
    (i : ι→ℕ) (hi : ∀ n,i n≤p n-1)
    (T : ι→ℝ) (hT : Tendsto T 𝒰 atTop)
    (hInj : ∀ᶠ n in 𝒰,InjOn (fun w : ℂ=>orbitPoint d (c n) w (p n-1))
      (ball (orbitPoint d (c n) (z n) 1) (T n*‖z n‖^d)))
    {r : ℝ} (hr : 0<r) (K : ι→ℂ→ℂ)
    (hRel : ∀ᶠ n in 𝒰,∀ x∈ball (0:ℂ) r,
      isoReturn d (c n) (z n) (p n) (i n) (K n x)=x)
    (hId : IdAt (𝒰 : Filter ι) K 0) : False := by
  let μ := fun n=>cycleMultiplier d (c n) (z n) (p n)
  let β := fun n=>criticalPhase (z n)
  let θ := fun n=>isoPhase d (c n) (z n) (i n)
  let ω := fun n=>isoOmega d (c n) (z n) (p n)
  have hβ : ∀ n,‖β n‖=1 := fun n=>criticalPhase_norm (hz n)
  have hμnorm : Tendsto (fun n=>‖μ n‖) 𝒰 (𝓝 (1:ℝ)) := by simpa using hμ.norm
  have hμup : ∀ᶠ n in 𝒰,‖μ n‖≤2 := hμnorm.eventually_le_const (by norm_num)
  have hωnorm : ∀ n,‖ω n‖=‖μ n‖/(d:ℝ) := fun n=>isoOmega_norm hd (hz n)
  have hdR : 0<(d:ℝ) := Nat.cast_pos.2 (by omega)
  have hωup : ∀ᶠ n in 𝒰,‖ω n‖≤1 := by
    filter_upwards [hμup] with n hn
    rw [hωnorm]
    exact (div_le_one hdR).2 (hn.trans (by exact_mod_cast hd))
  obtain ⟨C₁,T₁,hC₁,hT₁,hModel₁⟩ := actual_isolation_return_model hd (show 0<(1:ℝ) from one_pos)
  have hθunit : ∀ᶠ n in 𝒰,‖θ n‖=1 := by
    filter_upwards [hμup,hT.eventually_ge_atTop T₁,hInj] with n hn ht hI
    exact isoPhase_norm (hModel₁ (p n) (c n) (z n) (hp n) (hz n) hn (T n) ht hI (i n) (hi n)).1
  obtain ⟨β₀,hβlim,hβ₀⟩ := exists_lim (𝒰:=𝒰) (u:=β) (B:=1)
    (Eventually.of_forall fun n=>(hβ n).le)
  obtain ⟨θ₀,hθlim,hθ₀⟩ := exists_lim (𝒰:=𝒰) (u:=θ) (B:=1) (hθunit.mono fun n hn=>hn.le)
  obtain ⟨ω₀,hωlim,hω₀⟩ := exists_lim (𝒰:=𝒰) (u:=ω) (B:=1) hωup
  have hβ₀one : ‖β₀‖=1 :=
    tendsto_nhds_unique hβlim.norm (tendsto_const_nhds.congr (fun n=>(hβ n).symm))
  have hθ₀one : ‖θ₀‖=1 :=
    tendsto_nhds_unique hθlim.norm (tendsto_const_nhds.congr' (hθunit.mono fun n hn=>hn.symm))
  have hθ₀ne : θ₀≠0 := norm_ne_zero_iff.1 (by rw [hθ₀one];norm_num)
  have hω₀val : ‖ω₀‖=(1:ℝ)/(d:ℝ) :=
    tendsto_nhds_unique hωlim.norm ((hμnorm.div_const (d:ℝ)).congr (fun n=>(hωnorm n).symm))
  obtain ⟨r',hr',hK⟩ := hId
  let ρ := min r r'
  have hρ : 0<ρ := lt_min hr hr'
  have hEqual : EqOn (powerReturnModel d β₀ ω₀ θ₀) id (ball (0:ℂ) ρ) := by
    intro x hx
    have hx1 : x∈ball (0:ℂ) r := ball_subset_ball (min_le_left _ _) hx
    have hx2 : x∈ball (0:ℂ) r' := ball_subset_ball (min_le_right _ _) hx
    have hKx : Tendsto (fun n=>K n x) 𝒰 (𝓝 x) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hK (ε/2) (half_pos hε)] with n hn
      rw [dist_eq_norm]
      exact (hn x hx2).trans_lt (by linarith)
    let S := ‖x‖+1
    have hS : 0<S := by unfold S;positivity
    obtain ⟨C,T₀,hC,hT₀,hModel⟩ := actual_isolation_return_model hd hS
    have hKbound : ∀ᶠ n in 𝒰,‖K n x‖≤S := by
      filter_upwards [hKx.eventually (ball_mem_nhds x (show 0<(1:ℝ) by norm_num))] with n hn
      have hh := norm_add_le (K n x-x) x
      rw [sub_add_cancel] at hh
      have hd := mem_ball_iff_norm.1 hn
      unfold S
      linarith
    let F := fun n=>powerReturnModel d (β n) (ω n) (θ n) (K n x)
    have hApprox : ∀ᶠ n in 𝒰,‖F n-x‖≤C/T n := by
      filter_upwards [hμup,hT.eventually_ge_atTop T₀,hInj,hKbound,hRel] with n hm ht hI hk hR
      have hh := (hModel (p n) (c n) (z n) (hp n) (hz n) hm (T n) ht hI (i n) (hi n)).2 (K n x) hk
      rw [hR x hx1,norm_sub_rev] at hh
      exact hh
    have hFto : Tendsto F 𝒰 (𝓝 x) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) hApprox
        (tendsto_const_nhds.div_atTop hT)
    have hFto' : Tendsto F 𝒰 (𝓝 (powerReturnModel d β₀ ω₀ θ₀ x)) := by
      exact hθlim.mul (((hβlim.add (hωlim.mul (hKx.div hθlim hθ₀ne))).pow d).sub (hβlim.pow d))
    exact tendsto_nhds_unique hFto' hFto
  have hEq : powerReturnModel d β₀ ω₀ θ₀=ᶠ[𝓝 (0:ℂ)] id :=
    (isOpen_ball.eventually_mem (mem_ball_self hρ)).mono hEqual
  have hZero : deriv (deriv (powerReturnModel d β₀ ω₀ θ₀)) 0=0 := by
    rw [hEq.deriv.deriv_eq,deriv_id',deriv_const]
  have hnorm := powerReturnModel_second_derivative_norm hd hβ₀one hθ₀one (ω:=ω₀)
  rw [hZero,norm_zero,hω₀val] at hnorm
  have hd1R : 0<((d-1:ℕ):ℝ) := Nat.cast_pos.2 (by omega)
  have hh : 0<(d:ℝ)*((d-1:ℕ):ℝ)*((1:ℝ)/(d:ℝ))^2 := by positivity
  exact (ne_of_gt hh) hnorm.symm

end GeneralMultibrot.UnboundedLargeIsolationContradiction
