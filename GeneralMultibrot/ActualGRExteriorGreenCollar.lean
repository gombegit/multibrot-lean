/- An explicit uniform lower Green bound for the complement of the
actual sewn return source. The outer extension is exactly a power,
and principal straightening preserves its escape rate. This avoids
any appeal to uniform bounds on unspecified moving conformal collars. -/
module
public import GeneralMultibrot.ActualUniformGRPrincipal
public import GeneralMultibrot.FilledJulia
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.ActualPrincipalStraightening
namespace GeneralMultibrot.ActualGRExteriorGreenCollar
set_option maxHeartbeats 1300000

/-- Exact exterior growth for a sewn degree-d map which is literally
a power outside a round disk. -/
theorem actual_sewn_power_escape {d : ℕ} (hd : 2 ≤ d)
    {Q : ℂ → ℂ} {lam z : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hL : 1 < ‖lam‖ * ρ^(d-1)) (hz : ρ ≤ ‖z‖)
    (hOut : ∀ w : ℂ, ρ ≤ ‖w‖ → Q w = lam*w^d) :
    Tendsto (fun j : ℕ => Q^[j] z) atTop (cobounded ℂ) ∧
      ∀ j : ℕ, ρ ≤ ‖Q^[j] z‖ ∧
        Real.log ‖Q^[j] z‖ + Real.log ‖lam‖ / ((d:ℝ)-1) =
          (d:ℝ)^j * (Real.log ‖z‖ + Real.log ‖lam‖ / ((d:ℝ)-1)) := by
  let B := ‖lam‖ * ρ^(d-1)
  have hB : 1 < B := hL
  have hlam : 0 < ‖lam‖ := by
    by_contra! h
    have hn : ‖lam‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [hn,zero_mul] at hL
    linarith
  have hdR : 1 < (d:ℝ) := by exact_mod_cast (by omega : 1<d)
  have hGrow : ∀ j : ℕ, B^j*‖z‖ ≤ ‖Q^[j] z‖ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : 1 ≤ B^j := one_le_pow₀ hB.le
      have hpre : ρ ≤ ‖Q^[j] z‖ := hz.trans ((le_mul_of_one_le_left (norm_nonneg _) h1).trans ih)
      calc
        B^(j+1)*‖z‖ = B*(B^j*‖z‖) := by rw [pow_succ];ring
        _ ≤ B*‖Q^[j] z‖ := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ ‖Q^[j+1] z‖ := by
          rw [iterate_succ_apply',hOut _ hpre,norm_mul,norm_pow]
          have he : ‖Q^[j] z‖^d = ‖Q^[j] z‖^(d-1)*‖Q^[j] z‖ := by
            rw [←pow_succ,show d-1+1=d by omega]
          rw [he,←mul_assoc]
          unfold B
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hpre _) (norm_nonneg _)) (norm_nonneg _)
  have hAll j : ρ ≤ ‖Q^[j] z‖ := hz.trans ((le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hB.le)).trans (hGrow j))
  have hfar : Tendsto (fun j : ℕ => ‖Q^[j] z‖) atTop atTop :=
    tendsto_atTop_mono hGrow ((tendsto_pow_atTop_atTop_of_one_lt hB).atTop_mul_const (hρ.trans_le hz))
  refine ⟨tendsto_norm_atTop_iff_cobounded.1 hfar,?_⟩
  intro j
  refine ⟨hAll j,?_⟩
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply',hOut _ (hAll j),norm_mul,norm_pow,
      Real.log_mul hlam.ne' (pow_ne_zero _ (hρ.trans_le (hAll j)).ne'),Real.log_pow,pow_succ]
    calc
      Real.log ‖lam‖+(d:ℝ)*Real.log ‖Q^[j] z‖+Real.log ‖lam‖/((d:ℝ)-1)
        = (d:ℝ)*(Real.log ‖Q^[j] z‖+Real.log ‖lam‖/((d:ℝ)-1)) := by
          field_simp [ne_of_gt (sub_pos.2 hdR)]
          <;> ring
      _ = _ := by rw [ih];ring

/-- Principal normalization gives the affine slope at infinity of the
genuine unicritical straightening. -/
theorem actual_straightened_slope {E S:ℂ→ℂ} {α u:ℂ}
    (hE:Tendsto (fun z:ℂ=>E z-z) (cobounded ℂ) (𝓝 0))
    (hS:∀z,S z=α*(E z-u)):
    Tendsto (fun z:ℂ=>S z/z) (cobounded ℂ) (𝓝 α) := by
  have hU : Tendsto (fun z:ℂ=>u/z) (cobounded ℂ) (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv₀_cobounded (α:=ℂ)).const_mul u
  have hL := ((principal_ratio_one hE).sub hU).const_mul α
  rw [sub_zero,mul_one] at hL
  exact hL.congr (fun z=>by rw [hS,mul_div_assoc,sub_div,mul_sub])

/-- The exterior potential of the genuine model is explicit even
though the principal straightening need not be holomorphic inside
the surgery annulus. -/
theorem actual_green_on_sewn_power_exterior {d : ℕ} (hd : 2 ≤ d)
    {Q S : ℂ → ℂ} {lam α z a : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hL : 1 < ‖lam‖ * ρ^(d-1)) (hz : ρ ≤ ‖z‖)
    (hOut : ∀ w : ℂ, ρ ≤ ‖w‖ → Q w = lam*w^d)
    (hS : ∀ w, S (Q w) = criticalIter d a (S w))
    (hRatio : Tendsto (fun w : ℂ => S w/w) (cobounded ℂ) (𝓝 α)) (hα : α ≠ 0) :
    greenPotential d a (S z) = Real.log ‖z‖ + Real.log ‖lam‖ / ((d:ℝ)-1) := by
  obtain ⟨hFar,hPow⟩ := actual_sewn_power_escape hd hρ hL hz hOut
  have hSiter : ∀ j : ℕ, (criticalIter d a)^[j] (S z) = S (Q^[j] z) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [iterate_succ_apply',iterate_succ_apply',ih,hS]
  have hdR : 1 < (d:ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hD : Tendsto (fun j : ℕ => (d:ℝ)^j) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hdR
  have hSl : Tendsto (fun j : ℕ => ‖S (Q^[j] z) / Q^[j] z‖) atTop (𝓝 ‖α‖) := (hRatio.comp hFar).norm
  have hLog : Tendsto (fun j : ℕ => Real.log ‖S (Q^[j] z) / Q^[j] z‖) atTop (𝓝 (Real.log ‖α‖)) :=
    (Real.continuousAt_log (norm_ne_zero_iff.2 hα)).tendsto.comp hSl
  have hSfar : Tendsto (fun j : ℕ => ‖S (Q^[j] z)‖) atTop atTop := by
    have hNormFar := tendsto_norm_atTop_iff_cobounded.2 hFar
    have hRatioPos : 0 < ‖α‖/2 := by positivity
    have hEv : ∀ᶠ j : ℕ in atTop, ‖α‖/2 ≤ ‖S (Q^[j] z) / Q^[j] z‖ :=
      hSl.eventually (Ici_mem_nhds (by linarith [norm_pos_iff.2 hα] : ‖α‖/2 < ‖α‖))
    have hLb : ∀ᶠ j : ℕ in atTop, ‖α‖/2 * ‖Q^[j] z‖ ≤ ‖S (Q^[j] z)‖ := by
      filter_upwards [hEv] with j hj
      rw [norm_div] at hj
      exact (le_div_iff₀ (hρ.trans_le (hPow j).1)).1 hj
    exact tendsto_atTop_mono' atTop hLb (hNormFar.const_mul_atTop hRatioPos)
  let D := Real.log ‖lam‖/((d:ℝ)-1)
  let C := Real.log ‖z‖+D
  have hErr : Tendsto (fun j : ℕ => (Real.log ‖S (Q^[j] z) / Q^[j] z‖-D)/(d:ℝ)^j)
      atTop (𝓝 0) := (hLog.sub tendsto_const_nhds).div_atTop hD
  have hFinal : Tendsto (fun j : ℕ => C + (Real.log ‖S (Q^[j] z) / Q^[j] z‖-D)/(d:ℝ)^j)
      atTop (𝓝 C) := by simpa only [add_zero] using hErr.const_add C
  apply tendsto_nhds_unique (greenPotential_tendsto d hd a (S z))
  refine hFinal.congr' ?_
  filter_upwards [hSfar.eventually_gt_atTop 1] with j hj
  unfold greenApprox logPlus
  rw [hSiter j,max_eq_right hj.le,norm_div,Real.log_div (lt_trans zero_lt_one hj).ne' (hρ.trans_le (hPow j).1).ne']
  have he := (hPow j).2
  change Real.log ‖Q^[j] z‖+D=(d:ℝ)^j*C at he
  field_simp
  linarith

/-- The whole target Green collar is trapped in the genuine
straightened source; one lower bound depends only on the selected
physical collar constants, not on the parameter or on unknown
continuity of any straightening map. -/
theorem actual_sewn_source_green_collar {d : ℕ} (hd : 2 ≤ d)
    {Q S : ℂ → ℂ} {lam α a : ℂ} {A : Set ℂ} {ρ R η : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) (hL : 1 < ‖lam‖ * ρ^(d-1))
    (hη : 0 < η) (hηB : (d:ℝ)*η ≤ Real.log R+Real.log ‖lam‖/((d:ℝ)-1))
    (hOut : ∀ w : ℂ, ρ ≤ ‖w‖ → Q w = lam*w^d)
    (hExit : ∀ w∉A, R ≤ ‖Q w‖)
    (hS : ∀ w, S (Q w) = criticalIter d a (S w)) (hSurj : Surjective S)
    (hRatio : Tendsto (fun w : ℂ => S w/w) (cobounded ℂ) (𝓝 α)) (hα : α ≠ 0) :
    {w | greenPotential d a w < η} ⊆ S '' A := by
  intro w hw
  obtain ⟨z,rfl⟩:=hSurj w
  refine ⟨z,?_,rfl⟩
  by_contra h
  have hZ := hExit z h
  have hg := actual_green_on_sewn_power_exterior hd hρ hL (hρR.le.trans hZ) hOut hS hRatio hα
  rw [hS,greenPotential_step d hd] at hg
  have hLog := Real.log_le_log (hρ.trans hρR) hZ
  change greenPotential d a (S z)<η at hw
  have hdR : 0 < (d:ℝ) := by positivity
  nlinarith
end GeneralMultibrot.ActualGRExteriorGreenCollar
