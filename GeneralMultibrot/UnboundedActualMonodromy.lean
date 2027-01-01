/-
Private GeneralMultibrot research development.
The global genuine log turn selects the modular inverse of the actual
primitive parent rotation, with correct orientation and no phase guess.
-/
module
public import GeneralMultibrot.UnboundedActualLogGerm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualMonodromy
open UnboundedActualLogGerm UnboundedMarkedMultiplierCover
open UnboundedSatelliteGermNondegenerate
set_option maxHeartbeats 1800000

theorem actual_log_turn_rotation {d p k h : ℕ} (hd : 2≤d) (hk : 2≤k)
    {c₀ z₀ : ℂ} (hz : ExactPeriodicPoint d c₀ z₀ p)
    (hξ : IsPrimitiveRoot (cycleMultiplier d c₀ z₀ p) k)
    {R : ℝ} (hR : 0<R) {C Z : ℂ→ℂ}
    (hC : AnalyticOnNhd ℂ C (logHalfPlane R)) (hZ : AnalyticOnNhd ℂ Z (logHalfPlane R))
    (hph : p∣h) (hkh : p*k∣k*h) (hh : h<p*k)
    (hMark : ∀ s∈logHalfPlane R,ExactPeriodicPoint d (C s) (Z s) (p*k) ∧
      cycleMultiplier d (C s) (Z s) (p*k)=1+Complex.exp s ∧
      C (s+logTurn)=C s ∧ Z (s+logTurn)=orbitPoint d (C s) (Z s) h)
    (hCto : Tendsto C (comap Complex.re atBot) (𝓝 c₀))
    (hZto : Tendsto Z (comap Complex.re atBot) (𝓝 z₀)) :
    ∃ l : ℕ,l<k ∧ h=p*l ∧
      (cycleMultiplier d c₀ z₀ p)^l=Complex.exp (logTurn/(k:ℂ)) := by
  have hk0 : 0<k := by omega
  have hkC : (k:ℂ)≠0 := Nat.cast_ne_zero.2 hk0.ne'
  have hkR : 0<(k:ℝ) := Nat.cast_pos.2 hk0
  obtain ⟨c,z,hca,hza,hc0,hz0,hcd,hzd,he⟩ :=
    actual_log_germ_nondegenerate hd hk hz hξ hR hC hZ hkh hMark hCto hZto
  let ω := Complex.exp (logTurn/(k:ℂ))
  let r := Real.exp (Real.log R/(k:ℝ))
  have hr : 0<r := Real.exp_pos _
  have hTurn : (fun t : ℂ=>z (ω*t))=ᶠ[𝓝 0] (fun t=>orbitPoint d (c t) (z t) h) := by
    filter_upwards [(show ∀ᶠ t in 𝓝 (0:ℂ),t∈ball (0:ℂ) r from ball_mem_nhds _ hr)] with t ht
    rcases eq_or_ne t 0 with rfl|ht0
    · obtain ⟨l,hl⟩ := hph
      rw [mul_zero,hc0,hz0,hl]
      exact ((show IsPeriodicPt (criticalIter d c₀) p z₀ from hz.periodic.2).mul_const l).symm
    · let s := (k:ℂ)*Complex.log t
      have hlog : Real.log ‖t‖<Real.log R/(k:ℝ) := by
        rw [←Real.log_exp (Real.log R/(k:ℝ))]
        exact Real.log_lt_log (norm_pos_iff.2 ht0) (mem_ball_zero_iff.1 ht)
      have hs : s∈logHalfPlane R := by
        change s.re<Real.log R
        unfold s
        simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,Complex.log_re]
        have hh := (lt_div_iff₀ hkR).1 hlog
        linarith
      have hs' := logTurn_shift hs
      have hd : Complex.exp (s/(k:ℂ))=t := by
        rw [show s/(k:ℂ)=Complex.log t by unfold s;field_simp,Complex.exp_log ht0]
      have hd' : Complex.exp ((s+logTurn)/(k:ℂ))=ω*t := by rw [add_div,Complex.exp_add,hd,mul_comm]
      have hcEq : c t=C s := by rw [←hd,(he s hs).1]
      have hzEq : z t=Z s := by rw [←hd,(he s hs).2]
      change z (ω*t)=orbitPoint d (c t) (z t) h
      rw [←hd',(he _ hs').2,hcEq,hzEq,(hMark s hs).2.2.2]
  have hDz := hza.differentiableAt.hasDerivAt.comp_of_eq 0 ((hasDerivAt_id (0:ℂ)).const_mul ω) (by simp)
  have hDy := actual_phase_slope (d:=d) hca hza hc0 hz0 hcd h
  have hD := (hDz.congr_of_eventuallyEq hTurn.symm).unique hDy
  have hMul : cycleMultiplier d c₀ z₀ h=ω := by
    apply mul_right_cancel₀ hzd
    linear_combination -hD
  obtain ⟨l,hl⟩ := hph
  have hlt : l<k := by rw [hl] at hh;exact Nat.lt_of_mul_lt_mul_left hh
  refine ⟨l,hlt,hl,?_⟩
  rwa [hl,cycleMultiplier_period_mul hz.periodic] at hMul

theorem rotation_inverse_congruence {d p k l : ℕ} {c z : ℂ} (hk : 0<k)
    {ν : ℤ} (hrot : cycleMultiplier d c z p=Complex.exp ((ν:ℂ)*logTurn/(k:ℂ)))
    (hpow : (cycleMultiplier d c z p)^l=Complex.exp (logTurn/(k:ℂ))) :
    (k:ℤ)∣ν*(l:ℤ)-1 := by
  rw [hrot,←Complex.exp_nat_mul] at hpow
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hpow
  have hπ : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  have hk0 : (k:ℂ)≠0 := Nat.cast_ne_zero.2 hk.ne'
  have hLog : logTurn≠0 := mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero
  have hm' : (ν:ℂ)*(l:ℂ)-1=(k:ℂ)*(m:ℂ) := by
    unfold logTurn at hm
    field_simp [hk0] at hm
    linear_combination hm
  exact ⟨m,by exact_mod_cast hm'⟩

end GeneralMultibrot.UnboundedActualMonodromy
