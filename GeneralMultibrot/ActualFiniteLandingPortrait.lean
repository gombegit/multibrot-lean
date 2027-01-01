/-
Every actual ray landing at a noncritical periodic point which admits a
periodic angle is itself periodic of that same phase period. The full
orbit portrait is therefore finite, without any rational-angle premise.
-/
module
public import GeneralMultibrot.ExpandingLiftFiniteFibers
public import GeneralMultibrot.RationalPhaseCounting

@[expose] public section
open Set Function Filter Topology Complex
open scoped Real
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.DegreeOneCyclicPeriod
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ExpandingLiftFiniteFibers

namespace GeneralMultibrot.ActualFiniteLandingPortrait
set_option maxHeartbeats 1000000

theorem periodic_anchor_forces_every_landing_phase {d p n : ℕ} (hd : 2≤d)
    {c x u v : ℂ} (hc : c∈multibrotSet d) (hp : ExactPeriodicPoint d c x p)
    (hμ : cycleMultiplier d c x p≠0) (hn : 0<n)
    (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hlu : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 x))
    (hlv : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c v) (𝓝[>] 0) (𝓝 x))
    (hun : u^(d^n)=u) : v^(d^n)=v := by
  have hfixN : orbitPoint d c x n=x := by
    have h := image_ray_lands hd (globalChart d hd) hc hu n hlu
    rw [hun] at h
    exact tendsto_nhds_unique h hlu
  obtain ⟨r,hr⟩ := (show IsPeriodicPt (criticalIter d c) n x from hfixN).minimalPeriod_dvd
  rw [hp.2] at hr
  have hr0 : 0<r := by
    by_contra! h
    have he : r=0 := by omega
    rw [he,mul_zero] at hr
    exact hn.ne' hr
  obtain ⟨θ,hθ⟩ := exists_real_angle hu
  obtain ⟨β,hβ⟩ := exists_real_angle hv
  let Θ := landingAngles d hd c x
  have ht : θ∈Θ := by change Tendsto (rayPt _ c (phaseAngle θ)) _ _;rw [hθ];exact hlu
  have hb : β∈Θ := by change Tendsto (rayPt _ c (phaseAngle β)) _ _;rw [hβ];exact hlv
  obtain ⟨H,hH,hM,hAdd⟩ := exists_actual_order_lift hd hc hp.periodic.2 hμ
  have hMap : MapsTo H Θ Θ := fun t ht=>(hH t ht).1
  have hCong : ∀ t∈Θ,∃ k : ℤ,H t=((d^p:ℕ):ℝ)*t+k := fun t ht=>by
    push_cast;exact (hH t ht).2
  have hPeriodT : phaseAngle ((((d^p:ℕ):ℝ)^r)*θ)=phaseAngle θ := by
    rw [← Nat.cast_pow,phaseAngle_pow,hθ,← pow_mul,← hr,hun]
  obtain ⟨a,ha⟩ := phaseAngle_eq_iff.1 hPeriodT
  obtain ⟨k,hk⟩ := iterate_phase_congruence hMap hCong r ht
  have hT : H^[r] θ=θ+(a+k:ℤ) := by rw [hk,ha];push_cast;ring
  have hD : 1<d^p := one_lt_pow₀ (by omega : 1<d) hp.1.ne'
  have hTrans := phase_period_transfer_no_presumed_period hD hMap hM
    (fun t ht k=>landingAngles_add_int ht k) hAdd hCong ht hb hr0 hT
  obtain ⟨m,hm⟩ := iterate_phase_congruence hMap hCong r hb
  rw [hm] at hTrans
  have hPhase : phaseAngle ((((d^p:ℕ):ℝ)^r)*β)=phaseAngle β := by
    apply phaseAngle_eq_iff.2
    refine ⟨a+k-m,?_⟩
    push_cast at *
    linarith
  rwa [← Nat.cast_pow,phaseAngle_pow,hβ,← pow_mul,← hr] at hPhase

/-- The true angle representatives at a landed periodic point form a
finite set (there is no unidentified irrational co-landing ray). -/
theorem finite_actual_landing_angles {d p n : ℕ} (hd : 2≤d)
    {c x : ℂ} (hc : c∈multibrotSet d) (hp : ExactPeriodicPoint d c x p)
    (hμ : cycleMultiplier d c x p≠0) (hn : 0<n) {θ : ℝ}
    (hθ : θ∈landingAngles d hd c x)
    (hper : (phaseAngle θ)^(d^n)=phaseAngle θ) :
    (landingAngles d hd c x ∩ Ico 0 1).Finite := by
  have hD : 0<(d:ℝ)^n-1 := sub_pos.2 (one_lt_pow₀
    (by exact_mod_cast (show 1<d by omega)) hn.ne')
  let K := ((d^n-1:ℕ):ℤ)
  refine (Finset.finite_toSet (Finset.Ico (0:ℤ) K) |>.image (fun k : ℤ=>(k:ℝ)/((d:ℝ)^n-1))).subset ?_
  intro a ha
  have he := periodic_anchor_forces_every_landing_phase hd hc hp hμ hn (norm_phaseAngle θ)
    (norm_phaseAngle a) hθ ha.1 hper
  rw [← phaseAngle_pow] at he
  obtain ⟨k,hk⟩ := phaseAngle_eq_iff.1 he
  have he : ((d:ℝ)^n-1)*a=k := by push_cast at hk;linear_combination hk
  refine ⟨k,?_,?_⟩
  · rw [Finset.mem_coe,Finset.mem_Ico]
    have h0 : (0:ℝ)≤k := by rw [← he];exact mul_nonneg hD.le ha.2.1
    have h1 : (k:ℝ)<(d:ℝ)^n-1 := by rw [← he];nlinarith [ha.2.2]
    have hK : (K:ℝ)=(d:ℝ)^n-1 := by
      dsimp [K]
      have hdN : 1≤d^n := Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by omega))
      rw [Int.cast_natCast,Nat.cast_sub hdN,Nat.cast_one,Nat.cast_pow]
    rw [← hK] at h1
    exact ⟨by exact_mod_cast h0,by exact_mod_cast h1⟩
  · rw [div_eq_iff hD.ne']
    linear_combination -he

end GeneralMultibrot.ActualFiniteLandingPortrait
