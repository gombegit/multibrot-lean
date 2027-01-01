module

public import GeneralMultibrot.MovingPreperiodicRayProfiles
public import GeneralMultibrot.AnalyticZeroPersistence

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.MovingPreperiodicRayProfiles GeneralMultibrot.ContinuousZeroPersistence
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.PreperiodicParameterLanding
open GeneralMultibrot.RationalRayLanding GeneralMultibrot.RayPullbackLanding

namespace GeneralMultibrot.MisiurewiczParameterAccess

set_option maxHeartbeats 1000000

/-- Every actual eventual-periodic dynamical ray landing at a critical
value whose forward chain leads noncritically to a repelling periodic
point gives the same-phase parameter-ray cluster. This is the converse
to the critical-value ray relation in the repelling case, using actual
moving profiles and continuous persistence of isolated analytic zeros. -/
theorem critical_value_phase_cluster {d m n : ℕ} (hd : 2≤d) (hn : 0<n)
    {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ) {c₀ w u : ℂ}
    (hc₀ : c₀∈multibrotSet d) (hu : ‖u‖=1)
    (hphase : (u^(d^m))^(d^n)=u^(d^m))
    (hw : orbitPoint d c₀ c₀ m=w) (hm : cycleMultiplier d c₀ c₀ m≠0)
    (hfix : orbitPoint d c₀ w n=w) (hrep : 1<‖cycleMultiplier d c₀ w n‖)
    (hland : Tendsto (rayPt χ c₀ u) (𝓝[>] 0) (𝓝 c₀))
    (hwland : Tendsto (rayPt χ c₀ (u^(d^m))) (𝓝[>] 0) (𝓝 w)) :
    c₀∈closure (phaseParameters d φ u) := by
  obtain ⟨V,hV,ψ,A,T,hT,hVopen,hψ0,hψ,hψfix,hAc,hAlim,hAG,hmatch⟩ :=
    exists_moving_preperiodic_profiles hd hn C hc₀ hu hphase hw hm hfix hrep hland hwland
  let F : ℂ→ℂ := fun c=>c-ψ c
  let G : ℕ→ℂ→ℂ := fun k c=>c-A k c
  have hF : AnalyticAt ℂ F c₀ := analyticAt_id.sub hψ
  have hF0 : F c₀=0 := by dsimp [F]; rw [hψ0,sub_self]
  have hnc : ¬ ∀ᶠ c in 𝓝 c₀,F c=F c₀ := by
    intro h
    have hh : ∀ᶠ c : ℂ in 𝓝 c₀,c∈{c : ℂ | criticalOrbit d c (m+1+n)=criticalOrbit d c (m+1)} := by
      filter_upwards [h,hV] with c hc hcv
      rw [hF0] at hc
      have he : ψ c=c := (sub_eq_zero.mp hc).symm
      have hper := hψfix c hcv
      rw [he] at hper
      have hstart : orbitPoint d c c m=criticalOrbit d c (m+1) := by
        change orbitPoint d c c m=orbitPoint d c 0 (m+1)
        rw [orbitPoint_add,orbitPoint_succ,orbitPoint_zero,zero_pow (by omega : d≠0),zero_add]
      have hper' : orbitPoint d c (criticalOrbit d c (m+1)) n=criticalOrbit d c (m+1) := by
        rw [← hstart]
        exact hper
      exact critical_orbit_repetition_from rfl hper' le_rfl
    exact not_isOpen_singleton c₀ (isOpen_singleton_of_finite_mem_nhds _ hh
      (finite_critical_orbit_repetition hd (show 0<m+1 by omega) hn))
  have hGc : ∀ᶠ k : ℕ in atTop,ContinuousOn (G k) V :=
    Eventually.of_forall fun k=>(continuousOn_id.sub (hAc k))
  have hGunif : TendstoUniformlyOn G F atTop V := by
    rw [Metric.tendstoUniformlyOn_iff] at hAlim ⊢
    intro ε hε
    filter_upwards [hAlim ε hε] with k hk c hc
    have hh := hk c hc
    rw [dist_eq_norm] at hh ⊢
    dsimp [F,G]
    rw [sub_sub_sub_cancel_left]
    rw [norm_sub_rev]
    exact hh
  have hzero := analytic_zero_persists hV hF hF0 hnc hGc hGunif
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨k,c,hcU,hzero'⟩ := (hzero (U∩V) (inter_mem hU hV)).exists
  have hEq : A k c=c := (sub_eq_zero.mp hzero').symm
  have hG := hAG k c hcU.2
  have hcG : greenPotential d c c=(d:ℝ)*greenPotential d c 0 := by
    have h := greenPotential_step d hd c 0
    simpa [criticalIter,zero_pow (by omega : d≠0)] using h
  rw [hEq,hcG] at hG
  have hT' : 0<T/((d:ℝ)^n)^k := by positivity
  have hdR : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have hpos : 0<(d:ℝ)*greenPotential d c 0 := hG ▸ hT'
  have hG0 : 0<greenPotential d c 0 := pos_of_mul_pos_right hpos (zero_le_one.trans hdR.le)
  have hcOut : c∉multibrotSet d := fun h=>hG0.ne' (greenPotential_zero_of_mem hd h)
  have hgt : greenPotential d c 0<T/((d:ℝ)^n)^k := by
    rw [← hG]
    simpa using mul_lt_mul_of_pos_right hdR hG0
  have hmatch' := hmatch k c hcU.2 hgt
  rw [hEq] at hmatch'
  have hφ := ray_phi_any C hu hgt
  rw [← hmatch',← hG] at hφ
  exact ⟨c,hcU.1,⟨hcOut,hφ⟩⟩

end GeneralMultibrot.MisiurewiczParameterAccess
