/- Private GeneralMultibrot research development.
Derivation of the critical-orbit distinctness field of actual visit data
from the true nearly neutral marked orbit and neutral root.
-/
module
public import GeneralMultibrot.VisitsBase
public import GeneralMultibrot.UnboundedUniformCriticalNoRepeat

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedNearRoot (Cyc)
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.UnboundedUniformCriticalNoRepeat
namespace GeneralMultibrot.ActualVisitSatelliteData
set_option maxHeartbeats 1100000
variable [Deg : CuspDegree]

theorem cyc_exact_period {C Λ : ℝ} (Z : Cyc C Λ) {s : ℂ} (hs : s.re<Λ) :
    ExactPeriodicPoint Deg.d (Z.c s) (Z.w 0 s) Z.n := by
  let f₀ := criticalIter Deg.d (Z.c s)
  have hfix : IsPeriodicPt f₀ Z.n (Z.w 0 s) := by
    change (UnboundedNearRoot.f (Z.c s))^[Z.n] (Z.w 0 s)=Z.w 0 s
    rw [Cyc.iter_w hs,Z.per]
  have hmin : minimalPeriod f₀ (Z.w 0 s) ≤ Z.n := hfix.minimalPeriod_le Z.n_pos
  refine ⟨Z.n_pos,le_antisymm hmin ?_⟩
  by_contra! hlt
  let m := minimalPeriod f₀ (Z.w 0 s)
  have hm : 0<m := hfix.minimalPeriod_pos Z.n_pos
  have hmLt : m<Z.n := hlt
  have hmfix := isPeriodicPt_minimalPeriod f₀ (Z.w 0 s)
  change (UnboundedNearRoot.f (Z.c s))^[m] (Z.w 0 s)=Z.w 0 s at hmfix
  rw [Cyc.iter_w hs,zero_add] at hmfix
  apply Z.ne 0 m s hs ?_ hmfix
  intro hdiv
  have hdiv' : Z.n∣m := Int.ofNat_dvd.1 (by simpa using hdiv)
  exact (not_le_of_gt hmLt) (Nat.le_of_dvd hm hdiv')

/-- The uniform near-one injectivity required by the visit construction
is proved for true marked cycles and their neutral root, not assumed. -/
theorem actual_visit_satellite_data :
    ∃ ε : ℝ,0<ε ∧ ∀ {C Λ : ℝ},Real.exp Λ≤ε/4→∀ Z : Cyc C Λ,
      ∀ ψ : ℂ → ℂ,DifferentiableOn ℂ ψ (ball 1 (Real.exp Λ))→
      (∀ s : ℂ,s.re<Λ→Z.c s=ψ (1+exp s))→
      (∀ μ∈ball (1:ℂ) (Real.exp Λ),‖ψ μ‖≤3)→
      (∀ t : ℝ,t<Λ→t<0→
        Z.w 0 ((t:ℂ)+Real.pi*I) ∈ GeneralMultibrot.FatouComponentCover.fatouComponent Deg.d (Z.c ((t:ℂ)+Real.pi*I)) 0)→
      (∃ z : ℂ,orbitPoint Deg.d (ψ 1) z Z.n=z ∧ cycleMultiplier Deg.d (ψ 1) z Z.n=1)→
      ∃ Y : GeneralMultibrot.Visits.Sat C Λ,Y.toCyc=Z ∧ Y.ψ=ψ := by
  obtain ⟨ε,hε,H⟩ := actual_uniform_critical_injective
  refine ⟨ε,hε,?_⟩
  intro C Λ hΛ Z ψ hψ hc hnorm hPhase0 hroot
  have hcor : ∀ N : ℕ,1≤N→∀ μ : ℂ,N*‖μ-1‖<Real.exp Λ→
      InjOn (fun l : ℕ=>(UnboundedNearRoot.f (ψ μ))^[l] 0) (Iic (N*Z.n)) := by
    intro N hN μ hμ
    by_cases hμ1 : μ=1
    · subst μ
      obtain ⟨z,hz,hm⟩ := hroot
      exact (actual_parabolic_critical_injective Deg.hd Z.n_pos hz hm).injOn
    · let s := Complex.log (μ-1)
      have hne : μ-1≠0 := sub_ne_zero.mpr hμ1
      have hN' : (1:ℝ)≤N := by exact_mod_cast hN
      have hs' : ‖μ-1‖<Real.exp Λ :=
        (le_mul_of_one_le_left (norm_nonneg _) hN').trans_lt hμ
      have hs : s.re<Λ := by
        change (Complex.log (μ-1)).re<Λ
        rw [Complex.log_re]
        exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hne)).2 hs'
      have hμs : 1+exp s=μ := by
        dsimp [s]
        rw [Complex.exp_log hne]
        ring
      have hcp : Z.c s=ψ μ := by rw [hc s hs,hμs]
      have hz := cyc_exact_period Z hs
      have hm : cycleMultiplier Deg.d (Z.c s) (Z.w 0 s) Z.n=μ := by
        have hD := (Z.mult 0 s hs).deriv
        rwa [hμs,GeneralMultibrot.UnboundedNearRoot.f,deriv_iterate_eq_cycleMultiplier] at hD
      have hbound : ‖μ-1‖≤ε/((N:ℝ)+3) := by
        rw [le_div_iff₀ (by positivity)]
        have h2 : (N:ℝ)+3≤4*(N:ℝ) := by linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (μ-1))
        nlinarith
      have hI := H Deg.d Z.n N Deg.hd (Z.c s) (Z.w 0 s) hz (by rw [hm];exact hbound)
      rw [hcp] at hI
      exact hI.mono (Iic_subset_Iic.2 (Nat.mul_le_mul_right _ (by omega)))
  let Y : GeneralMultibrot.Visits.Sat C Λ :=
    { toCyc := Z, ψ := ψ, ψ_diff := hψ, c_eq := hc, c_le := hnorm, phase0 := hPhase0, cor_4_2a := hcor }
  exact ⟨Y,rfl,rfl⟩

end GeneralMultibrot.ActualVisitSatelliteData
