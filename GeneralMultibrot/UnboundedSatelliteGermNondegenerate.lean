/-
Private GeneralMultibrot research development.
Any actual simple multiplier-power graph at a satellite root has a
nonzero first derivative in its marked spatial coordinate, by actual
petal factorization and the checked child/parent multiplier ratio.
Used for the finite log-left phase ratios, not an assumed graph slope.
-/
module
public import GeneralMultibrot.UnboundedDirectedParabolicLimit
public import GeneralMultibrot.UnboundedLogSatelliteMarking
public import GeneralMultibrot.ElementarySchottkyConsequences

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedSatelliteGermNondegenerate
open UnboundedSatelliteBifurcation UnboundedSatelliteDescent
set_option maxHeartbeats 1800000

/-- True root graph slope for arbitrary actual analytic power-marking,
not merely for one selected local germ. -/
theorem actual_germ_derivative_nonzero {d p k : ℕ} (hd : 2≤d) (hk : 2≤k)
    {c₀ z₀ : ℂ} (hz : ExactPeriodicPoint d c₀ z₀ p)
    (hξ : IsPrimitiveRoot (cycleMultiplier d c₀ z₀ p) k)
    {ω : ℂ} (hω : IsPrimitiveRoot ω k)
    {C Z : ℂ→ℂ} (hC : AnalyticAt ℂ C 0) (hZ : AnalyticAt ℂ Z 0)
    (hC0 : C 0=c₀) (hZ0 : Z 0=z₀)
    (hTurn : ∀ᶠ t in 𝓝[≠] (0:ℂ),C (ω*t)=C t)
    (hMark : ∀ᶠ t in 𝓝[≠] (0:ℂ),ExactPeriodicPoint d (C t) (Z t) (p*k) ∧
      cycleMultiplier d (C t) (Z t) (p*k)=1+t^k) :
    deriv C 0=0 ∧ deriv Z 0≠0 := by
  have hp := hz.1
  have hk0 : 0<k := by omega
  have hω1 : ω≠1 := by
    intro h
    have hdiv := hω.dvd_of_pow_eq_one 1 (by rw [h,one_pow])
    exact (by omega : ¬ k≤1) (Nat.le_of_dvd one_pos hdiv)
  have hCTurn : (fun t : ℂ=>C (ω*t))=ᶠ[𝓝 0] C := by
    have hh := eventually_nhdsWithin_iff.1 hTurn
    filter_upwards [hh] with t ht
    rcases eq_or_ne t 0 with rfl|hne
    · simp
    · exact ht hne
  have hdTurn := (hC.differentiableAt.hasDerivAt.comp_of_eq 0
    ((hasDerivAt_id (0:ℂ)).const_mul ω) (by simp)).congr_of_eventuallyEq hCTurn.symm
  have hCder := hdTurn.unique hC.differentiableAt.hasDerivAt
  have hCzero : deriv C 0=0 := by
    have hh : deriv C 0*(ω-1)=0 := by linear_combination hCder
    exact (mul_eq_zero.1 hh).resolve_right (sub_ne_zero.2 hω1)
  refine ⟨hCzero,?_⟩
  have hξ1 : cycleMultiplier d c₀ z₀ p≠1 := by
    intro h
    have hdiv := hξ.dvd_of_pow_eq_one 1 (by rw [h,one_pow])
    exact (by omega : ¬ k≤1) (Nat.le_of_dvd one_pos hdiv)
  have hξ0 := hξ.ne_zero (by omega)
  have hξN := Complex.norm_eq_one_of_pow_eq_one hξ.pow_eq_one (by omega)
  obtain ⟨γ,hγ0,hγ,hfix⟩ := exists_analytic_periodic_branch hz.periodic.2 hξ1
  have hLd := Levin.nonrepelling_periodic_multiplier_branch_deriv_ne_zero hd hz hγ0 hγ hfix hξ0 hξ1 hξN.le
  have hroot : (cycleMultiplier d c₀ (γ c₀) p)^k=1 := by rw [hγ0];exact hξ.pow_eq_one
  obtain ⟨hlow,hhigh⟩ := SatelliteMultiplicity.actual_satellite_coefficients hd hk hz hξ
  have hl : ∀ i : ℕ, 2 ≤ i → i ≤ k →movedCoefficient d (p*k) γ i c₀=0 := by
    intro i h1 h2
    unfold movedCoefficient
    rw [hγ0]
    exact hlow i h1 h2
  have hh : movedCoefficient d (p*k) γ (k+1) c₀≠0 := by unfold movedCoefficient;rw [hγ0];exact hhigh
  obtain ⟨H,J,hH0,hHa,hJa,hHc,hJc,hHd,hJd,hDiff,hFact⟩ :=
    actual_petal_factorization hd hp hk0 hγ hfix hroot hLd hl hh
  let l := 𝓝[≠] (0:ℂ)
  let u := fun t : ℂ=>Z t-γ (C t)
  let a := fun t : ℂ=>(cycleMultiplier d (C t) (γ (C t)) p)^k-1
  have hCto : Tendsto C l (𝓝 c₀) := (hC0 ▸ hC.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hZto : Tendsto Z l (𝓝 z₀) := (hZ0 ▸ hZ.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hγCto : Tendsto (fun t=>γ (C t)) l (𝓝 z₀) := hγ0 ▸ hγ.continuousAt.tendsto.comp hCto
  have huA : AnalyticAt ℂ u 0 := hZ.fun_sub (hγ.comp_of_eq hC hC0)
  have hu0 : u 0=0 := by unfold u;rw [hZ0,hC0,hγ0,sub_self]
  have hu : Tendsto u l (𝓝 0) := by simpa [u] using hZto.sub hγCto
  have hPair := hCto.prodMk_nhds hu
  have hHu : Tendsto (fun t=>H (C t) (u t)) l (𝓝 (H c₀ 0)) := hHc.tendsto.comp hPair
  have hJu : Tendsto (fun t=>J (C t) (u t)) l (𝓝 (J c₀ 0)) := hJc.tendsto.comp hPair
  have hUne : ∀ᶠ t in l,u t≠0 := by
    filter_upwards [hMark,hCto.eventually hfix] with t ht hγfix
    intro hzero
    have he : Z t=γ (C t) := sub_eq_zero.1 hzero
    have hper : IsPeriodicPt (criticalIter d (C t)) p (Z t) := by rw [he];exact hγfix
    have hmin := hper.minimalPeriod_le hp
    rw [ht.1.2] at hmin
    have : p<p*k := by nlinarith
    omega
  have hUfix : ∀ᶠ t in l,factoredReturn k (H (C t)) (J (C t)) (a t) (u t)=u t := by
    filter_upwards [hMark,hPair.eventually hFact] with t ht hf
    change displacedReturn d (p*k) γ (C t) (u t)=factoredReturn k (H (C t)) (J (C t)) (a t) (u t) at hf
    unfold displacedReturn u at hf
    rw [show γ (C t)+(Z t-γ (C t))=Z t by ring,ht.1.periodic.2] at hf
    exact hf.symm
  have hEquation : ∀ᶠ t in l,a t+(u t)^k*H (C t) (u t)+a t*u t*J (C t) (u t)=0 := by
    filter_upwards [hUfix,hUne] with t ht hu'
    unfold factoredReturn at ht
    exact (mul_eq_zero.mp (show u t*(a t+(u t)^k*H (C t) (u t)+a t*u t*J (C t) (u t))=0 by linear_combination ht)).resolve_left hu'
  have hAne : ∀ᶠ t in l,a t≠0 := by
    filter_upwards [hEquation,hUne,hHu.eventually_ne hH0] with t ht hu' hH'
    intro ha
    rw [ha,zero_add,zero_mul,zero_mul,add_zero] at ht
    exact mul_ne_zero (pow_ne_zero _ hu') hH' ht
  have hData : ∀ᶠ t in l,Z t≠γ (C t) ∧
      (cycleMultiplier d (C t) (γ (C t)) p)^k≠1 ∧
      orbitPoint d (C t) (Z t) (p*k)=Z t ∧
      DifferentiableAt ℂ (H (C t)) (Z t-γ (C t)) ∧
      DifferentiableAt ℂ (J (C t)) (Z t-γ (C t)) := by
    filter_upwards [hMark,hUne,hAne] with t ht hu' ha'
    exact ⟨sub_ne_zero.1 hu',sub_ne_zero.1 ha',ht.1.periodic.2,
      (hDiff _ _).1,(hDiff _ _).2⟩
  have hR := actual_satellite_multiplier_ratio_tendsto hγ0 hγ.continuousAt rfl hCto hZto hHc hH0 hJc hHd hJd hFact hData
  have hR' : Tendsto (fun t=>t^k/a t) l (𝓝 (-(k:ℂ))) := hR.congr' (hMark.mono fun t ht=>by rw [ht.2];ring)
  have hRinv : Tendsto (fun t=>a t/t^k) l (𝓝 ((-(k:ℂ))⁻¹)) := by
    refine (hR'.inv₀ (neg_ne_zero.2 (Nat.cast_ne_zero.2 hk0.ne'))).congr ?_
    intro t
    rw [inv_div]
  have hLim : Tendsto (fun t=>(u t/t)^k) l (𝓝 (-(-(k:ℂ))⁻¹/H c₀ 0)) := by
    have h1 := ((hRinv.neg).mul ((tendsto_const_nhds : Tendsto (fun _ : ℂ=>(1:ℂ)) l (𝓝 1)).add (hu.mul hJu))).div hHu hH0
    have h2 : Tendsto (fun t=>-(a t/t^k)*(1+u t*J (C t) (u t))/H (C t) (u t)) l (𝓝 (-(-(k:ℂ))⁻¹/H c₀ 0)) := by
      convert h1 using 1 <;> simp
    refine h2.congr' ?_
    filter_upwards [hEquation,hHu.eventually_ne hH0,self_mem_nhdsWithin] with t ht hH' ht0
    rw [div_pow]
    field_simp [pow_ne_zero k (show t≠0 from ht0),hH']
    linear_combination -ht
  have huSlope : Tendsto (fun t=>u t/t) l (𝓝 (deriv u 0)) := by
    apply (hasDerivAt_iff_tendsto_slope.1 huA.differentiableAt.hasDerivAt).congr
    intro t
    rw [slope_def_field,hu0,sub_zero,sub_zero]
  have hdu : deriv u 0≠0 := by
    have hh := tendsto_nhds_unique (huSlope.pow k) hLim
    intro hzero
    rw [hzero,zero_pow hk0.ne'] at hh
    exact (div_ne_zero (neg_ne_zero.2 (inv_ne_zero (neg_ne_zero.2 (Nat.cast_ne_zero.2 hk0.ne')))) hH0) hh.symm
  have hγder := hγ.differentiableAt.hasDerivAt.comp_of_eq 0 hC.differentiableAt.hasDerivAt hC0.symm
  have hder : deriv u 0=deriv Z 0:=by
    have hh := (hZ.differentiableAt.hasDerivAt.sub hγder).deriv
    change deriv u 0=deriv Z 0-deriv γ c₀*deriv C 0 at hh
    simpa [hCzero] using hh
  rwa [hder] at hdu

/-- Actual derivatives of all orbit labels on this genuine local graph. -/
theorem actual_phase_slope {d : ℕ} {c₀ z₀ : ℂ} {C Z : ℂ→ℂ}
    (hC : AnalyticAt ℂ C 0) (hZ : AnalyticAt ℂ Z 0) (hC0 : C 0=c₀) (hZ0 : Z 0=z₀)
    (hCd : deriv C 0=0) (j : ℕ) :
    HasDerivAt (fun t=>orbitPoint d (C t) (Z t) j) (cycleMultiplier d c₀ z₀ j*deriv Z 0) 0 := by
  induction j with
  | zero =>
    simpa using hZ.differentiableAt.hasDerivAt
  | succ j ih =>
    have hh := (ih.fun_pow d).fun_add hC.differentiableAt.hasDerivAt
    simpa [orbitPoint_succ,criticalIter,hC0,hZ0,hCd,cycleMultiplier_succ,mul_assoc] using hh

end GeneralMultibrot.UnboundedSatelliteGermNondegenerate
