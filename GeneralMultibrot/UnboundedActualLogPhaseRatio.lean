/-
Private GeneralMultibrot research development.
Finite log-left ratios for all actual satellite phases from the
genuine simple marked analytic power germ and exact primitive
parent multiplier. No assumption that phases share the same limit.
-/
module
public import GeneralMultibrot.UnboundedActualLogGerm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualLogPhaseRatio
open UnboundedMarkedMultiplierCover UnboundedSatelliteGermNondegenerate
open UnboundedActualLogGerm
set_option maxHeartbeats 1700000

lemma phase_parent_nonzero {d p k : ℕ} {c z : ℂ} (hz : ExactPeriodicPoint d c z p)
    (hξ : IsPrimitiveRoot (cycleMultiplier d c z p) k) {i : ℕ} (hi : i≤p*k) :
    cycleMultiplier d c z i≠0 := by
  intro he
  have hh := cycleMultiplier_add d c z (p*k-i) i
  rw [show p*k-i+i=p*k by omega,cycleMultiplier_period_mul hz.periodic,hξ.pow_eq_one,he,mul_zero] at hh
  exact one_ne_zero hh

lemma old_phase_difference_ne {d p k : ℕ} {c z : ℂ} (hk : 2≤k)
    (hz : ExactPeriodicPoint d c z p) (hξ : IsPrimitiveRoot (cycleMultiplier d c z p) k)
    {i j : ℕ} (hi : i<p*k) (hj : j<p*k) (hij : i≠j)
    (hEq : orbitPoint d c z i=orbitPoint d c z j) :
    cycleMultiplier d c z i≠cycleMultiplier d c z j := by
  wlog hle : i≤j generalizing i j
  · exact (this hj hi hij.symm hEq.symm (by omega)).symm
  have hp := hz.1
  have hmod : i%p=j%p := by
    have hh : orbitPoint d c z (i%p)=orbitPoint d c z (j%p) := by
      change (criticalIter d c)^[i%p] z=(criticalIter d c)^[j%p] z
      rw [←hz.2,Function.iterate_mod_minimalPeriod_eq,Function.iterate_mod_minimalPeriod_eq]
      exact hEq
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (by rw [hz.2];exact Nat.mod_lt i hp)
      (by rw [hz.2];exact Nat.mod_lt j hp)).1 hh
  have hdiv : p∣j-i := (show i≡j [MOD p] from hmod).dvd'
  obtain ⟨m,hm⟩ := hdiv
  have hjm : j=p*m+i := by omega
  have hm0 : 0<m := by
    by_contra hn
    have hmz : m=0 := by omega
    rw [hmz,mul_zero,zero_add] at hjm
    exact hij hjm.symm
  have hmK : m<k := by
    by_contra hn
    have hh := Nat.mul_le_mul_left p (show k≤m by omega)
    omega
  have hzI : PeriodicPointOfPeriod d c (orbitPoint d c z i) p := hz.periodic.iterate i
  have hprod : cycleMultiplier d c z j=(cycleMultiplier d c z p)^m*cycleMultiplier d c z i := by
    rw [hjm,cycleMultiplier_add,cycleMultiplier_period_mul hzI,cycleMultiplier_periodic_shift hz.periodic i]
  intro he
  have hh : (cycleMultiplier d c z p)^m=1 := by
    apply mul_right_cancel₀ (phase_parent_nonzero hz hξ hi.le)
    rw [←hprod,one_mul,he]
  exact (not_le_of_gt hmK) (Nat.le_of_dvd hm0 (hξ.dvd_of_pow_eq_one m hh))

/-- Finite complex phase ratio on the punctured actual local germ. -/
theorem actual_germ_phase_ratio {d p k h : ℕ} (hd : 2≤d) (hk : 2≤k)
    {c₀ z₀ : ℂ} (hz : ExactPeriodicPoint d c₀ z₀ p)
    (hξ : IsPrimitiveRoot (cycleMultiplier d c₀ z₀ p) k) (hph : p∣h)
    {c z : ℂ→ℂ} (hc : AnalyticAt ℂ c 0) (hza : AnalyticAt ℂ z 0)
    (hc0 : c 0=c₀) (hz0 : z 0=z₀) (hcd : deriv c 0=0) (hzd : deriv z 0≠0)
    {i j : ℕ} (hi : i<p*k) (hj : j<p*k) (hij : i≠j) :
    ∃ l : ℂ,Tendsto (fun t=>
      (orbitPoint d (c t) (z t) (i+h)-orbitPoint d (c t) (z t) i)/
      (orbitPoint d (c t) (z t) j-orbitPoint d (c t) (z t) i)) (𝓝[≠] (0:ℂ)) (𝓝 l) := by
  let X := fun j (t : ℂ)=>orbitPoint d (c t) (z t) j
  have hX0 : ∀ j,X j 0=orbitPoint d c₀ z₀ j := by intro j;unfold X;rw [hc0,hz0]
  have hXd : ∀ j,HasDerivAt (X j) (cycleMultiplier d c₀ z₀ j*deriv z 0) 0 :=
    fun j=>actual_phase_slope hc hza hc0 hz0 hcd j
  let N := fun t=>X (i+h) t-X i t
  let D := fun t=>X j t-X i t
  have hN0 : N 0=0 := by
    unfold N
    rw [hX0,hX0,orbitPoint_add]
    obtain ⟨m,hm⟩ := hph
    rw [hm,show orbitPoint d c₀ z₀ (p*m)=z₀ from
      (show IsPeriodicPt (criticalIter d c₀) p z₀ from hz.periodic.2).mul_const m,sub_self]
  have hNd : HasDerivAt N ((cycleMultiplier d c₀ z₀ (i+h))*deriv z 0-cycleMultiplier d c₀ z₀ i*deriv z 0) 0 := (hXd (i+h)).fun_sub (hXd i)
  have hDd : HasDerivAt D ((cycleMultiplier d c₀ z₀ j)*deriv z 0-cycleMultiplier d c₀ z₀ i*deriv z 0) 0 := (hXd j).fun_sub (hXd i)
  rcases eq_or_ne (D 0) 0 with hD0|hD0
  · have hOld : orbitPoint d c₀ z₀ i=orbitPoint d c₀ z₀ j := by
      unfold D at hD0
      rw [hX0,hX0] at hD0
      exact (sub_eq_zero.1 hD0).symm
    have hDen : cycleMultiplier d c₀ z₀ j*deriv z 0-cycleMultiplier d c₀ z₀ i*deriv z 0≠0 := by
      rw [←sub_mul]
      exact mul_ne_zero (sub_ne_zero.2 (old_phase_difference_ne hk hz hξ hi hj hij hOld).symm) hzd
    have hNt : Tendsto (fun t=>N t/t) (𝓝[≠] (0:ℂ))
        (𝓝 (cycleMultiplier d c₀ z₀ (i+h)*deriv z 0-cycleMultiplier d c₀ z₀ i*deriv z 0)) := by
      refine (hasDerivAt_iff_tendsto_slope.1 hNd).congr ?_
      intro t
      rw [slope_def_field,hN0,sub_zero,sub_zero]
    have hDt : Tendsto (fun t=>D t/t) (𝓝[≠] (0:ℂ))
        (𝓝 (cycleMultiplier d c₀ z₀ j*deriv z 0-cycleMultiplier d c₀ z₀ i*deriv z 0)) := by
      refine (hasDerivAt_iff_tendsto_slope.1 hDd).congr ?_
      intro t
      rw [slope_def_field,hD0,sub_zero,sub_zero]
    refine ⟨_,(hNt.div hDt hDen).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    change N t/t/(D t/t)=N t/D t
    exact div_div_div_cancel_right₀ (show t≠0 from ht) (N t) (D t)
  · refine ⟨0,?_⟩
    have hNt : Tendsto N (𝓝[≠] (0:ℂ)) (𝓝 0) := by simpa [hN0] using hNd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hDt : Tendsto D (𝓝[≠] (0:ℂ)) (𝓝 (D 0)) := hDd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    change Tendsto (fun t=>N t/D t) (𝓝[≠] (0:ℂ)) (𝓝 0)
    have hh := hNt.div hDt hD0
    change Tendsto (fun t=>N t/D t) (𝓝[≠] (0:ℂ)) (𝓝 (0/D 0)) at hh
    simpa only [zero_div] using hh

/-- Finite log-left ratio for all natural phase representatives. -/
theorem actual_log_phase_ratio_nat {d p k h : ℕ} (hd : 2≤d) (hk : 2≤k)
    {c₀ z₀ : ℂ} (hz : ExactPeriodicPoint d c₀ z₀ p)
    (hξ : IsPrimitiveRoot (cycleMultiplier d c₀ z₀ p) k)
    {R : ℝ} (hR : 0<R) {C Z : ℂ→ℂ}
    (hC : AnalyticOnNhd ℂ C (logHalfPlane R)) (hZ : AnalyticOnNhd ℂ Z (logHalfPlane R))
    (hph : p∣h) (hkh : p*k∣k*h)
    (hMark : ∀ s∈logHalfPlane R,ExactPeriodicPoint d (C s) (Z s) (p*k) ∧
      cycleMultiplier d (C s) (Z s) (p*k)=1+Complex.exp s ∧
      C (s+logTurn)=C s ∧ Z (s+logTurn)=orbitPoint d (C s) (Z s) h)
    (hCto : Tendsto C (comap Complex.re atBot) (𝓝 c₀))
    (hZto : Tendsto Z (comap Complex.re atBot) (𝓝 z₀))
    {i j : ℕ} (hi : i<p*k) (hj : j<p*k) (hij : i≠j) :
    ∃ l : ℂ,Tendsto (fun s=>
      (orbitPoint d (C s) (Z s) (i+h)-orbitPoint d (C s) (Z s) i)/
      (orbitPoint d (C s) (Z s) j-orbitPoint d (C s) (Z s) i)) (comap re atBot) (𝓝 l) := by
  obtain ⟨c,z,hca,hza,hc0,hz0,hcd,hzd,hEq⟩ :=
    actual_log_germ_nondegenerate hd hk hz hξ hR hC hZ hkh hMark hCto hZto
  obtain ⟨l,hl⟩ := actual_germ_phase_ratio hd hk hz hξ hph hca hza hc0 hz0 hcd hzd hi hj hij
  refine ⟨l,(hl.comp (log_power_tends_zero (by omega : 0<k))).congr' ?_⟩
  filter_upwards [tendsto_comap.eventually_lt_atBot (Real.log R)] with s hs
  have hh := hEq s hs
  dsimp
  rw [hh.1,hh.2]

end GeneralMultibrot.UnboundedActualLogPhaseRatio
