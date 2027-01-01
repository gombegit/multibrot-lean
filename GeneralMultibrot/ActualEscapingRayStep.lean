/-
True one-step covariance of the unbroken periodic ray, including below
the critical potential. The extension is identified by analytic identity
on intersecting normalized holomorphic wedges, not by symbolic choice.
-/
module
public import GeneralMultibrot.PeriodicLandingMotionAllParameters
public import GeneralMultibrot.ActualCoLandingPeriod

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.PrecriticalFreeProfiles GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ParameterRayClassification
open GeneralMultibrot.RayPullbackLanding

namespace GeneralMultibrot.ActualEscapingRayStep
set_option maxHeartbeats 1500000

theorem phaseAllowed_pow {d : ℕ} {φ : ℂ × ℂ → ℂ} {c u : ℂ}
    (h : PhaseAllowed d φ c u) (j : ℕ) : PhaseAllowed d φ c (u^(d^j)) := by
  intro i
  rw [← pow_mul,← pow_add]
  exact h (j+i)

theorem phasePeriod_pow {d m : ℕ} {u : ℂ}
    (h : u^(d^m)=u) (j : ℕ) : (u^(d^j))^(d^m)=u^(d^j) := by
  rw [← pow_mul,mul_comm,pow_mul,h]

theorem phaseAllowed_step {d : ℕ} {φ : ℂ × ℂ → ℂ} {c u : ℂ}
    (h : PhaseAllowed d φ c u) : PhaseAllowed d φ c (u^d) := by
  simpa only [pow_one] using phaseAllowed_pow h 1

theorem phasePeriod_step {d m : ℕ} {u : ℂ}
    (h : u^(d^m)=u) : (u^d)^(d^m)=u^d := by
  simpa only [pow_one] using phasePeriod_pow h 1

theorem actualPeriodicRay_step {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ}
    (C : GlobalChart d φ χ) {c u : ℂ} (hu : ‖u‖=1) {m : ℕ} (hm : 0<m)
    (hper : u^(d^m)=u) (hAllowed : PhaseAllowed d φ c u) {t : ℝ} (ht : 0<t) :
    criticalIter d c (actualPeriodicRay d χ c u m t)=
      actualPeriodicRay d χ c (u^d) m ((d:ℝ)*t) := by
  have hu' : ‖u^d‖=1 := by rw [norm_pow,hu,one_pow]
  have hdR : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have hd0 := zero_lt_one.trans hdR
  have ht' : 0<(d:ℝ)*t := mul_pos hd0 ht
  by_cases hc : c∈multibrotSet d
  · rw [actualPeriodicRay,dite_eq_left hc,actualPeriodicRay,dite_eq_left hc]
    exact map_ray_any hd C hu (by rw [greenPotential_zero_of_mem hd hc];exact ht)
  obtain ⟨A⟩ := exists_escapingWedgeData hd C hc hu hm hper hAllowed
  obtain ⟨B⟩ := exists_escapingWedgeData hd C hc hu' hm (phasePeriod_step hper) (phaseAllowed_step hAllowed)
  let U := rayWedge A.η∩rayWedge B.η
  let F : ℂ→ℂ := fun w=>criticalIter d c (A.R w)
  let H : ℂ→ℂ := fun w=>B.R ((d:ℂ)*w)
  have hUo : IsOpen U := (rayWedge_open _).inter (rayWedge_open _)
  have hUconn : IsPreconnected U := ((rayWedge_convex _).inter (rayWedge_convex _)).isPreconnected
  have hF : DifferentiableOn ℂ F U :=
    (differentiable_criticalIter d c).comp_differentiableOn (A.holo.mono inter_subset_left)
  have hH : DifferentiableOn ℂ H U :=
    B.holo.comp (by fun_prop) (fun w hw=>rayWedge_scale hd0 hw.2)
  have hHigh (a : ℝ) (ha : 1≤a) : F (a:ℂ)=H (a:ℂ) := by
    have ha0 : 0<a := zero_lt_one.trans_le ha
    let s := profileHeight d c 0*a
    have hP := height_pos_of_escape hd hc
    have hs : 0<s := mul_pos hP ha0
    have hsG : greenPotential d c 0<s := by
      have hG := greenPotential_pos_of_not_mem hd hc
      have hP' : greenPotential d c 0<profileHeight d c 0 := by
        unfold profileHeight
        rw [zero_add,pow_one]
        exact lt_mul_of_one_lt_left hG hdR
      exact hP'.trans_le (le_mul_of_one_le_right hP.le ha)
    have hsG' : greenPotential d c 0<(d:ℝ)*s := hsG.trans (lt_mul_of_one_lt_left hs hdR)
    have hA := escaping_ray_eq_wedge hd hc A hs
    have hB := escaping_ray_eq_wedge hd hc B (mul_pos hd0 hs)
    have hAs : s/profileHeight d c 0=a := by dsimp [s];field_simp
    have hBs : (d:ℝ)*s/profileHeight d c 0=(d:ℝ)*a := by dsimp [s];field_simp
    rw [hAs] at hA
    rw [hBs,ofReal_mul,ofReal_natCast] at hB
    change criticalIter d c (A.R (a:ℂ))=B.R ((d:ℂ)*(a:ℂ))
    rw [← hA,← hB,
      actualPeriodicRay_eq_high hd C hu hm hper hAllowed hsG,
      actualPeriodicRay_eq_high hd C hu' hm (phasePeriod_step hper) (phaseAllowed_step hAllowed) hsG']
    exact map_ray_any hd C hu hsG
  have hEq : EqOn F H U := by
    apply (hF.analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq (hH.analyticOnNhd hUo)
      hUconn (z₀:=(1:ℂ)) ⟨by simpa using rayWedge_real A.ηpos zero_lt_one,
        by simpa using rayWedge_real B.ηpos zero_lt_one⟩
    let a : ℕ→ℝ := fun j=>1+1/((j:ℝ)+1)
    have hat : Tendsto a atTop (𝓝 1) := by
      simpa [a] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hac : Tendsto (fun j=>((a j):ℂ)) atTop (𝓝 (1:ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hat
    have ha1 : ∀ j,((a j):ℂ)≠1 := by
      intro j he
      have hr := congrArg Complex.re he
      change a j=1 at hr
      have hp : 0<1/((j:ℝ)+1) := by positivity
      dsimp [a] at hr
      linarith
    have hf : Tendsto (fun j=>((a j):ℂ)) atTop (𝓝[≠] (1:ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hac,Eventually.of_forall ha1⟩
    apply hf.frequently (Frequently.of_forall fun j=>hHigh (a j) (by dsimp [a];exact le_add_of_nonneg_right (by positivity)))
  let a := t/profileHeight d c 0
  have ha : 0<a := div_pos ht (height_pos_of_escape hd hc)
  have h := hEq (show (a:ℂ)∈U from ⟨rayWedge_real A.ηpos ha,rayWedge_real B.ηpos ha⟩)
  rw [escaping_ray_eq_wedge hd hc A ht,escaping_ray_eq_wedge hd hc B ht']
  change F (a:ℂ)=B.R ((((d:ℝ)*t/profileHeight d c 0):ℝ):ℂ)
  rw [show ((d:ℝ)*t/profileHeight d c 0)=(d:ℝ)*a from by dsimp [a];ring,
    ofReal_mul,ofReal_natCast]
  exact h

theorem actualPeriodicRay_step_iterate {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ}
    (C : GlobalChart d φ χ) {c u : ℂ} (hu : ‖u‖=1) {m : ℕ} (hm : 0<m)
    (hper : u^(d^m)=u) (hAllowed : PhaseAllowed d φ c u) {t : ℝ} (ht : 0<t)
    (i : ℕ) :
    orbitPoint d c (actualPeriodicRay d χ c u m t) i=
      actualPeriodicRay d χ c (u^(d^i)) m ((d:ℝ)^i*t) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [orbitPoint_succ,← show criticalIter d c (orbitPoint d c _ i)
      = (orbitPoint d c _ i)^d+c from rfl,ih]
    have hpos : 0<(d:ℝ)^i*t := mul_pos (pow_pos (by exact_mod_cast (show 0<d by omega)) _) ht
    rw [actualPeriodicRay_step hd C (by rw [norm_pow,hu,one_pow]) hm
      (phasePeriod_pow hper i) (phaseAllowed_pow hAllowed i) hpos,← pow_mul,
      ← pow_succ]
    congr 1
    rw [pow_succ]
    ring

/-- An allowed periodic ray cannot hit the critical point, including
at the critical Green height. -/
theorem actualPeriodicRay_avoids_critical {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ}
    (C : GlobalChart d φ χ) {c u : ℂ} (hc : c∉multibrotSet d)
    (hu : ‖u‖=1) {m : ℕ} (hm : 0<m) (hper : u^(d^m)=u)
    (hAllowed : PhaseAllowed d φ c u) {t : ℝ} (ht : 0<t) :
    actualPeriodicRay d χ c u m t≠0 := by
  intro he
  have htG := actualPeriodicRay_green hd C hu hm hper hAllowed ht
  rw [he] at htG
  have hGt := greenPotential_pos_of_not_mem hd hc
  have hdR : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have hhigh : greenPotential d c 0<(d:ℝ)*t := by rw [← htG];exact lt_mul_of_one_lt_left hGt hdR
  have hu' : ‖u^d‖=1 := by rw [norm_pow,hu,one_pow]
  have h := actualPeriodicRay_step hd C hu hm hper hAllowed ht
  rw [he,actualPeriodicRay_eq_high hd C hu' hm (phasePeriod_step hper)
    (phaseAllowed_step hAllowed) hhigh,criticalIter,zero_pow (by omega : d≠0),zero_add] at h
  have hφ := ray_phi_any C hu' hhigh
  rw [← h,← htG] at hφ
  exact hAllowed 1 ⟨hc,by simpa only [pow_one] using hφ⟩

end GeneralMultibrot.ActualEscapingRayStep
