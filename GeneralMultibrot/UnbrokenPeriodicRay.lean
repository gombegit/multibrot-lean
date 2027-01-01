/-
Canonical actual periodic external ray for any parameter off the corresponding
finite orbit of parameter phases. For escaping parameters the positive ray is
the physical rescaling of a verified holomorphic wedge; in the connected case
it is exactly the original global chart ray.
-/
module

public import GeneralMultibrot.UnbrokenProfileMotion
public import GeneralMultibrot.PeriodicRaySnail

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ParameterRayClassification GeneralMultibrot.PrecriticalFreeProfiles
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.RationalRayLanding

namespace GeneralMultibrot.UnbrokenPeriodicProfile

set_option maxHeartbeats 1000000

structure EscapingWedgeData (d : ℕ) (χ : ℂ × ℂ→ℂ) (c u : ℂ) (m : ℕ) where
  η : ℝ
  ηpos : 0<η
  R : ℂ→ℂ
  holo : DifferentiableOn ℂ R (rayWedge η)
  green : ∀ w∈rayWedge η,greenPotential d c (R w)=profileHeight d c 0*w.re
  agree : EqOn R (profile d χ c u 0) (rayWedge η∩profileHigh d c 0)
  shift : ∀ w∈rayWedge η,(criticalIter d c)^[m] (R w)=R ((d:ℂ)^m*w)

/-- Finite periodic phase-orbit exclusion, stated using actual parameter rays. -/
def PhaseAllowed (d : ℕ) (φ : ℂ × ℂ→ℂ) (c u : ℂ) : Prop :=
  ∀ i : ℕ,c∉phaseParameters d φ (u^(d^i))

noncomputable def actualPeriodicRay (d : ℕ) (χ : ℂ × ℂ→ℂ) (c u : ℂ) (m : ℕ) (t : ℝ) : ℂ := by
  classical
  exact if hc : c∈multibrotSet d then rayPt χ c u t else
    if h : Nonempty (EscapingWedgeData d χ c u m) then
      (Classical.choice h).R ((t/profileHeight d c 0:ℝ):ℂ) else 0

section
variable {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ→ℂ} (C : GlobalChart d φ χ)
include hd C

theorem exists_escapingWedgeData {c u : ℂ} (hc : c∉multibrotSet d) (hu : ‖u‖=1)
    {m : ℕ} (hm : 0<m) (hper : u^(d^m)=u) (hAllowed : PhaseAllowed d φ c u) :
    Nonempty (EscapingWedgeData d χ c u m) := by
  have hAvoid (i : ℕ) : (Real.exp (greenPotential d c c):ℂ)*u^(d^i)≠φ (c,c) := by
    intro he
    apply hAllowed i
    refine ⟨hc,?_⟩
    rw [← he,show greenPotential d c c=(d:ℝ)*greenPotential d c 0 from by
      simpa [criticalIter,zero_pow (show d≠0 by omega)] using greenPotential_step d hd c 0]
  obtain ⟨η,hη,R,hR,hGreen,hEq,hShift⟩ := exists_unbroken_periodic_wedge hd C hc hu hm hper hAvoid
  exact ⟨⟨η,hη,R,hR,hGreen,hEq,hShift⟩⟩

omit C in
theorem escapingWedgeData_agree_real {c u : ℂ} (hc : c∉multibrotSet d) {m : ℕ}
    (A B : EscapingWedgeData d χ c u m) {t : ℝ} (ht : 0<t) : A.R (t:ℂ)=B.R (t:ℂ) := by
  have hOpen := (rayWedge_open A.η).inter (rayWedge_open B.η)
  have hConn := ((rayWedge_convex A.η).inter (rayWedge_convex B.η)).isPreconnected
  have ha1 : (1:ℂ)∈rayWedge A.η := by simpa using rayWedge_real A.ηpos (by norm_num : 0<(1:ℝ))
  have hb1 : (1:ℂ)∈rayWedge B.η := by simpa using rayWedge_real B.ηpos (by norm_num : 0<(1:ℝ))
  have hHigh1 : (1:ℂ)∈profileHigh d c 0 := by
    change greenPotential d c 0<profileHeight d c 0*(1:ℂ).re
    have hcG := greenPotential_pos_of_not_mem hd hc
    rw [profileHeight,zero_add,pow_one,one_re,mul_one]
    exact lt_mul_of_one_lt_left hcG (by exact_mod_cast (show 1<d by omega))
  have he : A.R=ᶠ[𝓝 (1:ℂ)] B.R := by
    filter_upwards [(rayWedge_open A.η).mem_nhds ha1,(rayWedge_open B.η).mem_nhds hb1,
      (profileHigh_open d c 0).mem_nhds hHigh1] with w hw hw' hh
    exact (A.agree ⟨hw,hh⟩).trans (B.agree ⟨hw',hh⟩).symm
  exact ((A.holo.mono inter_subset_left).analyticOnNhd hOpen).eqOn_of_preconnected_of_eventuallyEq
    ((B.holo.mono inter_subset_right).analyticOnNhd hOpen) hConn ⟨ha1,hb1⟩ he
    ⟨rayWedge_real A.ηpos ht,rayWedge_real B.ηpos ht⟩

omit C in
theorem height_pos_of_escape {c : ℂ} (hc : c∉multibrotSet d) : 0<profileHeight d c 0 := by
  unfold profileHeight
  exact mul_pos (pow_pos (by exact_mod_cast (show 0<d by omega)) _) (greenPotential_pos_of_not_mem hd hc)

omit C in
theorem escaping_ray_eq_wedge {c u : ℂ} (hc : c∉multibrotSet d) {m : ℕ}
    (B : EscapingWedgeData d χ c u m) {t : ℝ} (ht : 0<t) :
    actualPeriodicRay d χ c u m t=B.R ((t/profileHeight d c 0:ℝ):ℂ) := by
  classical
  unfold actualPeriodicRay
  rw [dite_eq_right hc,dite_eq_left ⟨B⟩]
  exact escapingWedgeData_agree_real hd hc _ B (div_pos ht (height_pos_of_escape hd hc))

/-- The actual physical Green potential on the normalized (possibly escaping) ray. -/
theorem actualPeriodicRay_green {c u : ℂ} (hu : ‖u‖=1) {m : ℕ} (hm : 0<m)
    (hper : u^(d^m)=u) (hAllowed : PhaseAllowed d φ c u) {t : ℝ} (ht : 0<t) :
    greenPotential d c (actualPeriodicRay d χ c u m t)=t := by
  by_cases hc : c∈multibrotSet d
  · rw [actualPeriodicRay,dite_eq_left hc]
    exact ray_green hd C hc hu ht
  · obtain ⟨B⟩ := exists_escapingWedgeData hd C hc hu hm hper hAllowed
    rw [escaping_ray_eq_wedge hd hc B ht,B.green _ (rayWedge_real B.ηpos
      (div_pos ht (height_pos_of_escape hd hc))),ofReal_re,mul_div_cancel₀]
    exact (height_pos_of_escape hd hc).ne'

/-- Exact physical return scaling, independent of the critical potential. -/
theorem actualPeriodicRay_shift {c u : ℂ} (hu : ‖u‖=1) {m : ℕ} (hm : 0<m)
    (hper : u^(d^m)=u) (hAllowed : PhaseAllowed d φ c u) {t : ℝ} (ht : 0<t) :
    (criticalIter d c)^[m] (actualPeriodicRay d χ c u m t)=
      actualPeriodicRay d χ c u m ((d:ℝ)^m*t) := by
  by_cases hc : c∈multibrotSet d
  · rw [actualPeriodicRay,dite_eq_left hc,actualPeriodicRay,dite_eq_left hc,map_iterate_ray hd C hc hu ht m,hper]
  · obtain ⟨B⟩ := exists_escapingWedgeData hd C hc hu hm hper hAllowed
    have hHt : 0<t/profileHeight d c 0 := div_pos ht (height_pos_of_escape hd hc)
    have hDt : 0<(d:ℝ)^m*t := by positivity
    rw [escaping_ray_eq_wedge hd hc B ht,escaping_ray_eq_wedge hd hc B hDt,
      B.shift _ (rayWedge_real B.ηpos hHt)]
    congr 1
    push_cast
    ring

/-- Above the true critical potential the extended physical ray is exactly the original
global-chart ray, by its normalization. -/
theorem actualPeriodicRay_eq_high {c u : ℂ} (hu : ‖u‖=1) {m : ℕ} (hm : 0<m)
    (hper : u^(d^m)=u) (hAllowed : PhaseAllowed d φ c u) {t : ℝ}
    (ht : greenPotential d c 0<t) :
    actualPeriodicRay d χ c u m t=rayPt χ c u t := by
  have ht0 := (greenPotential_nonneg d hd c 0).trans_lt ht
  by_cases hc : c∈multibrotSet d
  · rw [actualPeriodicRay,dite_eq_left hc]
  · obtain ⟨B⟩ := exists_escapingWedgeData hd C hc hu hm hper hAllowed
    have hH : 0<profileHeight d c 0 := height_pos_of_escape hd hc
    rw [escaping_ray_eq_wedge hd hc B ht0]
    have wh : (((t/profileHeight d c 0):ℝ):ℂ)∈profileHigh d c 0 := by
      change greenPotential d c 0<profileHeight d c 0*(t/profileHeight d c 0)
      rwa [mul_div_cancel₀ _ hH.ne']
    rw [B.agree ⟨rayWedge_real B.ηpos (div_pos ht0 hH),wh⟩]
    unfold profile rayPt
    rw [pow_zero,pow_one,ofReal_div,mul_div_cancel₀ _ (ofReal_ne_zero.mpr hH.ne')]
    rw [← ofReal_exp]

/-- Actual canonical periodic ray landing for every allowed parameter with nonempty
filled Julia set. -/
theorem actualPeriodicRay_lands {c u : ℂ} (hu : ‖u‖=1) {m : ℕ} (hm : 0<m)
    (hper : u^(d^m)=u) (hAllowed : PhaseAllowed d φ c u)
    (hK : (filledJuliaSet d c).Nonempty) :
    ∃ z,PeriodicPointOfPeriod d c z m∧ Tendsto (actualPeriodicRay d χ c u m) (𝓝[>] 0) (𝓝 z) := by
  by_cases hc : c∈multibrotSet d
  · obtain ⟨z,hz,hJ,hland⟩ := periodic_ray_lands hd C hc hu hm hper
    refine ⟨z,⟨hm,hz⟩,hland.congr' ?_⟩
    exact Eventually.of_forall (fun t=>by rw [actualPeriodicRay,dite_eq_left hc])
  · obtain ⟨B⟩ := exists_escapingWedgeData hd C hc hu hm hper hAllowed
    have hH : 0<profileHeight d c 0 := height_pos_of_escape hd hc
    obtain ⟨z,hz,hland⟩ := periodic_wedge_profile_lands hd hm B.ηpos hH B.holo B.green B.shift hK
    have hscale : Tendsto (fun t : ℝ=>t/profileHeight d c 0) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have hcont : Continuous (fun t : ℝ=>t/profileHeight d c 0) := by fun_prop
        simpa [zero_div] using (hcont.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact div_pos ht hH
    refine ⟨z,hz,(hland.comp hscale).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (escaping_ray_eq_wedge hd hc B ht).symm

end
end GeneralMultibrot.UnbrokenPeriodicProfile
