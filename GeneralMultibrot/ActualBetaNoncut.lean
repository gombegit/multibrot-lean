/-
Unconditional degree-independent noncut of a fixed-angle ray landing.
Neither Julia local connectivity nor an external Schottky axiom is used.
-/
module
public import GeneralMultibrot.ActualBetaNoncutCore
public import GeneralMultibrot.ElementarySchottky
public import GeneralMultibrot.ActualPeriodicParameterLanding

@[expose] public section
open Set Filter Topology Complex
open GeneralMultibrot.ActualBetaNoncutCore GeneralMultibrot.ElementarySchottky
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualPeriodicParameterLanding
namespace GeneralMultibrot.ActualBetaNoncut

/-- A nonzero fixed landing of any fixed external phase is not a cutpoint
of the actual connected filled Julia set, for all d≥2. -/
theorem actual_beta_noncut_of_fixed_point {d : ℕ} (hd : 2≤d)
    {c b : ℂ} (hc : c∈multibrotSet d) (hb : b≠0)
    (hfix : criticalIter d c b=b) {A : ℝ} (hA : A∈landingAngles d hd c b)
    (hAP : (phaseAngle A)^d=phaseAngle A) : IsConnected (filledJuliaSet d c\{b}) :=
  beta_noncut_of_schottky hd schottky_disk_bound hc hb hfix hA hAP

/-- The fixed point and nonzero conditions follow from actual landing
of a fixed phase, rather than being assumed separately. -/
theorem actual_beta_noncut {d : ℕ} (hd : 2≤d) {c b : ℂ}
    (hc : c∈multibrotSet d) {A : ℝ} (hA : A∈landingAngles d hd c b)
    (hAP : (phaseAngle A)^d=phaseAngle A) : IsConnected (filledJuliaSet d c\{b}) := by
  have hL := image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle A) 1 hA
  rw [pow_one,hAP] at hL
  have hfix : criticalIter d c b=b := tendsto_nhds_unique hL hA
  have hb : b≠0 := by
    intro he
    have hfix' : PeriodicPointOfPeriod d c b 1 := ⟨one_pos,hfix⟩
    have hμ : ‖cycleMultiplier d c b 1‖<1 := by
      rw [cycleMultiplier_one,he,zero_pow (by omega),mul_zero,norm_zero]
      norm_num
    have hInt := attracting_point_interior_filled hd hfix' hμ
    have hJ := landing_mem_boundary hd (globalChart d hd) hc (norm_phaseAngle A) hA
    exact hJ.2 hInt
  exact actual_beta_noncut_of_fixed_point hd hc hb hfix hA hAP

/-- The canonical angle-zero landing is a noncut point in every degree. -/
theorem actual_angle_zero_noncut {d : ℕ} (hd : 2≤d) {c b : ℂ}
    (hc : c∈multibrotSet d) (hA : (0:ℝ)∈landingAngles d hd c b) :
    IsConnected (filledJuliaSet d c\{b}) := by
  apply actual_beta_noncut hd hc hA
  simp [phaseAngle]
end GeneralMultibrot.ActualBetaNoncut
