/- SPDX-License-Identifier: Apache-2.0
Joint radius parameterization for the genuine degree-d hyperbolic
multiplier charts, and exact normalized Fatou return with a prescribed
critical radius t (uniqueness removes arbitrary radius selection). -/
module
public import GeneralMultibrot.SatelliteMultiplierRadiusQuadratic
public import GeneralMultibrot.SatelliteActualAttractingModel
public import GeneralMultibrot.SatelliteMovingNormalizedReturn

@[expose] public section
open Set Filter Topology Metric Complex Function Finset
open GeneralMultibrot.BasinCriticalRadius
open GeneralMultibrot.SatelliteCriticalRadiusInjective GeneralMultibrot.SatelliteMultiplierRadiusQuadratic
open GeneralMultibrot.SatelliteActualAttractingModel GeneralMultibrot.SatelliteNormalizedHalfPlaneModel
open GeneralMultibrot.SatelliteMovingNormalizedReturn GeneralMultibrot.SatelliteTwoCoords
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterBasinChart GeneralMultibrot.AttractingBasinImmediate
namespace GeneralMultibrot.SatellitePrescribedAttractingModel
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000

def chartRadius (d : ℕ) (s : ℝ) : ℝ :=
  (criticalMultiplier d (widthParam s)) ^ (1/((d-1:ℕ):ℝ))

lemma criticalMultiplier_one {d : ℕ} (hd : 0<d) : criticalMultiplier d 1=1 := by
  unfold criticalMultiplier
  simp
  exact hd.ne'

lemma chartRadius_zero {d : ℕ} (hd : 2≤d) : chartRadius d 0=1 := by
  simp [chartRadius,widthParam_zero,criticalMultiplier_one (show 0<d by omega)]

theorem chartRadius_nonzero {d : ℕ} (hd : 2≤d) {s : ℝ} (hs : |s|<1) (hs0 : s≠0) :
    chartRadius d s∈Ioo (0:ℝ) 1 ∧
    (chartRadius d s)^(d-1)=criticalMultiplier d (widthParam s) ∧
    s^2/(2*(d:ℝ)*((d:ℝ)-1))≤1-chartRadius d s ∧
    1-chartRadius d s≤2*(d:ℝ)*((d:ℝ)-1)^2*s^2 := by
  obtain ⟨r,hr,hPow,hRoot,hLo,hHi,_⟩:=actual_multiplier_radius_defect hd (abs_pos.mpr hs0) hs
  have hchart : chartRadius d s=r:=hRoot.symm
  rw [hchart]
  exact ⟨hr,hPow,by simpa only [sq_abs] using hLo,by simpa only [sq_abs] using hHi⟩

theorem chartRadius_continuous_closed {d : ℕ} (hd : 2≤d) :
    ContinuousOn (chartRadius d) (Icc (-1:ℝ) 1) := by
  intro s hs
  have ht : 0≤widthParam s:=by
    unfold widthParam GeneralMultibrot.SatelliteNegativeMarkQuantitative.radius
    exact div_nonneg (sub_nonneg.mpr (abs_le.mpr hs)) (by positivity)
  have hC : ContinuousAt (criticalMultiplier d) (widthParam s):=by
    unfold criticalMultiplier
    have hD : (∑ j∈range d,widthParam s^(2*j))≠0:=(sum_pos (by omega) ht).ne'
    fun_prop (disch := assumption)
  have hμ := hC.comp (widthParam_continuousAt s)
  exact (hμ.rpow_const (Or.inr (by positivity : 0≤1/((d-1:ℕ):ℝ)))).continuousWithinAt


theorem chartRadius_continuousOn {d : ℕ} (hd : 2≤d) :
    ContinuousOn (chartRadius d) (Ioo (-1:ℝ) 1) :=
  (chartRadius_continuous_closed hd).mono Ioo_subset_Icc_self

lemma chartRadius_end {d : ℕ} (hd : 2≤d) {s : ℝ} (hs : |s|=1) : chartRadius d s=0 := by
  have hT : widthParam s=0 := by simp [widthParam,GeneralMultibrot.SatelliteNegativeMarkQuantitative.radius,hs]
  have hμ : criticalMultiplier d 0=0:=by unfold criticalMultiplier;rw [zero_pow (by omega : d-1≠0),mul_zero,zero_div]
  rw [chartRadius,hT,hμ,Real.zero_rpow (one_div_ne_zero (by exact_mod_cast (show d-1≠0 by omega)))]

theorem chartRadius_closed {d : ℕ} (hd : 2≤d) {s : ℝ} (hs : s∈Icc (-1:ℝ) 1) :
    chartRadius d s∈Icc (0:ℝ) 1 := by
  rcases lt_or_eq_of_le (abs_le.mpr hs) with h|h
  · by_cases hs0:s=0
    · simp [hs0,chartRadius_zero hd]
    · exact Ioo_subset_Icc_self (chartRadius_nonzero hd h hs0).1
  · simp [chartRadius_end hd h]

/-- The actual positive or rotated attracting return can be normalized
at the independently prescribed critical radius t, whenever the true
cycle multiplier is ξμ_d(t). The constructed chart remains exactly
anchored at its own physical critical point. -/
theorem actual_attracting_model_prescribed {d p : ℕ} (hd : 2≤d) (hp : 0<p)
    {c a ξ : ℂ} {t : ℝ} (ht : 0<t) (ht' : t<1)
    (hc : c∈interior (filledJuliaSet d c))
    (hPer : (criticalIter d c)^[p] '' fatouComponent d c c=fatouComponent d c c)
    (hMin : ∀ j:ℕ,0<j→j<p→(criticalIter d c)^[j] '' fatouComponent d c c≠fatouComponent d c c)
    (ha : a∈fatouComponent d c c) (hfix : (criticalIter d c)^[p] a=a)
    (hξ : ‖ξ‖=1) (hμ : cycleMultiplier d c a p=ξ*(criticalMultiplier d t:ℂ))
    (G : BasinDisc (fatouComponent d c c) a) :
    ∃ Φ : ℂ→ℂ, Conf Φ (fatouComponent d c 0) ∧ Φ I=0 ∧
      ∀ z∈Hp,(criticalIter d c)^[p] (Φ z)=Φ (normalizedReturn d ξ t z) := by
  obtain ⟨t',ht'0,ht'1,hEq,Φ,hΦ,hΦ0,hConj⟩:=
    actual_attracting_halfplane_model hd hp hc hPer hMin ha hfix hξ (criticalMultiplier_pos hd ht)
      (criticalMultiplier_lt_one hd ht.le ht') hμ G
  have he := criticalMultiplier_eq hd ht'0.le ht'1 hEq
  have htEq := critical_radius_unique hd ⟨ht.le,ht'.le⟩ ⟨ht'0.le,ht'1.le⟩ he
  subst t'
  exact ⟨Φ,hΦ,hΦ0,hConj⟩

end
end GeneralMultibrot.SatellitePrescribedAttractingModel
