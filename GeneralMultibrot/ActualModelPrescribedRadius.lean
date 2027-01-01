/- Actual model at a prescribed small normalized critical width q.
The real multiplier radius is chosen exactly, uniquely, with a
quadratic defect independent of the actual periodic return time. -/
module
public import GeneralMultibrot.ActualHyperbolicPhaseGeometry
public import GeneralMultibrot.SatelliteActualAttractingModel
public import GeneralMultibrot.SatelliteMultiplierRadiusQuadratic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.AttractingBasinImmediate
open GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.SatelliteTwoCoords (Hp Conf)
open GeneralMultibrot.SatelliteNormalizedHalfPlaneModel GeneralMultibrot.SatelliteNegativeMarkQuantitative
open GeneralMultibrot.SatelliteMultiplierRadiusQuadratic GeneralMultibrot.SatelliteCriticalRadiusInjective
open GeneralMultibrot.BasinCriticalRadius GeneralMultibrot.SatelliteActualAttractingModel
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1800000

lemma multiplier_radius_lower {d:ℕ}(hd:2≤d){t r:ℝ}(ht:0<t)(ht1:t<1)(hr:0<r)
    (he:r^(d-1)=criticalMultiplier d t):t≤r:=by
  have hSum:∑ j∈Finset.range d,t^(2*j)≤(d:ℝ):=by
    calc _≤∑ _j∈Finset.range d,(1:ℝ):=Finset.sum_le_sum (fun j hj=>pow_le_one₀ ht.le ht1.le)
      _=_:=by simp
  have hS:0<∑ j∈Finset.range d,t^(2*j):=BasinCriticalRadius.sum_pos (by omega) ht.le
  have hMul:t^(d-1)≤criticalMultiplier d t:=by
    unfold criticalMultiplier
    exact (le_div_iff₀ hS).2 (by nlinarith [mul_nonneg (pow_nonneg ht.le (d-1)) (sub_nonneg.mpr hSum)])
  rw [←he] at hMul
  exact le_of_pow_le_pow_left₀ (show d-1≠0 by omega) hr.le hMul

/-- At the concrete chosen radial multiplier parameter, the actual
attracting first return admits the prescribed half-plane model at
critical width q and phase ξ. -/
theorem actual_model_prescribed_radius {d:ℕ}(hd:2≤d){q:ℝ}(hq:0<q)(hq1:q<1):
    ∃ r∈Ioo (0:ℝ) 1, radius q≤r ∧
      r^(d-1)=criticalMultiplier d (radius q)∧
      q^2/(2*(d:ℝ)*((d:ℝ)-1))≤1-r ∧
      1-r≤2*(d:ℝ)*((d:ℝ)-1)^2*q^2∧
      ∀ {n:ℕ}{c:ℂ},c∈attractingPeriodLocus d n→
      ∀ A:HyperbolicMultiplierChart d n c,∀ ζ ξ:ℂ,‖ζ‖=1→ζ^(d-1)=ξ→
        let p:=A.ψ ((r:ℂ)*ζ)
        ∃ Φ:ℂ→ℂ,Conf Φ (fatouComponent d p 0)∧Φ I=0∧
          ∀ z∈Hp,(criticalIter d p)^[n] (Φ z)=Φ (normalizedReturn d ξ (radius q) z):=by
  obtain ⟨r,hr,hrEq,hrRoot,hl,hu,hUnique⟩:=actual_multiplier_radius_defect hd hq hq1
  have ht:=radius_in q hq hq1
  refine ⟨r,hr,multiplier_radius_lower hd ht.1 ht.2 hr.1 hrEq,hrEq,hl,hu,?_⟩
  intro n c hc A ζ ξ hζ hξ p
  have hξ1:‖ξ‖=1:=by rw [←hξ,norm_pow,hζ,one_pow]
  have hμ:((r:ℂ)*ζ)∈ball (0:ℂ) 1:=by
    rw [mem_ball_zero_iff,norm_mul,hζ,mul_one,Complex.norm_real,Real.norm_of_nonneg hr.1.le];exact hr.2
  obtain ⟨a,ha,hPer,hAttr,hMult,h0,hCycle,hDist,hJ⟩:=actual_hyperbolic_phase_geometry hd hc A _ hμ
  obtain ⟨v,hv,hvP,hvμ,hpI,hpPer,hpMin⟩:=actual_attracting_criticalValue_period hd hPer hAttr
  have hn:=A.center_exact.1
  let ρ:=criticalMultiplier d (radius q)
  have hρ:0<ρ:=criticalMultiplier_pos hd ht.1
  have hρ1:ρ<1:=criticalMultiplier_lt_one hd ht.1.le ht.2
  have hEq:cycleMultiplier d p v n=ξ*(ρ:ℂ):=by
    rw [hvμ,hMult,mul_pow,hξ,mul_comm]
    norm_cast
    rw [hrEq]
  have hvI:v∈interior (filledJuliaSet d p):=connectedComponentIn_subset _ _ hv
  obtain ⟨G⟩:=fatou_basin_disc hd p v hvI
  have hVG:fatouComponent d p v=fatouComponent d p p:=(connectedComponentIn_eq hv).symm
  rw [hVG] at G
  obtain ⟨t,ht0,ht1,hPhy,Φ,hΦ,hΦ0,hConj⟩:=
    actual_attracting_halfplane_model hd hn hpI hpPer hpMin hv hvP.periodic.2 hξ1 hρ hρ1 hEq G
  have hEqT:criticalMultiplier d t=ρ:=(criticalMultiplier_eq hd ht0.le ht1 hPhy).symm
  have hT:t=radius q:=critical_radius_unique hd ⟨ht0.le,ht1.le⟩ ⟨ht.1.le,ht.2.le⟩ hEqT
  exact ⟨Φ,hΦ,hΦ0,by simpa [hT] using hConj⟩

end GeneralMultibrot.ActualMotionQuasisymmetry
