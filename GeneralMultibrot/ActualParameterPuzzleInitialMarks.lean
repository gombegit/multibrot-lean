/- Genuine base parameter-puzzle marked rays and their common fixed
landing point. Uses the exact finite parameter ray cuts to ensure
phase avoidance for every moving parameter. The unrelated parabolic
holes are removed by the verified holomorphic repelling branch
extension, so no unverified "all parameters repelling" premise. -/
module
public import GeneralMultibrot.ActualParameterPuzzlePhaseAvoidance
public import GeneralMultibrot.ActualWakeFullMarkBranch
public import GeneralMultibrot.ActualPeriodicProfileParameterAnalytic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualParameterPuzzleGeometry GeneralMultibrot.ActualParameterPuzzleNest
open GeneralMultibrot.ActualParameterPuzzlePhaseAvoidance
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ActualWakeFullMarkBranch GeneralMultibrot.ActualWakeHyperbolicSupport
open GeneralMultibrot.ActualWakeRepellingGap GeneralMultibrot.ActualPeriodicProfileParameterAnalytic
namespace GeneralMultibrot.ActualParameterPuzzleInitialMarks
set_option maxHeartbeats 1700000

theorem actual_parameter_base_fixed_marks {d q:ℕ}(hd:2≤d)(hq:0<q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x:ℂ}(ha:a∈RepellingInfinite d)(hx:ExactPeriodicPoint d a x 1)
    (hQ:actualLandedPhases d hd a x⊆eventualPhaseSet d 0 q)
    {u₀:ℂ}(hu₀:u₀∈actualLandedPhases d hd a x){R:ℝ}(hR:0<R):
    let A:=actualLandedPhases d hd a x
    let U:=parameterPiece E A (R/(d:ℝ)) a 0
    ∃Y:ℂ→ℂ,AnalyticOnNhd ℂ Y U∧Y a=x∧
      (∀c∈U,ExactPeriodicPoint d c (Y c) 1∧1<‖cycleMultiplier d c (Y c) q‖)∧
      (∀u∈A,∀c∈U,Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q)
        (𝓝[>]0) (𝓝 (Y c)))∧
      ∀u∈A,∀t:ℝ,0<t→AnalyticOnNhd ℂ
        (fun c=>actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q t) U:=by
  intro A U
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let φ:=fun p:ℂ × ℂ=>globalPhi d hd p.1 p.2
  have hR':0<R/(d:ℝ):=by positivity
  have hF:MapsTo (fun z:ℂ=>z^d) A A:=actual_fixed_portrait_forward hd ha.1 hx.periodic.2
  have hGeom:=actual_parameterPiece_geometry hd hq E hE hQ hR' ha 0
  have haU:a∈U:=hGeom.1
  have hUo:IsOpen U:=hGeom.2.1
  have hUc:IsPreconnected U:=isPreconnected_connectedComponentIn
  have hAllowed(u:ℂ)(hu:u∈A)(c:ℂ)(hc:c∈U):PhaseAllowed d φ c u:=
    actual_parameter_piece_phase_allowed hd E hE hF hc ⟨hu.1,by simpa using hu⟩
  have hPer(u:ℂ)(hu:u∈A):u^(d^q)=u:=by simpa using (hQ hu).2
  have hH(u:ℂ)(hu:u∈A):
      ∃Z:ℂ→ℂ,AnalyticOnNhd ℂ Z U∧Z a=x∧∀c∈U,ExactPeriodicPoint d c (Z c) 1∧
        1<‖cycleMultiplier d c (Z c) q‖∧Tendsto (actualPeriodicRay d χ c u q) (𝓝[>]0) (𝓝 (Z c)):=by
    have hu1:‖u‖=1:=hu.1
    have hp:=hPer u hu
    have hUT:U\parabolicReturnParameters d q⊆repellingColandingLocus d hd q u u:=by
      intro c hc
      have hD:c∈LandingDomain d φ u q:=⟨hAllowed u hu c hc.1,hc.2⟩
      obtain ⟨Z,hZ,hL⟩:=analytic_periodic_landing_actual hd E hE hu1 hq hp
      have h:=hL c hD
      exact ⟨hD,hD,Z c,h.1,h.2.1,h.2.2,h.2.2⟩
    have hLa:Tendsto (actualPeriodicRay d χ a u q) (𝓝[>]0) (𝓝 x):=by
      have he:(actualPeriodicRay d χ a u q : ℝ → ℂ)=DynamicalRays.rayPt χ a u:=by
        funext t
        unfold actualPeriodicRay
        rw [dif_pos ha.1]
      rw [he]
      exact hu.2
    exact actual_wake_full_mark_period_consistent hd E hE hu1 hq hp hUo hUc hUT haU hx hLa
  obtain ⟨Y,hY,hY0,hYspec⟩:=hH u₀ hu₀
  refine ⟨Y,hY,hY0,fun c hc=>⟨(hYspec c hc).1,(hYspec c hc).2.1⟩,?_,?_⟩
  · intro u hu c hc
    obtain ⟨Z,hZ,hZ0,hZspec⟩:=hH u hu
    have hYp(c:ℂ)(hc:c∈U):orbitPoint d c (Y c) q=Y c:=by
      change IsPeriodicPt (criticalIter d c) q (Y c)
      simpa only [one_mul] using (show IsPeriodicPt (criticalIter d c) 1 (Y c) from (hYspec c hc).1.periodic.2).mul_const q
    have hZp(c:ℂ)(hc:c∈U):orbitPoint d c (Z c) q=Z c:=by
      change IsPeriodicPt (criticalIter d c) q (Z c)
      simpa only [one_mul] using (show IsPeriodicPt (criticalIter d c) 1 (Z c) from (hZspec c hc).1.periodic.2).mul_const q
    have hYne(c:ℂ)(hc:c∈U):cycleMultiplier d c (Y c) q≠1:=by
      intro h
      have hh: 1<‖cycleMultiplier d c (Y c) q‖:=(hYspec c hc).2.1
      rw [h,norm_one] at hh
      exact lt_irrefl _ hh
    have hEq:=continuous_periodic_marks_agree hUo hUc hY.continuousOn hZ.continuousOn hYp hZp hYne
      haU (hY0.trans hZ0.symm)
    rw [hEq hc]
    exact (hZspec c hc).2.2
  · intro u hu t ht
    exact analytic_actual_periodic_profile_height hd hq hu.1 (hPer u hu) hUo (hAllowed u hu) ht

end GeneralMultibrot.ActualParameterPuzzleInitialMarks
