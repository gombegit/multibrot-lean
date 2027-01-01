/- Actual first-neighbor branch rotation fixes the residue of the
external code, independently of the opposite characteristic endpoint. -/
module
public import GeneralMultibrot.UnboundedActualSiblingRotation
public import GeneralMultibrot.UnboundedActualPartialArmShift
public import GeneralMultibrot.ActualBasedRayTransfer
public import GeneralMultibrot.ActualMovingDepthFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualSiblingBranchResidue
open ActualLogRayDepth ActualLogRayAnalytic ActualDynamicalBoettcher ActualMovingDepthFamily
open ActualDynamicalRayOrder UnboundedActualSiblingRotation
set_option maxHeartbeats 1100000

/-- For two genuine inverse-branch ray values with actual directed
first-pullback rotation, the difference in their integer n-block code
is congruent to the actual rotation numerator modulo d. No claim about
which endpoint represents a neighboring branch is needed. -/
theorem actual_rotated_predecessor_residue {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {c ζ : ℂ} (hc : c∈multibrotSet d) (hζ : 0<ζ.re) (A B j : ℤ)
    (hRot : (criticalIter d c)^[n-1]
      (logRay d hd c ((ζ+(B:ℂ)*(2*π*I))/(d:ℂ)^n)) =
      phaseAngle ((j:ℝ)/d)*(criticalIter d c)^[n-1]
      (logRay d hd c ((ζ+(A:ℂ)*(2*π*I))/(d:ℂ)^n))) :
    (d:ℤ)∣B-A-j := by
  have hD : (d:ℂ)≠0 := by exact_mod_cast (show d≠0 by omega)
  have hDreal : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hG0 : greenPotential d c 0=0 := greenPotential_zero_of_mem hd hc
  have hdom (a : ℤ) : greenPotential d c 0<((ζ+(a:ℂ)*(2*π*I))/(d:ℂ)^n).re := by
    rw [hG0]
    rw [←Complex.ofReal_natCast,←Complex.ofReal_pow,div_ofReal_re]
    simp [Complex.add_re,Complex.mul_re,Complex.mul_im]
    positivity
  have hdom1 (a : ℤ) : greenPotential d c 0<((ζ+(a:ℂ)*(2*π*I))/(d:ℂ)).re := by
    rw [hG0,←Complex.ofReal_natCast,div_ofReal_re]
    simp [Complex.add_re,Complex.mul_re,Complex.mul_im]
    positivity
  have hPow : (d:ℂ)^n=(d:ℂ)^(n-1)*d := by rw [←pow_succ]; congr 1;omega
  have hdep (a : ℤ) : (criticalIter d c)^[n-1] (logRay d hd c ((ζ+(a:ℂ)*(2*π*I))/(d:ℂ)^n)) =
      logRay d hd c ((ζ+(a:ℂ)*(2*π*I))/(d:ℂ)) := by
    rw [logRay_iterate hd (hdom a),Nat.cast_pow]
    congr 1
    rw [hPow]
    field_simp [hD,pow_ne_zero _ hD]
  rw [hdep B,hdep A,←actual_logRay_angle_rotation hd (hdom1 A) j] at hRot
  have hdom2 : greenPotential d c 0<(((ζ+(A:ℂ)*(2*π*I))/(d:ℂ))+2*π*I*((j:ℝ)/d)).re := by
    simpa [Complex.add_re,Complex.mul_re,Complex.mul_im] using hdom1 A
  have hEq := congrArg (globalPhi d hd c) hRot
  rw [logRay_coordinate hd (hdom1 B),logRay_coordinate hd hdom2] at hEq
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hEq
  have hm' : ((ζ+(B:ℂ)*(2*π*I))/(d:ℂ)) = ((ζ+(A:ℂ)*(2*π*I))/(d:ℂ))+2*π*I*((j:ℝ)/d)+m*(2*π*I) := hm
  have hE : ((B:ℂ)-A-j)*(2*π*I)=(d:ℂ)*m*(2*π*I) := by
    push_cast at hm'
    field_simp [hD] at hm'
    linear_combination hm'
  have he := mul_right_cancel₀ (show (2*π*I:ℂ)≠0 by simp [Real.pi_ne_zero]) hE
  exact ⟨m,by exact_mod_cast he⟩

open GeneralMultibrot.UnboundedActualCenterWind (centerMarks)
open GeneralMultibrot.ActualBasedRayTransfer (local_iterate_inj_of_avoids_marks)
open GeneralMultibrot.UnboundedPunctureCharts (lift_eq)
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.UnboundedActualPartialArmShift

/-- The directed inverse-branch rotation holds on the entire actual
connected slit as soon as it is assigned at one physical interior point.
Uniqueness of local lifts is applied to the actual unicritical map. -/
theorem actual_directed_inverse_branch_rotation {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {c : ℂ} {Ω : Set ℂ} (hΩ : IsPreconnected Ω) (hNo : ∀ z∈Ω,z∉centerMarks d c)
    {g0 g1 : ℂ→ℂ} (h0 : ContinuousOn g0 Ω) (h1 : ContinuousOn g1 Ω)
    (he0 : ∀ z∈Ω,(criticalIter d c)^[n] (g0 z)=z)
    (he1 : ∀ z∈Ω,(criticalIter d c)^[n] (g1 z)=z)
    {ω z₀ : ℂ} (hω : ω^d=1) (hz₀:z₀∈Ω)
    (hAt : (criticalIter d c)^[n-1] (g1 z₀)=ω*(criticalIter d c)^[n-1] (g0 z₀)) :
    ∀ z∈Ω,(criticalIter d c)^[n-1] (g1 z)=ω*(criticalIter d c)^[n-1] (g0 z) := by
  let F := criticalIter d c
  let A := fun z=>F^[n-1] (g1 z)
  let B := fun z=>ω*F^[n-1] (g0 z)
  have hF : Continuous F := (differentiable_iterate d c 1).continuous
  have hA : ContinuousOn A Ω := (hF.iterate _).comp_continuousOn h1
  have hB : ContinuousOn B Ω := continuous_const.continuousOn.mul ((hF.iterate _).comp_continuousOn h0)
  have hStep (i : ℂ→ℂ) (hi : ∀ z∈Ω,F^[n] (i z)=z) (z : ℂ) (hz : z∈Ω) : F (F^[n-1] (i z))=z := by
    calc
      F (F^[n-1] (i z))=F^[n-1+1] (i z) := (iterate_succ_apply' F _ _).symm
      _=z := by rw [show n-1+1=n by omega];exact hi z hz
  have hFA : ∀ z∈Ω,F (A z)=z := fun z hz=>hStep g1 he1 z hz
  have hFB : ∀ z∈Ω,F (B z)=z := by
    intro z hz
    change criticalIter d c (ω*F^[n-1] (g0 z))=z
    rw [unicritical_rotate c _ hω]
    exact hStep g0 he0 z hz
  have hLoc : ∀ z∈Ω,∃ V : Set ℂ,IsOpen V ∧ A z∈V ∧ InjOn F V := by
    intro z hz
    have hh : F^[1] (A z)∉centerMarks d c := by simpa [hFA z hz] using hNo z hz
    simpa using local_iterate_inj_of_avoids_marks hd c 1 hh
  exact lift_eq hΩ hA hB hLoc (fun z hz=>(hFA z hz).trans (hFB z hz).symm) hz₀ hAt

/-- The centered physical critical Fatou chart commutes with every
d-th-root rotation. This follows from its actual conjugacy, nonzero
chart derivative at zero, and the finite root-of-unity gap. -/
theorem actual_critical_center_chart_rotation {d n : ℕ} (hd : 2≤d) {c : ℂ}
    (G : MarkedPhaseFamily d n c) {ω : ℂ} (hω : ω^d=1) :
    ∀ u∈ball (0:ℂ) 1,G.H 0 (ω*u)=ω*G.H 0 u := by
  obtain ⟨C,hC⟩ := G.chart 0 (Nat.zero_le n)
  have h0 : G.H 0 0=0 := by rw [hC];simpa using C.base
  have hD : DifferentiableOn ℂ (G.H 0) (ball 0 1) := hC.symm ▸ C.holo
  have hI : InjOn (G.H 0) (ball 0 1) := hC.symm ▸ C.bijInner.injOn
  have hDer := ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hD hI (mem_ball_self one_pos)
  have hωn : ‖ω‖=1 := Complex.norm_eq_one_of_pow_eq_one hω (by omega)
  have hω0 : ω≠0 := norm_ne_zero_iff.1 (hωn.symm ▸ one_ne_zero)
  let S := dslope (G.H 0) 0
  have hSD : DifferentiableOn ℂ S (ball 0 1) := (differentiableOn_dslope (ball_mem_nhds _ one_pos)).2 hD
  have hSC : ContinuousAt S 0 := (hSD.differentiableAt (ball_mem_nhds _ one_pos)).continuousAt
  have hS0 : S 0≠0 := by simpa [S,dslope_same] using hDer
  let Ratio := fun u : ℂ=>S (ω*u)/S u
  have hLim : Tendsto Ratio (𝓝 0) (𝓝 1) := by
    have h := (hSC.comp_of_eq (show ContinuousAt (fun u:ℂ=>ω*u) 0 by fun_prop) (by simp)).tendsto.div hSC.tendsto hS0
    have hfun : (S ∘ (fun u : ℂ=>ω*u)) / S = Ratio := by funext u; simp only [Pi.div_apply,Function.comp_apply,Ratio]
    rw [hfun,Function.comp_apply,mul_zero,div_self hS0] at h
    exact h
  obtain ⟨g,hg,hGap⟩ := actual_root_rotation_gap d hd
  have hLocal : (fun u=>G.H 0 (ω*u))=ᶠ[𝓝 (0:ℂ)] (fun u=>ω*G.H 0 u) := by
    filter_upwards [Metric.tendsto_nhds.1 hLim g hg, ball_mem_nhds (0:ℂ) one_pos] with u hRatio hu
    have hw : ω*u∈ball (0:ℂ) 1 := by rw [mem_ball_zero_iff,norm_mul,hωn,one_mul];exact mem_ball_zero_iff.1 hu
    by_cases hn : u=0
    · simp [hn,h0]
    have hwu : ω*u≠0 := mul_ne_zero hω0 hn
    have hPu : (G.H 0 (ω*u))^d=(G.H 0 u)^d := by
      -- physical unicritical polynomial has the same output after the chart rotation
      have he := (G.critical (ω*u) (ball_subset_closedBall hw)).trans
        (show G.H 1 ((ω*u)^d)=criticalIter d c (G.H 0 u) by rw [mul_pow,hω,one_mul,←G.critical u (ball_subset_closedBall hu)])
      exact add_right_cancel (show (G.H 0 (ω*u))^d+c=(G.H 0 u)^d+c from he)
    have hFormula (z : ℂ) (hz : z≠0) : G.H 0 z=z*S z := by
      dsimp [S]
      rw [dslope_of_ne _ hz,slope_def_field,h0,sub_zero,sub_zero]
      field_simp
    have hH0u : G.H 0 u≠0 := by
      intro he
      exact hn (hI hu (mem_ball_self one_pos) (he.trans h0.symm))
    have hSu : S u≠0 := by intro he; exact hH0u (by rw [hFormula u hn,he,mul_zero])
    have hPow : Ratio u^d=1 := by
      dsimp [Ratio]
      rw [div_pow,div_eq_iff (pow_ne_zero _ hSu),one_mul]
      rw [hFormula _ hwu,hFormula _ hn,mul_pow,mul_pow,mul_pow,hω,one_mul] at hPu
      exact mul_left_cancel₀ (pow_ne_zero _ hn) hPu
    have hOne : Ratio u=1 := by
      by_contra he
      rw [dist_eq_norm] at hRatio
      exact (not_lt_of_ge (hGap _ hPow he)) hRatio
    dsimp [Ratio] at hOne
    rw [div_eq_iff hSu,one_mul] at hOne
    rw [hFormula _ hwu,hFormula _ hn,hOne,mul_assoc]
  have hA : AnalyticOnNhd ℂ (fun u=>G.H 0 (ω*u)) (ball 0 1) := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    exact hD.comp (by fun_prop) (fun _ hu=>by rw [mem_ball_zero_iff,norm_mul,hωn,one_mul];exact mem_ball_zero_iff.1 hu)
  have hB : AnalyticOnNhd ℂ (fun u=>ω*G.H 0 u) (ball 0 1) := (hD.const_mul _).analyticOnNhd isOpen_ball
  exact hA.eqOn_of_preconnected_of_eventuallyEq hB (convex_ball (0:ℂ) 1).isPreconnected (mem_ball_self one_pos) hLocal

/-- Two internal inverse-branch values in the physical critical-value
phase are related by the named d-th-root rotation at the first predecessor. -/
theorem actual_center_neighbor_predecessor_rotation {d n : ℕ} (hd : 2≤d) (hn : 2≤n)
    {c : ℂ} (G : MarkedPhaseFamily d n c) {z ω : ℂ} (hz:z∈ball (0:ℂ) 1) (hω:ω^d=1) :
    (criticalIter d c)^[n-1] (G.H 1 (ω*z))=ω*(criticalIter d c)^[n-1] (G.H 1 z) := by
  have hωn : ‖ω‖=1 := Complex.norm_eq_one_of_pow_eq_one hω (by omega)
  have hw : ω*z∈ball (0:ℂ) 1 := by rw [mem_ball_zero_iff,norm_mul,hωn,one_mul];exact mem_ball_zero_iff.1 hz
  have hPow (u : ℂ) (hu:u∈ball (0:ℂ) 1) : (criticalIter d c)^[n-1] (G.H 1 u)=G.H 0 u := by
    rw [actual_partial_phase_power hd (by omega) G (j:=1) (m:=n-1) (by omega) (by omega) u (ball_subset_closedBall hu)]
    have he : 1+(n-1)=n := by omega
    rw [partialExponent,he,Nat.mod_self]
    simp
  rw [hPow _ hw,hPow _ hz]
  exact actual_critical_center_chart_rotation hd G hω _ hz

end GeneralMultibrot.UnboundedActualSiblingBranchResidue
