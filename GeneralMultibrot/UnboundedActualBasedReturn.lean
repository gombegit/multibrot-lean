/- Actual based inverse return at a fixed internal access of a true
center phase. The branch is derived from actual unramified preimage
covering and the original universal disk cover, including the exact
multiplier reciprocal and the d-fold arm rescaling. -/
module
public import GeneralMultibrot.UnboundedActualCenterNetLift

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedPLYLoopMetric (lift_continuous_convex)
open GeneralMultibrot.UnboundedPunctureCharts (lift_eq)
open GeneralMultibrot.BoundedUniversalCoverCore
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.CenterInternalFixedMarks
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.UnboundedActualBasedReturn
set_option maxHeartbeats 2500000

/-- Actual inverse disk lift of f^p fixing the chosen based lift of a
physical boundary fixed point. -/
theorem actual_based_inverse_return {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    {z:ℂ} (hz:z∉centerMarks d c) (hfix:orbitPoint d c z p=z)
    {P:ℂ→ℂ} (hP:Univ (centerMarks d c)ᶜ P) (hP0:P 0=z) :
    ∃ R:ℂ→ℂ,DifferentiableOn ℂ R (ball 0 1) ∧ MapsTo R (ball 0 1) (ball 0 1) ∧
      R 0=0 ∧ (∀ u∈ball (0:ℂ) 1,orbitPoint d c (P (R u)) p=P u) ∧
      deriv R 0*cycleMultiplier d c z p=1 := by
  let f:ℂ→ℂ:=(criticalIter d c)^[p]
  let X:=(centerMarks d c)ᶜ
  let Y:=(f⁻¹' centerMarks d c)ᶜ
  have hX:IsOpen X:=(centerMarks_finite hc).isClosed.isOpen_compl
  have hY:IsOpen Y:=(preMarks_finite hd hc p).isClosed.isOpen_compl
  have hAvoid:X⊆(criticalValueSet d c p)ᶜ:=by
    rintro x hx ⟨i,hi,he⟩
    exact hx ⟨i,he⟩
  have hfm:MapsTo f Y X:=fun z hz=>hz
  have hcov:IsCoveringMap hfm.restrict:=((iterate_isCoveringMapOn hd c p).mono hAvoid).isCoveringMap_restrictPreimage
  have hfd:Differentiable ℂ f:=GeneralMultibrot.LittleCycleDynamics.iterate_holo d c p
  have D:DCov Y f X:=DCov.of_cov hY hfd.differentiableOn hfm hcov
  have hYX:Y⊆X:=compl_subset_compl.mpr (by
    rintro _ ⟨i,rfl⟩
    exact ⟨p+i,by simp [orbitPoint,iterate_add_apply,f]⟩)
  have hzY:z∈Y:=by
    change orbitPoint d c z p∉centerMarks d c
    rwa [hfix]
  obtain ⟨F,hF,hFm,hFe,hF0⟩:=D.lift P hP.diff hP.maps 0 (mem_ball_self one_pos) z hzY (hfix.trans hP0.symm)
  obtain ⟨R,hR,hRm,hRe,hR0⟩:=hP.lift F hF (hFm.mono_right hYX) 0 (mem_ball_self one_pos) 0 (mem_ball_self one_pos) (hP0.trans hF0.symm)
  have he:∀ u∈ball (0:ℂ) 1,f (P (R u))=P u:=fun u hu=>by rw [hRe u hu,hFe u hu]
  have h1:HasDerivAt R (deriv R 0) 0:=(hR.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have h2:HasDerivAt P (deriv P 0) (R 0):=by rw [hR0];exact (hP.diff.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have h3:HasDerivAt f (deriv f z) (P (R 0)):=by rw [hR0,hP0];exact (hfd z).hasDerivAt
  have hD:=h3.comp 0 (h2.comp 0 h1)
  have hD':HasDerivAt P (deriv f z*(deriv P 0*deriv R 0)) 0:=hD.congr_of_eventuallyEq (by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with u hu using (he u hu).symm)
  have hder:=hD'.unique (hP.diff.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  refine ⟨R,hR,hRm,hR0,he,?_⟩
  have hPder:=hP.deriv_ne (0:ℂ) (mem_ball_self one_pos)
  have hmult:cycleMultiplier d c z p=deriv f z:=(deriv_iterate_eq_cycleMultiplier d c z p).symm
  rw [hmult]
  apply mul_left_cancel₀ hPder
  linear_combination hder

/-- Full actual based logarithmic lift with the specified vertex
basepoint at one marked internal access. -/
theorem actual_marked_access_based_lift {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {j:ℕ} (hj:j<p) {P:ℂ→ℂ}
    (hP:Univ (centerMarks d c)ᶜ P) (h0:P 0=G.H j 1):
    ∃ A:ℂ→ℂ,ContinuousOn A H ∧ (∀ y∈H,‖A y‖<1) ∧
      (∀ y∈H,P (A y)=G.H j (exp (-y))) ∧ A 0=0:=by
  obtain ⟨C,hC⟩:=G.chart j hj.le
  have hm:MapsTo (fun y=>G.H j (exp (-y))) H (centerMarks d c)ᶜ:=fun y hy=>
    actual_phase_chart_avoids_marks_except_center hd hc G hj _ (mem_closedBall_zero_iff.mpr (exp_H_ne_zero_le hy).2) (exp_ne_zero _)
  have ho:IsOpen (centerMarks d c)ᶜ:=(centerMarks_finite hc).isClosed.isOpen_compl
  have hgc:ContinuousOn (G.H j) (closedBall 0 1):=hC.symm ▸ C.cont
  obtain ⟨A,hAc,hAm,hAe,hA0⟩:=lift_continuous_convex hP ho Hconvex
    (hgc.comp (by fun_prop) fun y hy=>mem_closedBall_zero_iff.mpr (exp_H_ne_zero_le hy).2) hm
    wire_zero (by simp:‖(0:ℂ)‖<1) (by simpa using h0)
  exact ⟨A,hAc,hAm,hAe,hA0⟩

/-- Exact actual d-fold inverse-arm rescaling. At the selected old
vertex, use the corresponding fixed internal access. The equality is
on the full closed half-plane, not just a radial limit. -/
theorem actual_center_based_return {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {j:ℕ} (hj:j<p) {P:ℂ→ℂ}
    (hP:Univ (centerMarks d c)ᶜ P) (h0:P 0=G.H j 1):
    ∃ R A:ℂ→ℂ,DifferentiableOn ℂ R (ball 0 1) ∧ MapsTo R (ball 0 1) (ball 0 1) ∧ R 0=0 ∧
      deriv R 0*cycleMultiplier d c (G.H j 1) p=1 ∧ ContinuousOn A H ∧ (∀ y∈H,‖A y‖<1) ∧
      (∀ y∈H,P (A y)=G.H j (exp (-y))) ∧ A 0=0 ∧
      ∀ y∈H,R (A y)=A (y/(d:ℂ)) := by
  let z:=G.H j 1
  have hz:z∉centerMarks d c:=actual_phase_chart_avoids_marks_except_center hd hc G hj _ (by simp) one_ne_zero
  have hfix:orbitPoint d c z p=z:=by
    change (criticalIter d c)^[p] (G.H j 1)=G.H j 1
    rw [actual_marked_phase_return hc.periodic.1 G j hj _ (by simp),one_pow]
  obtain ⟨R,hRd,hRm,hR0,hRe,hder⟩:=actual_based_inverse_return hd hc hz hfix hP h0
  obtain ⟨A,hAc,hAm,hAe,hA0⟩:=actual_marked_access_based_lift hd hc G hj hP h0
  have hD:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hdiv:MapsTo (fun y:ℂ=>y/(d:ℂ)) H H:=fun y hy=>by
    change 0≤(y/(d:ℂ)).re
    rw [div_natCast_re]
    exact div_nonneg hy hD.le
  have hRA:∀ y∈H,‖R (A y)‖<1:=fun y hy=>mem_ball1.mp (hRm (mem_ball1.mpr (hAm _ hy)))
  have hqA:∀ y∈H,orbitPoint d c (P (A (y/(d:ℂ)))) p=P (A y):=by
    intro y hy
    rw [hAe _ (hdiv hy),hAe y hy]
    change (criticalIter d c)^[p] (G.H j (exp (-(y/(d:ℂ)))))=G.H j (exp (-y))
    rw [actual_marked_phase_return hc.periodic.1 G j hj _ (mem_closedBall_zero_iff.mpr (exp_H_ne_zero_le (hdiv hy)).2),←exp_nat_mul]
    congr 2
    have hdC:(d:ℂ)≠0:=by exact_mod_cast (show d≠0 by omega)
    field_simp
  let f:ℂ→ℂ:=fun w=>orbitPoint d c (P w) p
  have hf:DifferentiableOn ℂ f (ball 0 1):=(GeneralMultibrot.LittleCycleDynamics.iterate_holo d c p).differentiableOn.comp
    hP.diff (fun w hw=>mem_univ _)
  have hfe:∀ y∈H,f (R (A y))=P (A y):=fun y hy=>hRe _ (mem_ball1.mpr (hAm _ hy))
  have hlocal:∀ y∈H,∃ V,IsOpen V∧R (A y)∈V∧InjOn f V:=by
    intro y hy
    have hb: R (A y)∈ball (0:ℂ) 1:=mem_ball1.mpr (hRA _ hy)
    have hAvoid:P (A y)∉criticalValueSet d c p:=fun e=>by
      obtain ⟨i,hi,he⟩:=e
      exact hP.maps (mem_ball1.mpr (hAm _ hy)) ⟨i,he⟩
    have hneq:deriv ((criticalIter d c)^[p]) (P (R (A y)))≠0:=by
      intro h
      have he:=congrArg (fun f:ℂ→ℂ=>deriv f (P (R (A y))))
        (funext fun w=>(iteratedPolynomial_eval d c w p))
      rw [Polynomial.deriv] at he
      -- Actual polynomial critical-value characterization.
      apply hAvoid
      rw [←iterate_exact_critical_values hd c p]
      refine ⟨P (R (A y)),?_,?_⟩
      · change ((iteratedPolynomial d c p).derivative).eval (P (R (A y)))=0
        simpa [h] using he
      · change (iteratedPolynomial d c p).eval (P (R (A y)))=P (A y)
        rw [iteratedPolynomial_eval]
        exact hfe y hy
    have hd':deriv f (R (A y))≠0:=by
      have he:HasDerivAt f (deriv ((criticalIter d c)^[p]) (P (R (A y)))*deriv P (R (A y))) (R (A y)) :=
        ((GeneralMultibrot.LittleCycleDynamics.iterate_holo d c p).differentiableAt.hasDerivAt).comp _ ((hP.diff.differentiableAt (isOpen_ball.mem_nhds hb)).hasDerivAt)
      rw [he.deriv]
      exact mul_ne_zero hneq (hP.deriv_ne _ hb)
    have hs:=(hf.analyticAt (isOpen_ball.mem_nhds hb)).hasStrictDerivAt
    obtain ⟨V,hV,hVo,hbV⟩:=_root_.eventually_nhds_iff.mp (hs.hasStrictFDerivAt_equiv hd').eventually_left_inverse
    exact ⟨V,hVo,hbV,fun x hx y hy he=>by rw [←hV x hx,←hV y hy,he]⟩
  have hEq:=lift_eq Hconvex.isPreconnected (q:=f)
    (hRd.continuousOn.comp hAc (fun y hy=>mem_ball1.mpr (hAm _ hy)))
    (hAc.comp (by fun_prop) hdiv) hlocal
    (fun y hy=>by change f (R (A y))=f (A (y/(d:ℂ)));rw [hfe y hy];exact (hqA y hy).symm) wire_zero
    (by change R (A 0)=A (0/(d:ℂ));rw [hA0,hR0,zero_div,hA0])
  exact ⟨R,A,hRd,hRm,hR0,hder,hAc,hAm,hAe,hA0,hEq⟩

end GeneralMultibrot.UnboundedActualBasedReturn
