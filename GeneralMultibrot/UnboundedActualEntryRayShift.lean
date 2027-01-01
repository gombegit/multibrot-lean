/- True inverse lift between two physical based covers, and exact
transport of any periodic external ray under the actual phase shift. -/
module
public import GeneralMultibrot.ActualBasedOneRay
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualEntryRayShift
open UnboundedActualCenterWind UnboundedCuspTheory UnboundedPunctureCharts
open ActualMovingDepthFamily ActualBasedRayTransfer ActualBasedOneRay ActualAllPortraitDepth
set_option maxHeartbeats 1700000
theorem actual_two_ray_based_shift {d n p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    {P Q R:ℂ→ℂ} (hP:Univ (centerMarks d c)ᶜ P)(hQ:Univ (centerMarks d c)ᶜ Q)
    (hR:DifferentiableOn ℂ R (ball 0 1)) (hRm:MapsTo R (ball 0 1) (ball 0 1))
    (hR0:R 0=0) (hRe:∀ u∈ball (0:ℂ) 1,orbitPoint d c (P (R u)) n=Q u)
    (θ φ:ℝ) (hangle:∃ j:ℤ,(d:ℝ)^n*θ=φ+j)
    {L M:ℝ→ℂ} (hLc:Continuous L) (hL0:Tendsto L atTop (𝓝 0))
    (hMc:Continuous M)(hM0:Tendsto M atTop (𝓝 0))
    (hM:∀ t:ℝ,M t∈ball (0:ℂ) 1∧Q (M t)=dynamicalDepthPoint d hd c φ t)
    (hL:∀ t:ℝ,L t∈ball (0:ℂ) 1∧P (L t)=dynamicalDepthPoint d hd c θ t):
    ∀ t:ℝ,L (t+n)=R (M t):=by
  let f:ℂ→ℂ:=fun w=>(criticalIter d c)^[n] (P w)
  have hf:DifferentiableOn ℂ f (ball 0 1):=
    (GeneralMultibrot.LittleCycleDynamics.iterate_holo d c n).differentiableOn.comp hP.diff (fun z _=>mem_univ (P z))
  have he:∀ t:ℝ,f (R (M t))=f (L (t+n)):=by
    intro t
    change orbitPoint d c (P (R (M t))) n=orbitPoint d c (P (L (t+n))) n
    rw [hRe _ (hM t).1,(hM t).2,(hL _).2]
    have hpos:greenPotential d c 0<(d:ℝ)^(-(t+(n:ℝ))) :=by
      rw [greenPotential_zero_of_mem hd hc.mem_multibrotSet];positivity
    change dynamicalDepthPoint d hd c φ t=(criticalIter d c)^[n] (dynamicalDepthPoint d hd c θ (t+(n:ℝ)))
    rw [depthPoint_iterate hd hpos n,add_sub_cancel_right,depthPoint_angle_int hd c t φ _ hangle]
  have hFD:∀ u∈ball (0:ℂ) 1,f u∉centerMarks d c→deriv f u≠0:=by
    intro u hu hAvoid
    have h1:HasDerivAt f (deriv ((criticalIter d c)^[n]) (P u)*deriv P u) u:=
      ((GeneralMultibrot.LittleCycleDynamics.iterate_holo d c n).differentiableAt.hasDerivAt).comp u
        ((hP.diff.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt)
    rw [h1.deriv]
    refine mul_ne_zero (GeneralMultibrot.LittleCycleDynamics.iterate_deriv_ne_zero hd c n ?_) (hP.deriv_ne _ hu)
    rintro ⟨i,hi,h⟩;exact hAvoid ⟨i,h⟩
  have hloc:∀ u∈ball (0:ℂ) 1,f u∉centerMarks d c→∃ V,IsOpen V∧u∈V∧InjOn f V:=by
    intro u hu hAvoid
    have hs:=(hf.analyticAt (isOpen_ball.mem_nhds hu)).hasStrictDerivAt
    obtain ⟨V,hV,hVo,huV⟩:=_root_.eventually_nhds_iff.mp (hs.hasStrictFDerivAt_equiv (hFD u hu hAvoid)).eventually_left_inverse
    exact ⟨V,hVo,huV,fun x hx y hy h=>by rw [←hV x hx,←hV y hy,h]⟩
  have hlocal:∀ t∈(univ:Set ℝ),∃ V,IsOpen V∧R (M t)∈V∧InjOn f V:=by
    intro t ht
    apply hloc _ (hRm (hM t).1)
    change orbitPoint d c (P (R (M t))) n∉_
    rw [hRe _ (hM t).1];exact hQ.maps (hM t).1
  have hbase:f 0=Q 0:=by
    change orbitPoint d c (P 0) n=Q 0
    simpa [hR0] using hRe 0 (mem_ball_self one_pos)
  obtain ⟨V,hVo,hV,hVi⟩:=hloc 0 (mem_ball_self one_pos) (hbase ▸ hQ.maps (mem_ball_self one_pos))
  have h1:ContinuousOn (fun t=>R (M t)) (univ:Set ℝ):=
    hR.continuousOn.comp hMc.continuousOn (fun t _=>(hM t).1)
  have h2:ContinuousOn (fun t=>L (t+(n:ℝ))) (univ:Set ℝ):=by fun_prop
  have hLim:Tendsto R (𝓝 0) (𝓝 0):=by
    simpa [hR0] using (hR.continuousOn.continuousAt (ball_mem_nhds (0:ℂ) one_pos)).tendsto
  have h1lim:=hLim.comp hM0
  have h2lim:=hL0.comp (tendsto_atTop_add_const_right _ (n:ℝ) tendsto_id)
  obtain ⟨t,ht,ht'⟩:=((h1lim.eventually (hVo.mem_nhds hV)).and
    (h2lim.eventually (hVo.mem_nhds hV))).exists
  have hEq:=hVi ht ht' (he t)
  intro t
  exact (lift_eq (q:=f) isPreconnected_univ h1 h2 hlocal (fun t _=>he t)
    (mem_univ _) hEq t (mem_univ t)).symm


end GeneralMultibrot.UnboundedActualEntryRayShift
