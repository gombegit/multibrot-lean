/-
Private actual degree-d satellite reflection. All exterior-coordinate
normalization, parameter rays, physical cuts/wakes and diameter
equalities are for the genuine Multibrot family, not model symmetry.
-/
module
public import GeneralMultibrot.ParameterSymmetry
public import GeneralMultibrot.ActualSatelliteClosedLimb
public import GeneralMultibrot.ActualParameterBoettcher
public import GeneralMultibrot.HyperbolicComponents
public import GeneralMultibrot.Fullness
public import GeneralMultibrot.UnramifiedRaySwitch
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open scoped ComplexConjugate
open GeneralMultibrot
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation (extendLanding)
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.PrimitiveHullInversion GeneralMultibrot.ActualSatelliteClosedLimb
noncomputable section
namespace GeneralMultibrot.ActualSatelliteConjugation
set_option maxHeartbeats 1400000

theorem orbitPoint_reflect (d:ℕ)(c z:ℂ)(n:ℕ):
    orbitPoint d (conj c) (conj z) n=conj (orbitPoint d c z n) := by
  induction n with
  | zero=>simp
  | succ n ih=>rw [orbitPoint_succ,orbitPoint_succ,ih,map_add,map_pow]

theorem cycleMultiplier_reflect (d:ℕ)(c z:ℂ)(n:ℕ):
    cycleMultiplier d (conj c) (conj z) n=conj (cycleMultiplier d c z n) := by
  induction n with
  | zero=>simp
  | succ n ih=>rw [cycleMultiplier_succ,cycleMultiplier_succ,ih,orbitPoint_reflect,map_mul,map_mul,map_pow,Complex.conj_natCast]

theorem exact_period_reflect {d n:ℕ}{c z:ℂ}(h:ExactPeriodicPoint d c z n):
    ExactPeriodicPoint d (conj c) (conj z) n := by
  refine ⟨h.1,?_⟩
  rw [←h.2]
  apply minimalPeriod_eq_minimalPeriod_iff.2
  intro k
  change orbitPoint d (conj c) (conj z) k=conj z ↔ orbitPoint d c z k=z
  rw [orbitPoint_reflect]
  exact isometry_conj.injective.eq_iff

theorem center_reflect {d n:ℕ}{c:ℂ}(h:IsCenter d c n):IsCenter d (conj c) n:=by
  simpa [IsCenter] using exact_period_reflect h

theorem primitive_root_reflect {μ:ℂ}{k:ℕ}(h:IsPrimitiveRoot μ k):IsPrimitiveRoot (conj μ) k := by
  refine ⟨by rw [←map_pow,h.pow_eq_one,map_one],?_⟩
  intro l hl
  apply h.dvd_of_pow_eq_one l
  apply isometry_conj.injective
  rw [map_pow,map_one,hl]

theorem attracting_period_reflect {d p:ℕ}{c:ℂ}(h:c∈attractingPeriodLocus d p):
    conj c∈attractingPeriodLocus d p := by
  obtain ⟨z,hz,hμ⟩:=h
  exact ⟨conj z,exact_period_reflect hz,by rwa [cycleMultiplier_reflect,norm_conj]⟩

theorem attracting_period_reflect_iff {d p:ℕ}{c:ℂ}:
    conj c∈attractingPeriodLocus d p↔c∈attractingPeriodLocus d p :=
  ⟨fun h=>by simpa using attracting_period_reflect h,attracting_period_reflect⟩

theorem hyperbolic_reflect {d:ℕ}{c:ℂ}(h:c∈hyperbolicLocus d):conj c∈hyperbolicLocus d := by
  obtain ⟨p,z,hper,hμ⟩:=h
  exact ⟨p,conj z,⟨hper.1,by rw [orbitPoint_reflect,hper.2]⟩,by rwa [cycleMultiplier_reflect,norm_conj]⟩

theorem hyperbolic_reflect_iff {d:ℕ}{c:ℂ}:conj c∈hyperbolicLocus d↔c∈hyperbolicLocus d :=
  ⟨fun h=>by simpa using hyperbolic_reflect h,hyperbolic_reflect⟩

theorem attracting_multiplier_reflect {d p:ℕ}(hd:2≤d){c:ℂ}(h:c∈attractingPeriodLocus d p):
    attractingMultiplier d p (conj c)=conj (attractingMultiplier d p c) := by
  obtain ⟨z,hz,hμ⟩:=h
  rw [attractingMultiplier_eq_of_exact_attracting hd hz hμ,
    attractingMultiplier_eq_of_exact_attracting hd (exact_period_reflect hz)
      (show ‖cycleMultiplier d (conj c) (conj z) p‖<1 by rwa [cycleMultiplier_reflect,norm_conj]),
    cycleMultiplier_reflect]

theorem greenPotential_reflect (d:ℕ)(c z:ℂ):
    greenPotential d (conj c) (conj z)=greenPotential d c z := by
  have he:greenApprox d (conj c) (conj z)=greenApprox d c z:=by
    funext j
    unfold greenApprox logPlus
    rw [show (criticalIter d (conj c))^[j] (conj z)=conj ((criticalIter d c)^[j] z) from orbitPoint_reflect d c z j,norm_conj]
  unfold greenPotential
  rw [he]

/-- Genuine normalized external parameter coordinate commutes with
reflection throughout the actual connected complement. The two
maps have equal actual Green modulus and normalization at infinity. -/
theorem parameterPhi_reflect {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∉multibrotSet d):
    parameterPhi d hd (conj c)=conj (parameterPhi d hd c) := by
  let U:=(multibrotSet d)ᶜ
  let f:=parameterPhi d hd
  let g:ℂ→ℂ:=conj ∘ f ∘ conj
  let R:ℂ→ℂ:=fun x=>g x/f x
  have hUo:IsOpen U:=(isClosed_multibrotSet d).isOpen_compl
  have hU(x:ℂ)(hx:x∈U):conj x∈U:=fun h=>hx ((mem_multibrotSet_conj_iff hd x).1 h)
  have hf:DifferentiableOn ℂ f U:=differentiableOn_parameterPhi d hd
  have hg:DifferentiableOn ℂ g U:=by
    intro x hx
    exact ((differentiableAt_conj_conj_iff).2 ((hf _ (hU _ hx)).differentiableAt (hUo.mem_nhds (hU _ hx)))).differentiableWithinAt
  have hfne:∀x∈U,f x≠0:=fun x hx=>norm_ne_zero_iff.mp (by
    change ‖parameterPhi d hd x‖≠0
    rw [norm_parameterPhi d hd hx]
    exact (Real.exp_pos _).ne')
  have hR:DifferentiableOn ℂ R U:=hg.div hf hfne
  have hRn(x:ℂ)(hx:x∈U):‖R x‖=1:=by
    change ‖conj (f (conj x))/f x‖=1
    rw [norm_div,norm_conj,show ‖f (conj x)‖=‖f x‖ from by
      change ‖parameterPhi d hd (conj x)‖=‖parameterPhi d hd x‖
      rw [norm_parameterPhi d hd (hU _ hx),norm_parameterPhi d hd hx,
        show greenPotential d (conj x) 0=greenPotential d x 0 from by simpa using greenPotential_reflect d x 0],
      div_self (norm_ne_zero_iff.2 (hfne x hx))]
  have hMax:IsMaxOn (norm ∘ R) U c:=fun x hx=>by change ‖R x‖≤‖R c‖;rw [hRn x hx,hRn c hc]
  have hConst:=Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (multibrotSet_compl_connected hd).isPreconnected hUo hR hc hMax
  have hInf:Tendsto (conj:ℂ→ℂ) (cobounded ℂ) (cobounded ℂ):=by
    rw [←tendsto_norm_atTop_iff_cobounded]
    simpa only [norm_conj] using (tendsto_norm_cobounded_atTop (E:=ℂ))
  have hlim:=tendsto_parameterPhi_at_infty d hd
  have hglim:Tendsto (fun x:ℂ=>conj (f (conj x)/conj x)) (cobounded ℂ) (𝓝 1):=by
    simpa [Function.comp_def] using (continuous_conj.tendsto (1:ℂ)).comp (hlim.comp hInf)
  have hNlim:Tendsto (fun x:ℂ=>conj (f (conj x)/conj x)/(f x/x)) (cobounded ℂ) (𝓝 1):=by
    have hTmp:=hglim.div hlim one_ne_zero
    change Tendsto (fun x:ℂ=>conj (f (conj x)/conj x)/(f x/x)) (cobounded ℂ) (𝓝 ((1:ℂ)/1)) at hTmp
    simpa only [div_one] using hTmp
  have hExt:∀ᶠ x:ℂ in cobounded ℂ,x∈U:=by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (2:ℝ)] with x hx
    exact fun he=>not_lt_of_ge (mem_closedBall_zero_iff.1 (multibrotSet_subset_closedBall hd he)) hx
  have hRlim:Tendsto R (cobounded ℂ) (𝓝 1):=by
    apply hNlim.congr'
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (2:ℝ),hExt] with x hxn hxU
    have hx:x≠0:=norm_ne_zero_iff.1 (by linarith)
    change conj (f (conj x)/conj x)/(f x/x)=conj (f (conj x))/f x
    rw [map_div₀,conj_conj]
    field_simp [hx,hfne x hxU]
  have hRc:Tendsto R (cobounded ℂ) (𝓝 (R c)):=by
    apply tendsto_const_nhds.congr'
    exact hExt.mono fun x hx=>(hConst hx).symm
  have hcR:R c=1:=tendsto_nhds_unique hRc hRlim
  have he:g c=f c:=(div_eq_iff (hfne c hc)).1 hcR |>.trans (one_mul _)
  have hh:=congrArg conj he
  simpa [g,f,Function.comp_def] using hh

theorem exterior_inverse_reflect {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀ c,E.chart c=parameterPhi d hd c){w:ℂ}(hw:w∈E.chart.target):
    E.chart.symm (conj w)=conj (E.chart.symm w) := by
  have hw':conj w∈E.chart.target:=by rw [E.target_eq] at hw ⊢;simpa only [mem_ofPred_eq,norm_conj] using hw
  have hz:E.chart.symm w∈E.chart.source:=E.chart.map_target hw
  have hzM:E.chart.symm w∉multibrotSet d:=by rwa [E.source_eq] at hz
  have hz':conj (E.chart.symm w)∈E.chart.source:=by
    rw [E.source_eq]
    exact fun he=>hzM ((mem_multibrotSet_conj_iff hd _).1 he)
  apply E.chart.injOn (E.chart.map_target hw') hz'
  rw [E.chart.right_inv hw',hE,parameterPhi_reflect hd hzM,←hE,E.chart.right_inv hw]

theorem phaseAngle_reflect (A:ℝ):phaseAngle (-A)=conj (phaseAngle A):=by
  unfold phaseAngle
  rw [←exp_conj]
  congr 1
  apply Complex.ext <;> simp

theorem parameter_ray_reflect {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c){u:ℂ}(hu:‖u‖=1){t:ℝ}(ht:0<t):
    rayPt E (conj u) t=conj (rayPt E u t) := by
  unfold rayPt
  rw [show ((Real.exp ((d:ℝ)*t):ℝ):ℂ)*conj u=conj (((Real.exp ((d:ℝ)*t):ℝ):ℂ)*u) by rw [map_mul,conj_ofReal]]
  exact exterior_inverse_reflect hd E hE (rayPt_target hd E hu ht)

theorem parameter_periodic_landing_reflect {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c){r u:ℂ}(hu:PeriodicLanded E r u):
    PeriodicLanded E (conj r) (conj u) := by
  obtain ⟨hn,⟨m,hm,hp⟩,hL⟩:=hu
  refine ⟨by rwa [norm_conj],⟨m,hm,by rw [←map_pow,hp]⟩,?_⟩
  apply ((continuous_conj.tendsto r).comp hL).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (parameter_ray_reflect hd E hE hn ht).symm

theorem parameterStrip_reflect {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c){t A:ℝ}(ht:0<t):
    parameterStrip E (t,-A)=conj (parameterStrip E (t,A)) := by
  unfold parameterStrip
  rw [show stripExp (t,-A)=conj (stripExp (t,A)) from by
    unfold stripExp
    rw [←exp_conj]
    congr 1
    apply Complex.ext <;> simp [stripComplex]]
  exact exterior_inverse_reflect hd E hE (parameterStrip_target E ht)

theorem closed_parameter_ray_reflect {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c)(A:ℝ)(r:ℂ):
    conj '' actualClosedParameterRay E A r=actualClosedParameterRay E (-A) (conj r) := by
  have he(t:ℝ):conj (completedParameterRay E A r t)=completedParameterRay E (-A) (conj r) t:=by
    by_cases ht:0<t
    · simp [completedParameterRay,extendLanding,ht,parameterStrip_reflect hd E hE ht]
    · simp [completedParameterRay,extendLanding,ht]
  unfold actualClosedParameterRay
  rw [image_image]
  exact image_congr (fun t _=>he t)

theorem conj_component_image (S:Set ℂ)(a:ℂ):
    conj '' connectedComponentIn S a=connectedComponentIn (conj '' S) (conj a) := by
  by_cases ha:a∈S
  · have hFirst:conj '' connectedComponentIn S a⊆connectedComponentIn (conj '' S) (conj a):=
      continuous_conj.continuousOn.image_connectedComponentIn_subset ha
    have ha':conj a∈conj '' S:=mem_image_of_mem conj ha
    have hSecond:conj '' connectedComponentIn (conj '' S) (conj a)⊆connectedComponentIn (conj '' (conj '' S)) (conj (conj a)):=
      continuous_conj.continuousOn.image_connectedComponentIn_subset ha'
    have he:conj '' (conj '' S)=S:=by rw [image_image];simp
    rw [he,conj_conj] at hSecond
    exact hFirst.antisymm (fun w hw=>⟨conj w,hSecond ⟨w,hw,rfl⟩,conj_conj w⟩)
  · have hNo:conj a∉conj '' S:=by rintro ⟨w,hw,hEq⟩;exact ha (isometry_conj.injective hEq ▸ hw)
    rw [connectedComponentIn_eq_empty ha,connectedComponentIn_eq_empty hNo,image_empty]

theorem conj_compl_image (S:Set ℂ):conj '' Sᶜ=(conj '' S)ᶜ:=by
  ext z;constructor
  · rintro ⟨w,hw,rfl⟩ ⟨v,hv,he⟩
    exact hw (isometry_conj.injective he ▸ hv)
  · intro hz
    refine ⟨conj z,?_,conj_conj z⟩
    intro h
    exact hz ⟨conj z,h,conj_conj z⟩

theorem multibrot_reflect_image (d:ℕ)(hd:2≤d):conj '' multibrotSet d=multibrotSet d:=by
  ext z;constructor
  · rintro ⟨w,hw,rfl⟩;exact (mem_multibrotSet_conj_iff hd _).2 hw
  · intro hz;exact ⟨conj z,(mem_multibrotSet_conj_iff hd _).2 hz,conj_conj z⟩

theorem hyperbolic_reflect_image (d:ℕ):conj '' hyperbolicLocus d=hyperbolicLocus d:=by
  ext z;constructor
  · rintro ⟨w,hw,rfl⟩;exact hyperbolic_reflect hw
  · intro hz;exact ⟨conj z,hyperbolic_reflect hz,conj_conj z⟩

theorem hyperbolic_component_reflect (d:ℕ)(a:ℂ):
    conj '' connectedComponentIn (hyperbolicLocus d) a=connectedComponentIn (hyperbolicLocus d) (conj a):=by
  rw [conj_component_image,hyperbolic_reflect_image]

theorem hyperbolic_component_closure_reflect (d:ℕ)(a:ℂ):
    conj '' closure (connectedComponentIn (hyperbolicLocus d) a)=closure (connectedComponentIn (hyperbolicLocus d) (conj a)):=by
  have he:conj '' closure (connectedComponentIn (hyperbolicLocus d) a)=closure (conj '' connectedComponentIn (hyperbolicLocus d) a):=
    Complex.conjCLE.toHomeomorph.image_closure _
  rw [he,hyperbolic_component_reflect]

theorem actual_cut_reflect {d:ℕ}(hd:2≤d)(E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    (A B:ℝ)(r:ℂ):conj '' Cut E A B r=Cut E (-B) (-A) (conj r):=by
  unfold Cut
  rw [image_union,closed_parameter_ray_reflect hd E hE,closed_parameter_ray_reflect hd E hE,union_comm]

theorem actual_wake_reflect {d:ℕ}(hd:2≤d)(E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    (A B:ℝ)(r a:ℂ):conj '' Wake E A B r a=Wake E (-B) (-A) (conj r) (conj a):=by
  unfold Wake
  rw [conj_component_image,conj_compl_image,actual_cut_reflect hd E hE]

theorem actual_limb_reflect {d:ℕ}(hd:2≤d)(E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    (A B:ℝ)(r a:ℂ):conj '' Limb E A B r a=Limb E (-B) (-A) (conj r) (conj a):=by
  unfold Limb CutTopology.side
  rw [image_inter isometry_conj.injective,multibrot_reflect_image d hd,image_union]
  change multibrotSet d∩((conj '' Wake E A B r a)∪conj '' Cut E A B r)=_
  rw [actual_wake_reflect hd E hE,actual_cut_reflect hd E hE]
  rfl

/-- Actual named closed limb equality, with the canonical exterior
mid-angle sample on each physical side. Both ordinary and extended
diameters are unchanged, with no radius or center hypotheses. -/
theorem actual_midpoint_limb_reflect {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c)(A B:ℝ)(r:ℂ):
    let N:=Limb E A B r (parameterStrip E (1,(A+B)/2))
    let N':=Limb E (-B) (-A) (conj r) (parameterStrip E (1,(-B+(-A))/2))
    conj '' N=N' ∧ Metric.diam N'=Metric.diam N ∧ Metric.ediam N'=Metric.ediam N := by
  have hs:conj (parameterStrip E (1,(A+B)/2))=parameterStrip E (1,(-B+(-A))/2):=by
    rw [show (-B+(-A))/2=-( (A+B)/2) by ring,parameterStrip_reflect hd E hE one_pos]
  have he:=actual_limb_reflect hd E hE A B r (parameterStrip E (1,(A+B)/2))
  rw [hs] at he
  exact ⟨he,he ▸ isometry_conj.diam_image _,he ▸ isometry_conj.ediam_image _⟩

end GeneralMultibrot.ActualSatelliteConjugation
