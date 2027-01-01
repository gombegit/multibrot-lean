/-
Private general-degree Multibrot AL5.3(a). Physical width of the
actual flower-nontrivial classes omitted by a selected finite ideal
interval list. Genuine normalized annular metric and W3 through the
actual peripheral covering. No finite global sheet factor, and no
local-connectivity or ordinary boundary point extension is assumed.
-/
module
public import GeneralMultibrot.CanonicalActualGapMetric
public import GeneralMultibrot.CanonicalPeripheralFarWidth
public import GeneralMultibrot.ActualSmoothSubsegmentLength

@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal
open GeneralMultibrot.CanonicalPeriodicGapArea GeneralMultibrot.CanonicalActualGapMetric
open GeneralMultibrot.PrimitiveActualEndMetric
open GeneralMultibrot.AnnularCollarCover (annularExp roundAnnulus annularExp_maps annularExp_deriv)
open GeneralMultibrot.AnnularTurnLift (AnnularStripCover)
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.RectangularTrimming (smoothCurve smoothCurveIn smooth_projection_scale actual_holomorphic_local_inj)
open GeneralMultibrot.ParametricWidth (Curve length width admissible width_le_area)
open GeneralMultibrot.PhysicalHolomorphicWidth (actual_holomorphic_overflow_width)
open GeneralMultibrot.HolomorphicImmersionArea (physicalArea)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualSmoothSubsegmentLength
noncomputable section
namespace GeneralMultibrot.CanonicalActualGapPhysicalWidth
set_option maxHeartbeats 2400000

/-- Actual smooth physical curves crossing from the lower to upper
peripheral ideal line, whose actual far real label is outside all
selected ideal intervals modulo the complete integer deck, have the
residual width bound. Both the metric and its pushforward are genuine.
The curves may wind arbitrarily many times. -/
theorem actual_physical_gap_width {κ:Type*}[Fintype κ]{lo hi:κ→ℝ}
    (hlt:∀i,lo i<hi i)(hDis:∀i j,∀n:ℤ,(i≠j∨n≠0)→Disjoint (Ioo (lo i) (hi i)) (Ioo (lo j+n) (hi j+n)))
    {h:ℝ}{Y:Set ℂ}{P:ℂ→ℂ}(A:AnnularStripCover h Y P)(Γ:Set (Curve FarI ℂ))
    (hΓ:∀γ∈Γ,∃(f:ℝ→ℂ)(fd:DifferentiableOn ℝ f FarI)(fm:MapsTo f FarI (verticalStrip h)),
      γ=smoothCurve (P∘f) (A.holo.continuousOn.comp fd.continuousOn fm)∧
      ContinuousOn (deriv f) FarI∧∃u v:ℝ,v∈Cm lo hi∧
      Tendsto f (𝓝[>] (0:ℝ)) (𝓝 ((u:ℂ)*Complex.I))∧
      Tendsto f (𝓝[<] (1:ℝ)) (𝓝 ((h:ℂ)+(v:ℂ)*Complex.I))):
    width volume Γ≤ENNReal.ofReal (1/h-(∑i,(hi i-lo i))/h+2*Fintype.card κ):=by
  classical
  obtain ⟨Q,Qd,Qm,Qne,Qp⟩:=peripheral_descended_immersion A
  let U:=roundAnnulus h
  have hU:IsOpen U:=round_annulus_open h
  have :PolishSpace U:=hU.polishSpace
  let p:U→ℂ:=fun z=>Q z
  have hp:Continuous p:=continuousOn_iff_continuous_restrict.1 Qd.continuousOn
  have hl:=actual_holomorphic_local_inj hU Qd Qne
  have Econt:Continuous annularExp:=by unfold annularExp;fun_prop
  let Γ':Set (Curve FarI U):={β|∃(f:ℝ→ℂ)(fd:DifferentiableOn ℝ f FarI)(fm:MapsTo f FarI (verticalStrip h)),
    β=smoothCurveIn (annularExp∘f) (Econt.comp_continuousOn fd.continuousOn) (fun t ht=>annularExp_maps (fm ht))∧
    ContinuousOn (deriv f) FarI∧∃u v:ℝ,v∈Cm lo hi∧
      Tendsto f (𝓝[>] (0:ℝ)) (𝓝 ((u:ℂ)*Complex.I))∧
      Tendsto f (𝓝[<] (1:ℝ)) (𝓝 ((h:ℂ)+(v:ℂ)*Complex.I))}
  refine (actual_holomorphic_overflow_width hU Qd hp hl Γ Γ' ?_).trans ?_
  · intro γ hγ
    obtain ⟨f,fd,fm,hγ',hc,u,v,hv,h0,h1⟩:=hΓ γ hγ
    let g:=annularExp∘f
    have gd:DifferentiableOn ℝ g FarI:=((show Differentiable ℂ annularExp from fun z=>(annularExp_deriv z).differentiableAt).differentiableOn.restrictScalars ℝ).comp fd (mapsTo_univ _ _)
    have gm:MapsTo g FarI U:=fun t ht=>annularExp_maps (fm ht)
    refine ⟨smoothCurveIn g gd.continuousOn gm,⟨f,fd,fm,rfl,hc,u,v,hv,h0,h1⟩,?_⟩
    rw [smooth_projection_scale hU Qd hp gd gm,hγ']
    have he:EqOn (P∘f) (Q∘g) FarI:=fun t ht=>(Qp _ (fm ht)).symm
    rw [smoothCurve_eqOn (hf:=Qd.continuousOn.comp gd.continuousOn gm) he]
    exact ⟨ContinuousMap.id _,by simp⟩
  let C:=(·/h) '' Cm lo hi
  let H:Set ℝ:={x|infDist x C≤1}
  let a:=1/h
  let ρ:U→ℝ≥0∞:=fun w=>density a H w
  have hMetric:=actual_gap_metric_energy hlt hDis A.pos
  have ha:admissible Γ' ρ:=by
    refine ⟨hMetric.1.comp measurable_subtype_coe,?_⟩
    intro β hβ
    obtain ⟨f,fd,fm,rfl,hc,u,v,hv,h0,h1⟩:=hβ
    let x:ℝ→ℝ:=fun t=>(f t).im/h
    let y:ℝ→ℝ:=fun t=>(f t).re/h
    let x':ℝ→ℝ:=fun t=>(deriv f t).im/h
    let y':ℝ→ℝ:=fun t=>(deriv f t).re/h
    have hx:∀t∈FarI,HasDerivAt x (x' t) t:=fun t ht=>(imCLM.hasFDerivAt.comp_hasDerivAt t
      (fd.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt).div_const h
    have hy:∀t∈FarI,HasDerivAt y (y' t) t:=fun t ht=>(reCLM.hasFDerivAt.comp_hasDerivAt t
      (fd.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt).div_const h
    have hxc:ContinuousOn x' FarI:=(continuous_im.comp_continuousOn hc).div_const h
    have hyc:ContinuousOn y' FarI:=(continuous_re.comp_continuousOn hc).div_const h
    have hStrip:∀t∈FarI,y t∈Ioo 0 1:=fun t ht=>⟨div_pos (fm ht).1 A.pos,(div_lt_iff₀ A.pos).2 (by simpa using (fm ht).2)⟩
    have hy0:Tendsto y (𝓝[>] 0) (𝓝 0):=by
      simpa [y,Function.comp_def] using (continuous_re.continuousAt.tendsto.comp h0).div_const h
    have hy1:Tendsto y (𝓝[<] 1) (𝓝 1):=by
      simpa [y,Function.comp_def,div_self A.pos.ne'] using (continuous_re.continuousAt.tendsto.comp h1).div_const h
    have hx1:Tendsto x (𝓝[<] 1) (𝓝 (v/h)):=by
      simpa [x,Function.comp_def] using (continuous_im.continuousAt.tendsto.comp h1).div_const h
    have hTest:=actual_gap_metric_test hlt hDis A.pos hx hy hxc hyc hStrip hy0 hy1 hv hx1
    let g:=annularExp∘f
    let w:ℝ→ℂ:=fun t=>(y t:ℂ)+(x t:ℂ)*I
    have hw:∀t,w t=f t/(h:ℂ):=by
      intro t;apply Complex.ext
      · simp [w,x,y,Complex.div_ofReal_re]
      · simp [w,x,y,Complex.div_ofReal_im]
    have hgEq:g=expA a∘w:=by
      funext t
      change annularExp (f t)=annularExp (w t/(a:ℂ))
      rw [hw];congr 1
      dsimp [a]
      push_cast
      field_simp [show (h:ℂ)≠0 from by exact_mod_cast A.pos.ne']
    have hWder:∀t∈FarI,HasDerivAt w ((y' t:ℂ)+x' t*I) t:=fun t ht=>
      (ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hy t ht)).add ((ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hx t ht)).mul_const I)
    have hGder:∀t∈FarI,deriv g t=(coeff a*expA a (w t))*((y' t:ℂ)+x' t*I):=by
      intro t ht
      rw [hgEq]
      simpa [mul_comm] using ((expA_deriv a (w t)).scomp t (hWder t ht)).deriv
    have gd:DifferentiableOn ℝ g FarI:=((show Differentiable ℂ annularExp from fun z=>(annularExp_deriv z).differentiableAt).differentiableOn.restrictScalars ℝ).comp fd (mapsTo_univ _ _)
    change 1≤length (smoothCurve g gd.continuousOn) (density a H)
    rw [actual_smooth_length_integral gd hMetric.1]
    refine hTest.trans_eq ?_
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    change density a H (expA a (w t))*‖coeff a*expA a (w t)*((y' t:ℂ)+x' t*I)‖ₑ=
      ‖deriv g t‖ₑ*density a H (g t)
    rw [hGder t ht,show g t=expA a (w t) from congrFun hgEq t]
    exact mul_comm _ _
  refine (width_le_area (ν:=physicalArea U) ha).trans ?_
  change (∫⁻z:U,(density a H z)^2 ∂volume.comap Subtype.val)≤_
  rw [lintegral_subtype_comap hU.measurableSet (fun z=>(density a H z)^2)]
  exact (setLIntegral_le_lintegral _ _).trans hMetric.2.2

end GeneralMultibrot.CanonicalActualGapPhysicalWidth
