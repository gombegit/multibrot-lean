/-
A genuine compact connected filled obstacle in the unit disk
containing zero stays uniformly away from the unit circle if
the actual physical crossing width is bounded. Derived from the
real circular arcs and Tau Ceti's checked Wolff length-area lemma,
not a Teichmüller ring estimate taken as an assumption.
-/
module
public import GeneralMultibrot.ActualPhysicalCrossingSubsegment
public import GeneralMultibrot.TauCeti.MeasureTheory.Integral.Circle.LIntegral
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Crosscut.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open scoped ENNReal Real
open GeneralMultibrot.ActualSmoothSubsegmentLength
open GeneralMultibrot.ActualPhysicalCrossingSubsegment GeneralMultibrot.ActualPhysicalAnnularWidth
open GeneralMultibrot.ActualMeasuredVerticalWidth GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
namespace GeneralMultibrot.ActualPrimitiveDiskInnerCutoff
set_option maxHeartbeats 5000000

/-- The metric length of an entire genuine circular path is exactly
the intrinsic circle lower integral. The starting angle is free. -/
theorem actual_full_circle_length (e:ℂ){r:ℝ}(hr:0 < r)(α:ℝ)
    {ρ:ℂ→ℝ≥0∞}(hρ:Measurable ρ):
    let g:ℝ→ℂ:=fun s=>circleMap e r (α+s*(2*Real.pi))
    ∃gd:DifferentiableOn ℝ g Ipar,
      length (smoothCurve g gd.continuousOn) ρ=TauCeti.circleLIntegral ρ e r:=by
  let b:=2*Real.pi
  have hb:0 < b:=Real.two_pi_pos
  let τ:ℝ→ℝ:=fun s=>α+s*b
  let g:=circleMap e r∘τ
  have τd:Differentiable ℝ τ:=by dsimp [τ];fun_prop
  have gd:DifferentiableOn ℝ g Ipar:=((differentiable_circleMap e r).comp τd).differentiableOn
  change ∃gd:DifferentiableOn ℝ g Ipar,length (smoothCurve g gd.continuousOn) ρ=_
  refine ⟨gd,?_⟩
  have hτder(s:ℝ):HasDerivAt τ b s:=by
    convert (hasDerivAt_const s α).add ((hasDerivAt_id s).mul_const b) using 1
    <;> first | rfl | (funext t;simp [τ,Pi.add_apply]) | simp [τ,Pi.add_apply]
  have hG(s:ℝ):‖deriv g s‖=b*r:=by
    have he:=((hasDerivAt_circleMap e r (τ s)).scomp s (hτder s)).deriv
    rw [show deriv g s=b•(circleMap 0 r (τ s)*I) from he,norm_smul,
      Real.norm_of_nonneg hb.le,norm_mul,norm_circleMap_zero,abs_of_pos hr,norm_I,mul_one]
  rw [actual_smooth_length_integral gd hρ,TauCeti.circleLIntegral_eq_lintegral_Ioc ρ e r α]
  have hmeas:Measurable (fun t:ℝ=>ρ (circleMap e r t)):=
    hρ.comp (differentiable_circleMap e r).continuous.measurable
  have hImg:τ '' Ipar=Ioo α (α+b):=by
    have he:(fun s:ℝ=>α+s*((α+b)-α))=τ:=by funext s;dsimp [τ];ring
    rw [←he]
    exact actual_affine_interval_image (by linarith)
  have hInj:InjOn τ Ipar:=fun x _ y _ he=>mul_right_cancel₀ hb.ne' (add_left_cancel he)
  have hDer:∀s∈Ipar,HasFDerivWithinAt τ (ContinuousLinearMap.toSpanSingleton ℝ b) Ipar s:=
    fun s _=>(hτder s).hasFDerivAt.hasFDerivWithinAt
  have hChange:=lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_Ioo hDer hInj
    (fun t:ℝ=>ρ (circleMap e r t))
  rw [hImg] at hChange
  have hD: (∫⁻t in Ioc α (α+b),ρ (circleMap e r t))=
    ∫⁻s in Ipar,ENNReal.ofReal b*ρ (g s):=by
    rw [←setLIntegral_congr Ioo_ae_eq_Ioc]
    refine hChange.trans ?_
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    rw [ContinuousLinearMap.det_toSpanSingleton,abs_of_pos hb]
    rfl
  change (∫⁻s in Ipar,‖deriv g s‖ₑ*ρ (g s))=
    ENNReal.ofReal r*(∫⁻t in Ioc α (α+b),ρ (circleMap e r t))
  rw [hD,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro s hs
  change ‖deriv g s‖ₑ*ρ (g s)=ENNReal.ofReal r*(ENNReal.ofReal b*ρ (g s))
  rw [←ofReal_norm,hG,ENNReal.ofReal_mul hb.le]
  ring

/-- A genuine compact obstacle reaching across the radial interval
intersects every circular crosscut about the chosen boundary
point. An admissible physical crossing metric then has circle
length at least one for those radii. -/
theorem actual_circle_length_crossing {K:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K)
    (hKD:K⊆ball (0:ℂ) 1)(h0:(0:ℂ)∈K)
    {x:ℂ}(hx:x∈K)(hx0:x≠0)
    {r:ℝ}(hr:1-‖x‖ < r)(hr1:r < 1)
    {ρ:ℂ→ℝ≥0∞}(hAdm:admissible (physicalCross (ball (0:ℂ) 1) K) ρ):
    1≤TauCeti.circleLIntegral ρ (x/(‖x‖:ℂ)) r:=by
  let e:=x/(‖x‖:ℂ)
  have hxn:0 < ‖x‖:=norm_pos_iff.2 hx0
  have hx1:‖x‖ < 1:=mem_ball_zero_iff.1 (hKD hx)
  have hr0:0 < r:=(sub_pos.mpr hx1).trans hr
  have heNorm:‖e‖=1:=by dsimp [e];rw [norm_div,norm_real,Real.norm_of_nonneg hxn.le,div_self hxn.ne']
  have hxEq:x=(‖x‖:ℂ)*e:=by
    dsimp [e]
    have hn:(‖x‖:ℂ)≠0:=by exact_mod_cast hxn.ne'
    field_simp [hn]
  have hxe:‖x-e‖=1-‖x‖:=by
    rw [show x-e=((‖x‖:ℂ)-1)*e by rw [sub_mul,one_mul,←hxEq],norm_mul,heNorm,mul_one,
      (show ((‖x‖:ℂ)-1)=((‖x‖-1:ℝ):ℂ) by push_cast;ring),norm_real,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr hx1),neg_sub]
  have h0e:‖(0:ℂ)-e‖=1:=by rw [zero_sub,norm_neg,heNorm]
  have hRConn:IsPreconnected ((fun z:ℂ=>‖z-e‖) '' K):=
    hConn.image _ (by fun_prop)
  have hRmem:r∈(fun z:ℂ=>‖z-e‖) '' K:=
    hRConn.ordConnected.out ⟨x,hx,hxe⟩ ⟨0,h0,h0e⟩ ⟨hr.le,hr1.le⟩
  obtain ⟨y,hy,hyNorm⟩:=hRmem
  have hyS:y∈sphere e r:=by rw [mem_sphere,dist_eq_norm];exact hyNorm
  let α:=Complex.arg e
  let g:ℝ→ℂ:=fun s=>circleMap e r (α+s*(2*Real.pi))
  have hα:Complex.exp ((α:ℂ)*I)=e:=by
    have hh:=Complex.norm_mul_exp_arg_mul_I e
    rw [heNorm,Complex.ofReal_one,one_mul] at hh
    exact hh
  have hg0:g 0∉ball (0:ℂ) 1:=by
    have he0:g 0=((1+r:ℝ):ℂ)*e:=by
      dsimp [g];rw [zero_mul,add_zero,circleMap,hα,Complex.ofReal_add,Complex.ofReal_one,add_mul,one_mul]
    rw [he0,mem_ball_zero_iff,norm_mul,heNorm,mul_one,norm_real,Real.norm_of_nonneg (by positivity)]
    linarith
  obtain ⟨t,ht,htEq⟩:=TauCeti.exists_mem_Icc_circleMap_eq (ζ:=e) (ρ:=r) (α+Real.pi) hyS
  let s:ℝ:=(Real.pi+t)/(2*Real.pi)
  have hs:0≤s∧s≤1:=⟨div_nonneg (by linarith [ht.1]) Real.two_pi_pos.le,
    (div_le_one Real.two_pi_pos).2 (by linarith [ht.2])⟩
  have hgS:g s=y:=by
    dsimp [g,s]
    rw [div_mul_cancel₀ _ Real.two_pi_pos.ne']
    rw [←add_assoc]
    exact htEq
  have hs0:0 < s:=by
    refine lt_of_le_of_ne hs.1 ?_
    intro he
    exact hg0 (by rw [he,hgS];exact hKD hy)
  obtain ⟨gd,hLen⟩:=actual_full_circle_length e hr0 α hAdm.1
  obtain ⟨sd,hSegLen⟩:=actual_smooth_subsegment_overflows (g:=g) gd (p:=0) (q:=s)
    le_rfl hs0 hs.2 hAdm.1
  let k:ℝ→ℂ:=fun t=>g (0+t*(s-0))
  have hkc:Continuous k:=by dsimp [k,g,circleMap];fun_prop
  have hk0:k 0∉ball (0:ℂ) 1:=by simpa [k] using hg0
  have hk1:k 1∈K:=by simpa only [k,sub_zero,one_mul,zero_add,hgS] using hy
  obtain ⟨δ,hδ,hδLen⟩:=actual_path_contains_physical_crossing isOpen_ball hK.isClosed hKD hkc.continuousOn sd hk0 hk1 hAdm.1
  exact (hAdm.2 _ hδ).trans (hδLen.trans (hSegLen.trans_eq hLen))

/-- Actual crossing width of a connected compact continuum in
the disk controls its largest radius, via the full physical
circle length-area inequality. -/
theorem actual_disk_continuum_width_cutoff {K:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K)
    (hKD:K⊆ball (0:ℂ) 1)(h0:(0:ℂ)∈K)
    {W:ℝ}(hW:0≤W)
    (hWidth:width volume (physicalCross (ball (0:ℂ) 1) K)≤ENNReal.ofReal W):
    ∀x∈K,‖x‖≤1-Real.exp (-(2*Real.pi*(W+1)+1)):=by
  let D:=2*Real.pi*(W+1)+1
  have hD:0 < D:=by dsimp [D];positivity
  have hcut:0 < 1-Real.exp (-D):=sub_pos.mpr (Real.exp_lt_one_iff.2 (neg_lt_zero.mpr hD))
  intro x hx
  by_contra! h
  change 1-Real.exp (-D)<‖x‖ at h
  have hx0:x≠0:=fun he=>by rw [he,norm_zero] at h;linarith
  have hx1:‖x‖ < 1:=mem_ball_zero_iff.1 (hKD hx)
  let r₀:=1-‖x‖
  have hr₀:0 < r₀:=sub_pos.mpr hx1
  have hr₁:r₀ < 1:=by dsimp [r₀];linarith [hcut]
  have hExp:r₀<Real.exp (-D):=by dsimp [r₀];linarith
  have hLog:2*Real.pi*(W+1)<Real.log (1/r₀):=by
    have hlog:=Real.log_lt_log hr₀ hExp
    rw [Real.log_exp] at hlog
    rw [Real.log_div one_ne_zero hr₀.ne',Real.log_one,zero_sub]
    dsimp [D] at hlog
    linarith
  have hWidth':width volume (physicalCross (ball (0:ℂ) 1) K)<ENNReal.ofReal (W+1):=
    hWidth.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  unfold width at hWidth'
  obtain ⟨ρ,hρ⟩:=iInf_lt_iff.mp hWidth'
  have hArea:ENNReal.ofReal (2*Real.pi)*(∫⁻z,ρ.1 z^2) < ENNReal.ofReal (Real.log (1/r₀)):=by
    calc
      _≤ENNReal.ofReal (2*Real.pi)*ENNReal.ofReal (W+1):=by gcongr
      _=ENNReal.ofReal (2*Real.pi*(W+1)):=by rw [←ENNReal.ofReal_mul (show (0:ℝ)≤2*Real.pi by positivity)]
      _<_:= (ENNReal.ofReal_lt_ofReal_iff (by linarith [show (0:ℝ)≤2*Real.pi*(W+1) by positivity])).2 hLog
  have hArea':ENNReal.ofReal (2*Real.pi)*(∫⁻z,ρ.1 z^2) < (1:ℝ≥0∞)*ENNReal.ofReal (Real.log (1/r₀)):=by
    rw [one_mul];exact hArea
  obtain ⟨r,hr,hShort⟩:=TauCeti.exists_circleLIntegral_sq_lt ρ.2.1 (x/(‖x‖:ℂ)) hr₀ hr₁ hArea'
  have hLong:=actual_circle_length_crossing hK hConn hKD h0 hx hx0 hr.1 hr.2 ρ.2
  have hLong2:1≤TauCeti.circleLIntegral ρ.1 (x/(‖x‖:ℂ)) r ^ 2:=by
    simpa only [one_pow] using pow_le_pow_left' hLong 2
  exact (not_lt_of_ge hLong2) hShort

end GeneralMultibrot.ActualPrimitiveDiskInnerCutoff
