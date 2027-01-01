/- Genuine finite trimmed peripheral crossing metric. Instead of
assuming actual segment endpoints on ideal lines, use their finite
heights and real distance to the selected complement. The last-exit
argument works on the actual interval, preserving the same physical
periodic annular density. A tiny uniform cutoff (chosen after the
finite true contour family) spends at most one unit of extra area
when rescaling length to one. -/
module
public import GeneralMultibrot.CanonicalActualGapMetric
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Real
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveActualEndMetric
open GeneralMultibrot.CanonicalActualGapMetric GeneralMultibrot.CanonicalPeriodicGapArea
namespace GeneralMultibrot.ActualPrimitiveTrimmedGapMetric
set_option maxHeartbeats 2500000

/-- Actual finite trimmed strip path length. The terminal position
need only be within epsilon of the true omitted interval complement;
this is essential for positive physical contour cuts. -/
theorem actual_finite_end_length {C:Set ℝ}{s t ε:ℝ}{x y x' y':ℝ→ℝ}
    (hst:s<t)(hε:0≤ε)(hε':ε<1/2)
    (hx:∀u∈Icc s t,HasDerivAt x (x' u) u)(hy:∀u∈Icc s t,HasDerivAt y (y' u) u)
    (hxc:ContinuousOn x' (Icc s t))(hyc:ContinuousOn y' (Icc s t))
    (h0:y s≤ε)(h1:1-ε≤y t)(h2:infDist (x t) C≤ε):
    ENNReal.ofReal (1-2*ε)≤∫⁻u in Ioc s t∩{v|infDist (x v) C≤1},
      ENNReal.ofReal (Real.sqrt (x' u^2+y' u^2)):=by
  let I:=∫⁻u in Ioc s t∩{v|infDist (x v) C≤1},ENNReal.ofReal (Real.sqrt (x' u^2+y' u^2))
  have hvx(u:ℝ):|x' u|≤Real.sqrt (x' u^2+y' u^2):=Real.abs_le_sqrt (by nlinarith [sq_nonneg (y' u)])
  have hvy(u:ℝ):|y' u|≤Real.sqrt (x' u^2+y' u^2):=Real.abs_le_sqrt (by nlinarith [sq_nonneg (x' u)])
  by_cases hall:∀u∈Icc s t,infDist (x u) C≤1
  · calc ENNReal.ofReal (1-2*ε)≤ENNReal.ofReal |y t-y s|:=ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (y t-y s)])
      _≤∫⁻u in Ioc s t,ENNReal.ofReal (Real.sqrt (x' u^2+y' u^2)):=ofReal_sub_le_lintegral hst.le hy hyc hvy
      _≤I:=lintegral_mono_set (fun u hu=>⟨hu,hall u (Ioc_subset_Icc_self hu)⟩)
  · push_neg at hall
    obtain ⟨u₀,hu₀,hu₀'⟩:=hall
    let E: Set ℝ:={u∈Icc s t|1≤ infDist (x u) C}
    have hxC:ContinuousOn x (Icc s t):=fun u hu=>(hx u hu).continuousAt.continuousWithinAt
    have hc:ContinuousOn (fun u=>infDist (x u) C) (Icc s t):=(continuous_infDist_pt C).comp_continuousOn hxC
    have hEc:IsCompact E:=by
      have he:E=Icc s t∩(fun u=>infDist (x u) C) ⁻¹' Ici 1:=rfl
      rw [he]
      exact isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    obtain ⟨u,hu,hMax⟩:=hEc.exists_isGreatest ⟨u₀,hu₀,hu₀'.le⟩
    have hDiff:1-ε≤|x t-x u|:=by
      have hh:=infDist_le_infDist_add_dist (s:=C) (x:=x u) (y:=x t)
      rw [dist_comm,Real.dist_eq] at hh
      linarith [hu.2]
    have hSub:Icc u t⊆Icc s t:=fun v hv=>⟨hu.1.1.trans hv.1,hv.2⟩
    calc ENNReal.ofReal (1-2*ε)≤ENNReal.ofReal |x t-x u|:=ENNReal.ofReal_le_ofReal (by linarith)
      _≤∫⁻v in Ioc u t,ENNReal.ofReal (Real.sqrt (x' v^2+y' v^2)):=ofReal_sub_le_lintegral hu.1.2
        (fun v hv=>hx v (hSub hv)) (hxc.mono hSub) hvx
      _≤I:=lintegral_mono_set (fun v hv=>by
        have hv':v∈Ioc s t:=⟨hu.1.1.trans_lt hv.1,hv.2⟩
        refine ⟨hv',?_⟩
        change infDist (x v) C≤1
        by_contra! hn
        exact (not_le_of_gt hv.1) (hMax ⟨Ioc_subset_Icc_self hv',hn.le⟩))

/-- The SAME physical periodic annulus metric works for the actual
finite path, with the true exponential derivative and no hidden
change of variables at the contour endpoints. -/
theorem actual_finite_density_end_length {a:ℝ}(ha:0<a){C:Set ℝ}
    (hPer:∀x:ℝ,∀n:ℤ,infDist (x+a*(n:ℝ)) C≤1↔infDist x C≤1)
    {s t ε:ℝ}{x y x' y':ℝ→ℝ}(hst:s<t)(hε:0≤ε)(hε':ε<1/2)
    (hx:∀u∈Icc s t,HasDerivAt x (x' u) u)(hy:∀u∈Icc s t,HasDerivAt y (y' u) u)
    (hxc:ContinuousOn x' (Icc s t))(hyc:ContinuousOn y' (Icc s t))
    (hStrip:∀u∈Icc s t,y u∈Ioo 0 1)(h0:y s≤ε)(h1:1-ε≤y t)(h2:infDist (x t) C≤ε):
    ENNReal.ofReal (1-2*ε)≤∫⁻u in Ioc s t,
      density a {v|infDist v C≤1} (expA a ((y u:ℂ)+x u*I))*
        ‖(coeff a*expA a ((y u:ℂ)+x u*I))*((y' u:ℂ)+x' u*I)‖ₑ:=by
  let H: Set ℝ:={v|infDist v C≤1}
  let J:=Ioc s t∩{u|infDist (x u) C≤1}
  have hxC:ContinuousOn x (Icc s t):=fun u hu=>(hx u hu).continuousAt.continuousWithinAt
  let D:=Ioc s t
  let f:=fun u=>infDist (x u) C
  have hc:ContinuousOn f D:=(continuous_infDist_pt C).comp_continuousOn (hxC.mono Ioc_subset_Icc_self)
  have hp:Measurable (D.piecewise f (fun _=>0)):=hc.measurable_piecewise continuous_const.continuousOn measurableSet_Ioc
  have hJ:MeasurableSet J:=by
    convert (measurableSet_Ioc.inter (hp measurableSet_Iic)) using 1
    ext u;constructor
    · rintro ⟨hu,hh⟩;exact ⟨hu,by simpa [D,piecewise_eq_of_mem D f _ hu] using hh⟩
    · rintro ⟨hu,hh⟩;exact ⟨hu,by simpa [D,piecewise_eq_of_mem D f _ hu] using hh⟩
  have hPt(u:ℝ)(hu:u∈J):density a H (expA a ((y u:ℂ)+x u*I))*
        ‖(coeff a*expA a ((y u:ℂ)+x u*I))*((y' u:ℂ)+x' u*I)‖ₑ=
        ENNReal.ofReal (Real.sqrt (x' u^2+y' u^2)):=by
    have hZ:((y u:ℂ)+x u*I).re∈Ioo 0 1:=by simpa using hStrip u (Ioc_subset_Icc_self hu.1)
    have hMem:((y u:ℂ)+x u*I).im∈H:=by simpa [H] using hu.2
    rw [density_pull_velocity ha hPer hZ,if_pos hMem,←ofReal_norm]
    congr 1
    rw [Complex.norm_def]
    simp [Complex.normSq_apply,pow_two,add_comm]
  calc ENNReal.ofReal (1-2*ε)≤∫⁻u in J,ENNReal.ofReal (Real.sqrt (x' u^2+y' u^2)):=
        actual_finite_end_length hst hε hε' hx hy hxc hyc h0 h1 h2
    _ =∫⁻u in J,density a H (expA a ((y u:ℂ)+x u*I))*
        ‖(coeff a*expA a ((y u:ℂ)+x u*I))*((y' u:ℂ)+x' u*I)‖ₑ:=
        (setLIntegral_congr_fun hJ hPt).symm
    _≤_:=lintegral_mono_set inter_subset_left

/-- Chosen finite trim can be made tiny enough to spend at most ONE
extra unit of true metric area, even when the original end width is
arbitrarily large. This is not a uniform cutoff assumption. -/
theorem tiny_trim_energy_budget {L ε:ℝ}(hL:0≤L)(hε:0≤ε)(hε8:ε≤1/8)
    (hSmall:8*ε*(L+1)≤1):((1-2*ε)⁻¹)^2*L≤L+1:=by
  have hPos:0<1-2*ε:=by linarith
  have hP:0≤1-4*ε:=by linarith
  have hL' : 1≤(1+8*ε)*(1-4*ε):=by nlinarith [mul_nonneg hε (sub_nonneg.2 hε8)]
  have hProd:1≤(1+8*ε)*(1-2*ε)^2:=by
    exact hL'.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ε]) (by linarith))
  have hBound:((1-2*ε)⁻¹)^2≤1+8*ε:=by
    rw [inv_pow,inv_eq_one_div,div_le_iff₀ (sq_pos_of_pos hPos)]
    exact hProd
  calc ((1-2*ε)⁻¹)^2*L≤(1+8*ε)*L:=mul_le_mul_of_nonneg_right hBound hL
    _≤L+1:=by nlinarith

end GeneralMultibrot.ActualPrimitiveTrimmedGapMetric
