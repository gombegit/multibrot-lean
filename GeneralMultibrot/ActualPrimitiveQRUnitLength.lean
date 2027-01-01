/- Exact local-degree end test in real physical coordinates for the
corrected return. The only distortion is normalized area; the
geometric path and its true derivative are untouched. The full
period includes the seam exactly, and the original gap support
costs e times its one-turn energy. -/
module
public import GeneralMultibrot.ActualPrimitivePeriodicQRBandArea
public import GeneralMultibrot.ActualPrimitiveTrimmedGapMetric
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.ActualPrimitivePeriodicQRMetric
open GeneralMultibrot.PrimitiveActualEndMetric GeneralMultibrot.ActualPrimitiveTrimmedGapMetric
open GeneralMultibrot.ActualPrimitivePeriodicQRBandArea
open GeneralMultibrot.ActualPrimitivePseudoQRMetricPush
namespace GeneralMultibrot.ActualPrimitiveQRUnitLength
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option Elab.async false

theorem actual_QR_unit_length {Λ:ℝ}(hΛ:0<Λ){G:ℂ→ℂ}
    (hGrad:∀z∈S 1,∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt G (E:ℂ→L[ℝ]ℂ) z∧QR Λ (E:ℂ→L[ℝ]ℂ))
    {C:Set ℝ}{ε:ℝ}(hε:0≤ε)(hε8:ε≤1/8){ρ:ℂ→ℝ≥0∞}
    (hPoint:∀z∈S 1,(Complex.re ⁻¹' ((fun x:ℝ=>-x)⁻¹'{x|infDist x C≤1})).indicator (fun _=>ENNReal.ofReal ((1-2*ε)⁻¹)) z≤ρ (G z)*realScale Λ G z)
    {s t:ℝ}{x y x' y':ℝ→ℝ}{γ v:ℝ→ℂ}(hst:s<t)
    (hx:∀u∈Icc s t,HasDerivAt x (x' u) u)(hy:∀u∈Icc s t,HasDerivAt y (y' u) u)
    (hxc:ContinuousOn x' (Icc s t))(hyc:ContinuousOn y' (Icc s t))
    (hStrip:∀u∈Icc s t,y u∈Ioo 0 1)(hLo:y s≤ε)(hHi:1-ε≤y t)(hFar:infDist (x t) C≤ε)
    (hEq:∀u∈Icc s t,γ u=G (((-(x u):ℝ):ℂ)+(y u:ℂ)*I))
    (hV:∀u∈Icc s t,HasDerivAt γ (v u) u):1≤∫⁻u in Ioc s t,ρ (γ u)*‖v u‖ₑ:=by
  let H:Set ℝ:={x|infDist x C≤1}
  let l:ℝ:=(1-2*ε)⁻¹
  have hl:0≤l:=inv_nonneg.2 (by linarith)
  let D:Set ℂ:=Complex.re ⁻¹' ((fun x:ℝ=>-x)⁻¹'H)
  let r:ℂ→ℝ≥0∞:=D.indicator (fun _=>ENNReal.ofReal l)
  let z:ℝ→ℂ:=fun u=>((-(x u):ℝ):ℂ)+(y u:ℂ)*I
  let z':ℝ→ℂ:=fun u=>((-(x' u):ℝ):ℂ)+(y' u:ℂ)*I
  have hZS(u:ℝ)(hu:u∈Icc s t):z u∈S 1:=by simpa[z,S] using hStrip u hu
  have hZD(u:ℝ)(hu:u∈Icc s t):HasDerivAt z (z' u) u:=
    ((hx u hu).neg.ofReal_comp.add ((hy u hu).ofReal_comp.mul_const I))
  have hPointwise(u:ℝ)(hu:u∈Ioc s t∩{v|infDist (x v) C≤1}):
      ENNReal.ofReal l*ENNReal.ofReal (Real.sqrt (x' u^2+y' u^2))≤ρ (γ u)*‖v u‖ₑ:=by
    have huc:=Ioc_subset_Icc_self hu.1
    obtain ⟨E,hE,hQR⟩:=hGrad (z u) (hZS u huc)
    have hV':v u=E (z' u):=by
      have hComp:=hE.comp_hasDerivAt u (hZD u huc)
      have hWithin:HasDerivWithinAt γ (E (z' u)) (Icc s t) u:=
        hComp.hasDerivWithinAt.congr_of_mem hEq huc
      have hUnique:=uniqueDiffOn_Icc hst u huc
      exact ((hV u huc).hasDerivWithinAt.derivWithin hUnique).symm.trans (hWithin.derivWithin hUnique)
    have hDmem:z u∈D:=by change infDist (-(z u).re) C≤1;simpa[z] using hu.2
    have hR:r (z u)≤ρ (G (z u))*realScale Λ G (z u):=hPoint (z u) (hZS u huc)
    rw[show r (z u)=ENNReal.ofReal l from indicator_of_mem hDmem _,←hEq u huc] at hR
    have hVel:‖z' u‖ₑ=ENNReal.ofReal (Real.sqrt (x' u^2+y' u^2)):=by
      rw[←ofReal_norm,Complex.norm_def]
      congr 1
      simp[z',Complex.normSq_apply,pow_two]
    rw[←hVel]
    exact actual_real_QR_speed_domination hΛ hE hQR hV' hR
  have hInt:=actual_finite_end_length hst hε (by linarith:ε<1/2) hx hy hxc hyc hLo hHi hFar
  have hInv:l*(1-2*ε)=1:=inv_mul_cancel₀ (by linarith:1-2*ε≠0)
  have hOne:ENNReal.ofReal l*ENNReal.ofReal (1-2*ε)=1:=by
    rw[←ENNReal.ofReal_mul hl,hInv,ENNReal.ofReal_one]
  calc
    1=ENNReal.ofReal l*ENNReal.ofReal (1-2*ε):=hOne.symm
    _≤ENNReal.ofReal l*(∫⁻u in Ioc s t∩{v|infDist (x v) C≤1},ENNReal.ofReal (Real.sqrt (x' u^2+y' u^2))):=by gcongr
    _=(∫⁻u in Ioc s t∩{v|infDist (x v) C≤1},ENNReal.ofReal l*ENNReal.ofReal (Real.sqrt (x' u^2+y' u^2))):=by rw[lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _≤_:=by
      let D₀:=Ioc s t
      let f:=fun u=>infDist (x u) C
      have hxC:ContinuousOn x (Icc s t):=fun u hu=>(hx u hu).continuousAt.continuousWithinAt
      have hc:ContinuousOn f D₀:=(continuous_infDist_pt C).comp_continuousOn (hxC.mono Ioc_subset_Icc_self)
      have hp:Measurable (D₀.piecewise f (fun _=>0)):=hc.measurable_piecewise continuous_const.continuousOn measurableSet_Ioc
      have hJ:MeasurableSet (Ioc s t∩{u|infDist (x u) C≤1}):=by
        convert (measurableSet_Ioc.inter (hp measurableSet_Iic)) using 1
        ext u;constructor
        · rintro ⟨hu,hh⟩;exact ⟨hu,by simpa [D₀,piecewise_eq_of_mem D₀ f _ hu] using hh⟩
        · rintro ⟨hu,hh⟩;exact ⟨hu,by simpa [D₀,piecewise_eq_of_mem D₀ f _ hu] using hh⟩
      calc
        _≤∫⁻u in Ioc s t∩{v|infDist (x v) C≤1},ρ (γ u)*‖v u‖ₑ:=setLIntegral_mono' (μ:=volume) hJ hPointwise
        _≤_:=lintegral_mono_set inter_subset_left

end GeneralMultibrot.ActualPrimitiveQRUnitLength
