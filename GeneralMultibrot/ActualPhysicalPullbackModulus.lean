/- Uniform finite-degree pullback modulus lower bound for true
physical Jordan pairs, even where the target hole has several
preimage components. The single chosen source hole need only map
inside the target hole. This is a uniform-constant version of the
annular estimate needed in AKLS 2.2-2.5. -/
module
public import GeneralMultibrot.ActualCutoffColumnEnergy
public import GeneralMultibrot.ActualKLRingModuli
public import GeneralMultibrot.ActualHyperbolicCoverArea
public import GeneralMultibrot.ActualDrachPhysicalSeparator

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal Classical
namespace GeneralMultibrot.ActualPhysicalPullbackModulus
open GeneralMultibrot GeneralMultibrot.ActualKLRingModuli GeneralMultibrot.ActualKLFiberTelescope
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnalyticRingLevel
open GeneralMultibrot.ActualAnnularEquilibriumEnergy GeneralMultibrot.ActualCutoffColumnEnergy
open GeneralMultibrot.ActualHyperbolicCoverArea GeneralMultibrot.ActualDrachPhysicalSeparator
open GeneralMultibrot.CanonicalGauss
set_option maxHeartbeats 5000000

/-- Pullback of actual cutoff energy under a holomorphic map of
bounded physical fibers. Critical points are harmless because the
Jacobian density vanishes identically there. -/
theorem actual_pulled_cut_energy_upper {U V:Set ℂ}(hU:IsOpen U)
    {F:ℂ→ℂ}(hF:Differentiable ℂ F)(hM:MapsTo F U V){D:ℕ}
    (hFib:FiberBound F U V D){v:ℂ→ℝ}(hv:ContDiff ℝ 1 v):
    (∫⁻z,(pulledCutDensity U F v z)^2)≤(D:ℝ≥0∞)*(∫⁻w,ENNReal.ofReal (‖W v w‖^2)):=by
  let E:=U∩{z:ℂ|deriv F z≠0}
  have hD:Continuous (deriv F):=by
    have hA:AnalyticOnNhd ℂ F (univ:Set ℂ):=(hF.differentiableOn).analyticOnNhd isOpen_univ
    exact continuousOn_univ.1 hA.deriv.continuousOn
  have hE:IsOpen E:=hU.inter (isOpen_ne.preimage hD)
  let g:ℂ→ℝ≥0∞:=fun w=>ENNReal.ofReal (‖W v w‖^2)
  have hg:Measurable g:=(ENNReal.continuous_ofReal.comp ((continuous_W_of_one hv).norm.pow 2)).measurable
  have hFibE:∀w:ℂ,Nonempty ({z:ℂ//z∈E∧F z=w}↪Fin D):=by
    intro w
    by_cases hw:w∈V
    · obtain ⟨e⟩:=hFib w hw
      let inc:{z:ℂ//z∈E∧F z=w}↪{z:ℂ//z∈U∧F z=w}:=
        ⟨fun z=>⟨z,z.2.1.1,z.2.2⟩,fun u v he=>Subtype.ext (congrArg (fun z:{z:ℂ//z∈U∧F z=w}=>z.val) he)⟩
      exact ⟨inc.trans e⟩
    · have noPoint (z:{z:ℂ//z∈E∧F z=w}):False:=hw (z.2.2 ▸ hM z.2.1.1)
      exact ⟨⟨fun z=>(noPoint z).elim,fun z _ _=>(noPoint z).elim⟩⟩
  have hEq(z:ℂ):(pulledCutDensity U F v z)^2=
      E.indicator (fun z=>ENNReal.ofReal (‖deriv F z‖^2)*g (F z)) z:=by
    by_cases hz:z∈E
    · rw [indicator_of_mem hz,pulledCutDensity,indicator_of_mem hz.1,←ENNReal.ofReal_pow (by positivity),mul_pow,
        ENNReal.ofReal_mul (sq_nonneg _),mul_comm]
    · rw [indicator_of_notMem hz]
      by_cases hU':z∈U
      · have h0:deriv F z=0:=by by_contra h;exact hz ⟨hU',h⟩
        simp [pulledCutDensity,hU',h0]
      · simp [pulledCutDensity,hU']
  simp_rw [hEq]
  rw [lintegral_indicator hE.measurableSet]
  exact actual_weighted_jacobian_upper hE hF.differentiableOn hF.continuous (fun z hz=>hz.2) D hFibE hg

/-- Genuine uniform lower modulus under a proper holomorphic
physical map, with degree bound D and a marked compact source
hole mapping into the marked target hole. -/
theorem actual_physical_pullback_mod_ge_with_L {L:ℝ}(hL:0<L)
    (hψ:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L)
    {U A V B:Set ℂ}(hU:TauCeti.IsJordanDomain U)(hA:TauCeti.IsJordanDomain A)
    (hV:TauCeti.IsJordanDomain V)(hB:TauCeti.IsJordanDomain B)
    (hAU:closure A⊆U)(hBV:closure B⊆V)
    {F:ℂ→ℂ}(hFd:Differentiable ℂ F)
    (hImg:F '' U=V)(hProp:∀K:Set ℂ,IsCompact K→K⊆V→IsCompact (U∩F⁻¹'K))
    {D:ℕ}(hFib:FiberBound F U V D)
    (hAB:MapsTo F (closure A) (closure B)):
    physicalMod V B≤(16*L^2*(D:ℝ))*physicalMod U A:=by
  let C:=Classical.choice (actual_jordan_ring_coordinates_exists hU hA hAU)
  let T:=Classical.choice (actual_jordan_ring_coordinates_exists hV hB hBV)
  let MC:=Classical.choice (marked_ring_height_exists hU.isOpen hA.isCompact_closure hAU C)
  let MT:=Classical.choice (marked_ring_height_exists hV.isOpen hB.isCompact_closure hBV T)
  let v:=smoothCut MT
  let O₀:={z:ℂ|MT.u (F z)<1/2}
  let O₁:={z:ℂ|3/4<MT.u (F z)}
  have hF:=hFd.continuous
  have hO₀:IsOpen O₀:=isOpen_lt (MT.cont.comp hF) continuous_const
  have hO₁:IsOpen O₁:=isOpen_lt continuous_const (MT.cont.comp hF)
  have hA₀:closure A⊆O₀:=by
    intro z hz
    change MT.u (F z)<1/2
    rw [MT.low _ (hAB hz)]
    norm_num
  have hFr:=actual_proper_frontier_maps hF hU hV hImg hProp
  have hU₁:frontier U⊆O₁:=by
    intro z hz
    change (3:ℝ)/4<MT.u (F z)
    rw [MT.high _ (show F z∉V from (hV.isOpen.frontier_eq ▸ hFr hz).2)]
    norm_num
  have hLow:=actual_cutoff_column_energy hU hAU C MC hFd.differentiableOn (smoothCut_contDiff MT)
    hO₀ hO₁ hA₀ hU₁ (fun z hz=>smoothCut_one MT hz.le) (fun z hz=>smoothCut_zero MT hz.le)
  have hUp:=actual_pulled_cut_energy_upper hU.isOpen hFd
    (show MapsTo F U V from fun z hz=>hImg ▸ mem_image_of_mem _ hz) hFib (smoothCut_contDiff MT)
  have hCut:=actual_annular_cut_energy MT hL.le hψ
  have hENN:=hLow.trans (hUp.trans (mul_le_mul_of_nonneg_left hCut bot_le))
  have hC:0<C.h:=C.chart.af.h_pos
  have hT:0<T.h:=T.chart.af.h_pos
  have hR: (C.h)⁻¹≤(D:ℝ)*(16*L^2/T.h):=by
    have H:ENNReal.ofReal (C.h⁻¹)≤ENNReal.ofReal ((D:ℝ)*(16*L^2/T.h)):=by
      rw [ENNReal.ofReal_inv_of_pos hC,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
      exact hENN
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 H
  rw [physicalMod_eq hV hB hBV,physicalMod_eq hU hA hAU]
  change T.h≤(16*L^2*(D:ℝ))*C.h
  have hM:=mul_le_mul_of_nonneg_right hR hC.le
  rw [inv_mul_cancel₀ hC.ne'] at hM
  have hM':=mul_le_mul_of_nonneg_right hM hT.le
  calc
    _=1*T.h:=by ring
    _≤_:=hM'
    _=_:=by field_simp [hT.ne'] <;> ring

/-- Uniform inner-hole monotonicity relaxation, obtained by the
identity instance of the true physical pullback comparison. -/
theorem actual_physical_inner_mono_relaxed {L:ℝ}(hL:0<L)
    (hψ:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L)
    {U A B:Set ℂ}(hU:TauCeti.IsJordanDomain U)(hA:TauCeti.IsJordanDomain A)
    (hB:TauCeti.IsJordanDomain B)(hAU:closure A⊆U)(hBU:closure B⊆U)
    (hAB:closure A⊆closure B):
    physicalMod U B≤(16*L^2)*physicalMod U A:=by
  have hId:Differentiable ℂ (id:ℂ→ℂ):=differentiable_id
  have hProp:∀K:Set ℂ,IsCompact K→K⊆U→IsCompact (U∩id⁻¹'K):=by
    intro K hK hKU
    simpa only [preimage_id,inter_eq_right.mpr hKU] using hK
  have hFib:FiberBound (id:ℂ→ℂ) U U 1:=by
    intro w hw
    exact ⟨⟨fun _=>⟨0,by decide⟩,fun z z' he=>Subtype.ext (z.2.2.trans z'.2.2.symm)⟩⟩
  have H:=actual_physical_pullback_mod_ge_with_L hL hψ hU hA hU hB hAU hBU hId
    (image_id U) hProp hFib hAB
  simpa using H

end GeneralMultibrot.ActualPhysicalPullbackModulus
