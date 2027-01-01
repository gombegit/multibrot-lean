/- Final actual finite-degree KL Covering law via Drach's
hyperbolic area method. A single larger universal coefficient
suffices for the exact relaxed KL numerical descent. Every
physical restriction, finite fiber count, lower collar length,
and hyperbolic area estimate is consumed as the corresponding
actual theorem, not as an abstract Covering-law hypothesis.
-/
module
public import GeneralMultibrot.ActualKLRelaxedCovering
public import GeneralMultibrot.ActualDrachBandArea
public import GeneralMultibrot.ActualJordanEquilibriumArea
public import GeneralMultibrot.ActualEquilibriumMonotonicity
public import GeneralMultibrot.ActualProperIterateCriticalCountCore

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped ENNReal Real
namespace GeneralMultibrot.ActualDrachRelaxedCovering
open GeneralMultibrot
open GeneralMultibrot.ActualKLRelaxedCovering GeneralMultibrot.ActualKLConditionalBounds
open GeneralMultibrot.ActualKLRingModuli GeneralMultibrot.ActualKLFiberTelescope
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnalyticRingLevel
open GeneralMultibrot.ActualDrachCoveringNumerics GeneralMultibrot.ActualDrachBandArea
open GeneralMultibrot.ActualDrachFiniteHeightSplit
open GeneralMultibrot.ActualEquilibriumMonotonicity GeneralMultibrot.ActualJordanEquilibriumArea
open GeneralMultibrot.ActualDynamicalPunctureArea GeneralMultibrot.ActualProperIterateCriticalCountCore
open GeneralMultibrot.UnboundedCuspTheory (lam)
set_option maxHeartbeats 6000000

/-- The actual Covering law with the explicit larger universal
integer coefficient from the hyperbolic area proof. -/
theorem actual_relaxed_covering_with_L {L:ℝ}(hL:0<L)
    (hψ:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    RelaxedCoveringLaw (finalCoefficient L):=by
  intro η hη D hD
  obtain ⟨eps,hEps,hFinish⟩:=covering_numerical_finish hL hη hD
  let eps₀:=min eps (1/(2*widthConstant L*(D:ℝ)))
  have hDR:0<(D:ℝ):=by exact_mod_cast hD
  have heps₀:0<eps₀:=lt_min hEps (by positivity [widthConstant_pos hL])
  refine ⟨eps₀,heps₀,?_⟩
  intro d n c U A' A V B' B N hd hSrc hTgt hProp hProp' hPropA hFib hFib' hColl hSmall
  obtain ⟨hU,hA',hA,hAA',hA'U⟩:=hSrc
  obtain ⟨hV,hB',hB,hBB',hB'V⟩:=hTgt
  have hAA:closure A⊆U:=hAA'.trans (subset_closure.trans hA'U)
  have hBB:closure B⊆V:=hBB'.trans (subset_closure.trans hB'V)
  have hA'U₀:A'⊆U:=subset_closure.trans hA'U
  have hB'V₀:B'⊆V:=subset_closure.trans hB'V
  let S₀:=Classical.choice (actual_jordan_ring_coordinates_exists hU hA hAA)
  let T₀:=Classical.choice (actual_jordan_ring_coordinates_exists hB' hB hBB')
  let V₀:=Classical.choice (actual_jordan_ring_coordinates_exists hV hB hBB)
  let MS:=Classical.choice (marked_ring_height_exists hU.isOpen hA.isCompact_closure hAA S₀)
  let MT:=Classical.choice (marked_ring_height_exists hB'.isOpen hB.isCompact_closure hBB' T₀)
  let MV:=Classical.choice (marked_ring_height_exists hV.isOpen hB.isCompact_closure hBB V₀)
  have hμ:physicalMod U A=S₀.h:=physicalMod_eq hU hA hAA
  have hν:physicalMod V B=V₀.h:=physicalMod_eq hV hB hBB
  have hβ:physicalMod B' B=T₀.h:=physicalMod_eq hB' hB hBB'
  have hS:0<S₀.h:=S₀.chart.af.h_pos
  have hT:0<T₀.h:=T₀.chart.af.h_pos
  have hVh:0<V₀.h:=V₀.chart.af.h_pos
  rw [hμ,hβ] at hColl
  rw [hμ] at hSmall
  let D₀:=min D N
  have hD₀:D₀≤D:=min_le_left _ _
  have hD₀N:D₀≤N:=min_le_right _ _
  have hFib₀:FiberBound ((criticalIter d c)^[n]) A' B' D₀:=by
    by_cases H:D≤N
    · rw [show D₀=D from min_eq_left H]
      exact hFib.mapsTo_mono hA'U₀ hB'V₀
    · rw [show D₀=N from min_eq_right (le_of_not_ge H)]
      exact hFib'
  obtain ⟨Q,hQD,hQV,hQ⟩:=actual_proper_iterate_critical_values hd c hU hV hProp.1 hProp.2 hFib
  have hQ':∀z∈A',deriv ((criticalIter d c)^[n]) z=0→(criticalIter d c)^[n] z∈Q:=
    fun z hz Hd=>hQ z (hA'U₀ hz) Hd
  have hLow:=actual_drach_lower_half_area hd c hD hD₀ hU hA' hB' hAA' hA'U hBB'
    S₀ MS T₀ MT hProp'.1 hProp'.2 hPropA.1 Q hQ' hFib₀ hL hψ
    (hSmall.trans_le (min_le_right _ _))
  let E:=physicalBand MT 0 (T₀.h/2)
  have hE:IsOpen E:=physicalBand_open MT 0 (T₀.h/2)
  have hEB':E⊆B':=(physicalBand_middle MT le_rfl (by linarith) hBB').trans sdiff_subset
  have hEV:E⊆V:=hEB'.trans hB'V₀
  have hTargetE:E⊆{w:ℂ|MV.u w≤1/2}:=by
    have hKn:(closure B).Nonempty:=hB.nonempty.closure
    have hMono:=actual_marked_height_outer_mono MT MV hB'.isOpen hB'.isCompact_closure hB'V₀ hKn hBB'
    intro w hw
    have hM:T₀.h*MT.u w<T₀.h/2:=hw.2
    have hMt:MT.u w<1/2:=by
      by_contra! hn
      have HH:=mul_le_mul_of_nonneg_left hn hT.le
      linarith
    exact (hMono w).trans hMt.le
  have hTargetArea:(∫⁻w in E,ENNReal.ofReal (lam V w^2))≤ENNReal.ofReal (areaConstant L/V₀.h):=
    (lintegral_mono_set hTargetE).trans (actual_jordan_equilibrium_area_with_L hL hψ V (closure B) hV V₀ MV)
  have hUp:=actual_dynamic_area hd c hU hV hA'.isOpen hA'U₀ hE hEV hProp.1 hProp.2 hFib
    (fun w hw=>hFib₀ w (hEB' hw))
  have hUp':(∫⁻z in A'∩((criticalIter d c)^[n])⁻¹'E,ENNReal.ofReal (lam U z^2))≤
      (D₀:ℝ≥0∞)*(ENNReal.ofReal (areaConstant L/V₀.h)+ENNReal.ofReal (2*Real.pi*(D:ℝ))):=
    hUp.trans (mul_le_mul_of_nonneg_left (add_le_add_left hTargetArea _) bot_le)
  have hENN:=hLow.trans (mul_le_mul_of_nonneg_left hUp' bot_le)
  have hNon:0≤((D₀:ℝ)^2)*(areaConstant L/V₀.h+2*Real.pi*(D:ℝ)):=by positivity [areaConstant_pos hL]
  have hENN' :ENNReal.ofReal ((lengthConstant L/S₀.h)^2*(T₀.h/2))≤
      ENNReal.ofReal ((D₀:ℝ)^2*(areaConstant L/V₀.h+2*Real.pi*(D:ℝ))):=by
    rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (by positivity [lengthConstant_pos hL]),
      ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
      ENNReal.ofReal_add (by positivity [areaConstant_pos hL]) (by positivity)]
    simpa [pow_two,mul_assoc,E] using hENN
  have hR: (lengthConstant L/S₀.h)^2*(T₀.h/2)≤
      (D₀:ℝ)^2*(areaConstant L/V₀.h+2*Real.pi*(D:ℝ)):=
    (ENNReal.ofReal_le_ofReal_iff hNon).1 hENN'
  rw [hμ,hν]
  exact hFinish S₀.h V₀.h T₀.h D₀ N hS hVh hD₀ hD₀N hColl
    (hSmall.trans_le (min_le_left _ _)) hR

/-- Existence of one universal larger Covering coefficient, with
all ordinary KL dynamical inputs unchanged. This is the precise
analytic premise required by the relaxed numeric descent. -/
theorem actual_relaxed_covering_law :
    ∃A:ℕ,2≤A∧RelaxedCoveringLaw A:=by
  obtain ⟨l,hl⟩:=Real.smoothTransition.exists_forall_norm_deriv_le
  let L:=max 1 l
  have hL:0<L:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact ⟨finalCoefficient L,le_max_left _ _,actual_relaxed_covering_with_L hL
    (fun x=>(hl x).trans (le_max_right _ _))⟩

end GeneralMultibrot.ActualDrachRelaxedCovering
