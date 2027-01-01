/- The verified large-prior route and actual bounded-prior area
route have the same physical MarkLog interface. Shrink both collars
to their common radius; all constants are degree-only. -/
module
public import GeneralMultibrot.UnboundedAreaFinitePriorActual
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedMovingMarkedLog
open GeneralMultibrot.UnboundedAreaFinitePriorActual
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
namespace GeneralMultibrot.UnboundedAllPriorMovingMarkLog
set_option maxHeartbeats 1100000
variable [Deg:CuspDegree]

lemma MarkLog.restrict {d p k:ℕ}{e e' C C':ℝ}{ζ:ℂ}{Ψ Z B:ℂ→ℂ}
    (h:MarkLog d p k e C ζ Ψ Z B)(he:e'≤e)(hC:C≤C'):MarkLog d p k e' C' ζ Ψ Z B:=
  have hs:ball (0:ℂ) (1+e')⊆ball 0 (1+e):=ball_subset_ball (by linarith)
  ⟨h.hol.mono hs,h.mark_hol.mono hs,fun w hw=>(h.bound w (hs hw)).trans hC,h.root,h.der,h.inactive,
    fun w hw=>h.period w (hs hw),fun w hw=>h.multiplier w (hs hw),h.pos⟩

theorem actual_uniform_all_prior_moving_mark_log
    (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ e C D:ℝ,0<e∧1≤C∧0<D∧
    ∀ p k:ℕ,2≤k→∀ cPar c:ℂ,
      cPar∈attractingPeriodLocus Deg.d p→IsCenter Deg.d c (p*k)→
      ∀(AP:HyperbolicMultiplierChart Deg.d p cPar)(AC:HyperbolicMultiplierChart Deg.d (p*k) c)
        (FP F:ℂ→ℂ),
      ContinuousOn FP (closedBall 0 1)→EqOn FP AP.ψ (ball 0 1)→
      ContinuousOn F (closedBall 0 1)→EqOn F AC.ψ (ball 0 1)→InjOn F (closedBall 0 1)→
      F 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c)→
      ∀ζ z₀:ℂ,‖ζ‖=1→IsPrimitiveRoot (ζ^(Deg.d-1)) k→F 1=FP ζ→
      ExactPeriodicPoint Deg.d (F 1) z₀ p→cycleMultiplier Deg.d (F 1) z₀ p=ζ^(Deg.d-1)→
      ∃Ψ Z B:ℂ→ℂ,AnalyticOnNhd ℂ Ψ (ball 0 (1+e))∧EqOn Ψ AC.ψ (ball 0 1)∧Ψ 1=F 1∧B 1=z₀∧
      (∀ w∈ball (0:ℂ) (1+e),‖Ψ w-AC.ψ 0‖≤D*‖deriv AC.ψ 0‖)∧
      (∀ w:ℂ,‖w‖≤1+e/2→‖deriv Ψ w‖≤(4*D/e)*‖deriv AC.ψ 0‖)∧
      (∀ w∈ball (0:ℂ) (1+e),deriv Ψ w=0→w^(Deg.d-1)=1 ∧ deriv (deriv Ψ) w≠0)∧
      MarkLog Deg.d p k e C ζ Ψ Z B:=by
  obtain ⟨eL,CL,KL,DL,heL,hCL,hKL,hDL,hLarge⟩:=actual_uniform_moving_mark_log Deg.hd E hE
  let K:=max 2 ⌈KL⌉₊
  obtain ⟨eS,CS,DS,heS,hCS,hDS,hSmall⟩:=actual_uniform_finite_prior_mark_log K (le_max_left _ _) E hE
  let e:=min eL eS
  let C:=max CL CS
  let D:=max DL DS
  have he:0<e:=lt_min heL heS
  have hC:1≤C:=hCL.trans (le_max_left _ _)
  have hD:0<D:=hDL.trans_le (le_max_left _ _)
  refine ⟨e,C,D,he,hC,hD,?_⟩
  intro p k hk cPar c hcPar hc AP AC FP F hFP hEqP hF hEq hInj hRoot ζ z₀ hζ hPrim hAttach hz hMul
  have hRestrict (e' C' D':ℝ)(he':0<e')(hD':0<D')(hEE:e≤e')(hCC:C'≤C)(hDD:D'≤D)
      (Ψ Z B:ℂ→ℂ)
      (hΨ:AnalyticOnNhd ℂ Ψ (ball 0 (1+e')))(hΨEq:EqOn Ψ AC.ψ (ball 0 1))(hΨ1:Ψ 1=F 1)(hB1:B 1=z₀)
      (hΨB:∀w∈ball (0:ℂ) (1+e'),‖Ψ w-AC.ψ 0‖≤D'*‖deriv AC.ψ 0‖)
      (hΨd:∀w:ℂ,‖w‖≤1+e'/2→‖deriv Ψ w‖≤(4*D'/e')*‖deriv AC.ψ 0‖)
      (hZeros:∀w∈ball (0:ℂ) (1+e'),deriv Ψ w=0→w^(Deg.d-1)=1 ∧ deriv (deriv Ψ) w≠0)
      (hLog:MarkLog Deg.d p k e' C' ζ Ψ Z B):
      ∃ Ψ' Z' B':ℂ→ℂ,AnalyticOnNhd ℂ Ψ' (ball 0 (1+e))∧EqOn Ψ' AC.ψ (ball 0 1)∧Ψ' 1=F 1∧B' 1=z₀∧
      (∀w∈ball (0:ℂ) (1+e),‖Ψ' w-AC.ψ 0‖≤D*‖deriv AC.ψ 0‖)∧
      (∀w:ℂ,‖w‖≤1+e/2→‖deriv Ψ' w‖≤(4*D/e)*‖deriv AC.ψ 0‖)∧
      (∀w∈ball (0:ℂ) (1+e),deriv Ψ' w=0→w^(Deg.d-1)=1∧deriv (deriv Ψ') w≠0)∧
      MarkLog Deg.d p k e C ζ Ψ' Z' B':=by
      have hs:ball (0:ℂ) (1+e)⊆ball 0 (1+e'):=ball_subset_ball (by linarith)
      refine ⟨Ψ,Z,B,hΨ.mono hs,hΨEq,hΨ1,hB1,?_,?_,fun w hw=>hZeros w (hs hw),MarkLog.restrict hLog hEE hCC⟩
      · intro w hw
        exact (hΨB w (hs hw)).trans (mul_le_mul_of_nonneg_right hDD (norm_nonneg _))
      · intro w hw
        apply (hΨd w (hw.trans (by linarith))).trans
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        calc (4*D')/e'≤(4*D')/e:=div_le_div_of_nonneg_left (by positivity) he hEE
             _≤(4*D)/e:=by gcongr
  by_cases h:KL<(k:ℝ)
  · obtain ⟨Ψ,Z,B,hΨ,hΨEq,hΨ1,hB1,hΨB,hΨd,hZero,hLog⟩:=
      hLarge p k hk h cPar c hcPar hc AP AC FP F hFP hEqP hF hEq hInj hRoot ζ z₀ hζ hPrim hAttach hz hMul
    exact hRestrict eL CL DL heL hDL (min_le_left _ _) (le_max_left _ _) (le_max_left _ _) Ψ Z B hΨ hΨEq hΨ1 hB1 hΨB hΨd hZero hLog
  · have hkK:k≤K:=by
      have h' : (k:ℝ)≤⌈KL⌉₊:=(le_of_not_gt h).trans (Nat.le_ceil _)
      exact (show k≤⌈KL⌉₊ by exact_mod_cast h').trans (le_max_right _ _)
    obtain ⟨Ψ,Z,B,hΨ,hΨEq,hΨ1,hB1,hΨB,hΨd,hZero,hLog⟩:=
      hSmall p k hk hkK cPar c hcPar hc AP AC FP F hFP hEqP hF hEq hInj hRoot ζ z₀ hζ hPrim hAttach hz hMul
    exact hRestrict eS CS DS heS hDS (min_le_right _ _) (le_max_right _ _) (le_max_right _ _) Ψ Z B hΨ hΨEq hΨ1 hB1 hΨB hΨd hZero hLog
end GeneralMultibrot.UnboundedAllPriorMovingMarkLog
