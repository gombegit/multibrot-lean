/- The positive named sibling root is precisely T=q in the true
parameter reciprocal chart. Equality follows on a uniform physical
cap by radial analytic identity and true closed-disk continuity. -/
module
public import GeneralMultibrot.UnboundedSiblingParameterChartMatch
public import GeneralMultibrot.UnboundedSiblingChildChart
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedNearRoot.Cyc (diskRad sJ)
open ParamRays (Full coord)
open ActualDynamicalRayOrder ActualSibling19
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

theorem actual_uniform_boundary_power_match (Λ:ℝ):
    ∃ s:ℝ,0<s∧∀ (X:Full C Λ) {A F:ℂ→ℂ},AnalyticOnNhd ℂ A (ball 0 1)→
      ContinuousOn F (closedBall 0 1)→EqOn F A (ball 0 1)→
      (∀J:ℝ,0<J→(sJ J).re<Λ→X.Y.ψ (Real.exp (-1/J))=A (diskRad J))→
      ∀ ζ∈ball (1:ℂ) s,ζ∈closedBall (0:ℂ) 1→F ζ=X.Y.ψ (ζ^(Deg.d-1)):=by
  have hPowC:ContinuousAt (fun ζ:ℂ=>ζ^(Deg.d-1)) 1:=by fun_prop
  obtain ⟨s,hs,hCap⟩:=Metric.continuousAt_iff.1 hPowC (Real.exp Λ) (Real.exp_pos _)
  have hMap:MapsTo (fun ζ:ℂ=>ζ^(Deg.d-1)) (ball 1 s) (ball 1 (Real.exp Λ)):=by
    intro ζ hζ
    rw [mem_ball] at hζ ⊢
    simpa only [one_pow] using hCap hζ
  refine ⟨s,hs,?_⟩
  intro X A F hA hF hEq hRad ζ hζ hζD
  let S:=ball (1:ℂ) s∩ball 0 1
  have hS:IsOpen S:=isOpen_ball.inter isOpen_ball
  have hPre:IsPreconnected S:=((convex_ball (1:ℂ) s).inter (convex_ball (0:ℂ) 1)).isPreconnected
  have hXa:AnalyticOnNhd ℂ X.Y.ψ (ball 1 (Real.exp Λ)):=X.Y.ψ_diff.analyticOnNhd isOpen_ball
  let L:ℂ→ℂ:=fun ζ=>X.Y.ψ (ζ^(Deg.d-1))
  have hLa:AnalyticOnNhd ℂ L S:=by
    intro ζ hζ
    have ha:AnalyticAt ℂ (fun z:ℂ=>z^(Deg.d-1)) ζ:=analyticAt_id.pow _
    have hf:AnalyticAt ℂ X.Y.ψ (ζ^(Deg.d-1)):=hXa _ (hMap hζ.1)
    exact hf.comp (f:=fun z:ℂ=>z^(Deg.d-1)) (x:=ζ) ha
  obtain ⟨Jc,hJc,hReal⟩:=large_real_cap Λ
  obtain ⟨Jd,hJd⟩:=eventually_atTop.1 ((diskRad_tendsto (Deg:=Deg)).eventually (ball_mem_nhds (1:ℂ) hs))
  let J:=max Jc Jd+1
  have hJ:0<J:=by dsimp [J];linarith [le_max_left Jc Jd]
  have hJd':Jd≤J:=by dsimp [J];linarith [le_max_right Jc Jd]
  have hJc':Jc≤J:=by dsimp [J];linarith [le_max_left Jc Jd]
  have hJmem:(diskRad J:ℂ)∈S:=⟨hJd _ hJd',diskRad_mem_pos hJ⟩
  let R:ℝ→ℂ:=fun J=>(diskRad J:ℂ)
  have hRc:ContinuousAt R J:=by
    unfold R diskRad
    have hd0:((Deg.d-1:ℕ):ℝ)≠0:=by exact_mod_cast (show Deg.d-1≠0 by have:=Deg.hd;omega)
    exact Complex.continuous_ofReal.continuousAt.comp (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.div (continuousAt_const.mul continuousAt_id) (mul_ne_zero hd0 hJ.ne')))
  have hRlim:Tendsto R (𝓝[>]J) (𝓝[≠](R J)):=by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hRc.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht he
    have htJ:J<t:=ht
    have ht0:0<t:=hJ.trans htJ
    have hp:=congrArg (fun ζ:ℂ=>ζ^(Deg.d-1)) (show R t=R J from he)
    change (diskRad t:ℂ)^(Deg.d-1)=(diskRad J:ℂ)^(Deg.d-1) at hp
    rw [diskRad_pow_eq ht0,diskRad_pow_eq hJ] at hp
    have hh:=Real.exp_injective (Complex.ofReal_injective hp)
    field_simp [ht0.ne',hJ.ne'] at hh
    linarith
  have he:∀ᶠ t in 𝓝[>] J,L (R t)=A (R t):=by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0:0<t:=hJ.trans ht
    change X.Y.ψ ((diskRad t:ℂ)^(Deg.d-1))=A (diskRad t)
    rw [diskRad_pow_eq ht0]
    exact hRad t ht0 (hReal t (hJc'.trans ht.le))
  have hEqInt:EqOn L A S:=hLa.eqOn_of_preconnected_of_frequently_eq (hA.mono inter_subset_right) hPre hJmem (hRlim.frequently he.frequently)
  have hζcl:ζ∈closure S:=isOpen_ball.inter_closure ⟨hζ,by rw [closure_ball _ (by norm_num: (1:ℝ)≠0)];exact hζD⟩
  letI:NeBot (𝓝[S] ζ):=mem_closure_iff_nhdsWithin_neBot.1 hζcl
  have hcontL:ContinuousAt L ζ:=by
    have hf:ContinuousAt X.Y.ψ (ζ^(Deg.d-1)):=(hXa _ (hMap hζ)).continuousAt
    have hg:ContinuousAt (fun z:ℂ=>z^(Deg.d-1)) ζ:=by fun_prop
    exact hf.comp (f:=fun z:ℂ=>z^(Deg.d-1)) (x:=ζ) hg
  have hLlim:Tendsto L (𝓝[S] ζ) (𝓝 (L ζ)):=hcontL.tendsto.mono_left nhdsWithin_le_nhds
  have hFlim:Tendsto F (𝓝[S] ζ) (𝓝 (F ζ)):=(hF ζ hζD).mono (inter_subset_right.trans ball_subset_closedBall)
  have heq:∀ᶠ z in 𝓝[S] ζ,L z=F z:=by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hEqInt hz).trans (hEq hz.2).symm
  exact tendsto_nhds_unique hFlim (hLlim.congr' heq)

/-- Exact real root-near branch, including rotations of arbitrarily small
positive or negative signed angle (not the other co-root branches). -/
theorem actual_uniform_real_root_match (Λ:ℝ):
    ∃ b:ℝ,0<b∧∀ (X:Full C Λ) {A F:ℂ→ℂ},AnalyticOnNhd ℂ A (ball 0 1)→
      ContinuousOn F (closedBall 0 1)→EqOn F A (ball 0 1)→
      (∀J:ℝ,0<J→(sJ J).re<Λ→X.Y.ψ (Real.exp (-1/J))=A (diskRad J))→
      ∀ t:ℝ,|t|<b→F (phaseAngle (t/((Deg.d-1:ℕ):ℝ)))=X.Y.ψ (phaseAngle t):=by
  obtain ⟨s,hs,hMatch⟩:=actual_uniform_boundary_power_match (C:=C) Λ
  have hc:ContinuousAt (fun t:ℝ=>phaseAngle (t/((Deg.d-1:ℕ):ℝ))) 0:=by unfold phaseAngle;fun_prop
  obtain ⟨b,hb,hB⟩:=Metric.continuousAt_iff.1 hc s hs
  refine ⟨b,hb,?_⟩
  intro X A F hA hF hEq hRad t ht
  let ζ:=phaseAngle (t/((Deg.d-1:ℕ):ℝ))
  have hz:ζ∈ball (1:ℂ) s:=by
    have ha:dist t 0<b:=by simpa [Real.dist_eq] using ht
    have he:=hB ha
    simpa [ζ,phaseAngle,mem_ball] using he
  have hζD:ζ∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 (le_of_eq (norm_phaseAngle _))
  rw [hMatch X hA hF hEq hRad ζ hz hζD]
  congr 1
  unfold ζ
  rw [←phaseAngle_pow]
  congr 1
  have hd1:((Deg.d-1:ℕ):ℝ)≠0:=by exact_mod_cast (show Deg.d-1≠0 by have:=Deg.hd;omega)
  field_simp

/-- The named positive 1/q attachment has exactly reciprocal T=q. -/
theorem actual_uniform_positive_root_match (Λ:ℝ):
    ∃ N:ℕ,∀ (X:Full C Λ) {A F:ℂ→ℂ},AnalyticOnNhd ℂ A (ball 0 1)→
      ContinuousOn F (closedBall 0 1)→EqOn F A (ball 0 1)→
      (∀J:ℝ,0<J→(sJ J).re<Λ→X.Y.ψ (Real.exp (-1/J))=A (diskRad J))→
      ∀ q:ℕ,N≤q→2≤q→F (phaseAngle (1/((q:ℝ)*((Deg.d-1:ℕ):ℝ))))=coord X.Y.ψ (q:ℂ):=by
  obtain ⟨b,hb,hM⟩:=actual_uniform_real_root_match (C:=C) Λ
  obtain ⟨N,hN⟩:=exists_nat_gt (1/b)
  refine ⟨N,?_⟩
  intro X A F hA hF hEq hRad q hq hq2
  have hq0:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
  have hqB:1/b<(q:ℝ):=hN.trans_le (by exact_mod_cast hq)
  have hB:1/(q:ℝ)<b:=by rwa [div_lt_iff₀ hb,mul_comm,←div_lt_iff₀ hq0] at hqB
  have he:=hM X hA hF hEq hRad (1/(q:ℝ)) (by rw [abs_of_pos (by positivity)];exact hB)
  rw [show 1/((q:ℝ)*((Deg.d-1:ℕ):ℝ))=(1/(q:ℝ))/((Deg.d-1:ℕ):ℝ) by ring]
  rw [he]
  unfold coord
  congr 1
  unfold phaseAngle
  congr 1
  push_cast
  have hqC:(q:ℂ)≠0:=by exact_mod_cast hq0.ne'
  field_simp <;> ring

end GeneralMultibrot.ActualSibling21
