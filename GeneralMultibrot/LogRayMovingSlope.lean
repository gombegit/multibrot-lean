/- Private GeneralMultibrot research development.
Continuity of the divided difference for a continuous moving holomorphic chart.
-/
module
public import GeneralMultibrot.ActualLogRayDepth
public import Mathlib.Analysis.Complex.Schwarz

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.LogRayMovingSlope

/-- The derivative in the dynamical variable controls moving inverse charts even
when the input and parameter approach their base values simultaneously. -/
theorem moving_dslope_continuous {F : ℂ × ℂ → ℂ} {c z : ℂ} {r : ℝ}
    (hr : 0<r)
    (hF : ContinuousOn F (closedBall c r ×ˢ closedBall z r))
    (hh : ∀ a∈closedBall c r,DifferentiableOn ℂ (fun w=>F (a,w)) (ball z r)) :
    ContinuousAt (fun p : ℂ × ℂ => dslope (fun w=>F (p.1,w)) z p.2) (c,z) := by
  have hcz : c∈closedBall c r := mem_closedBall_self hr.le
  have hzz : z∈ball z r := mem_ball_self hr
  have h₀ := (hh c hcz).differentiableAt (isOpen_ball.mem_nhds hzz)
  have hds := (continuousAt_dslope_same.2 h₀)
  have hu := (isCompact_closedBall c r).prod (isCompact_closedBall z r)
  have hu' := Metric.uniformContinuousOn_iff.1 (hu.uniformContinuousOn_of_continuous hF)
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hδ'⟩ := hu' (ε*r/4) (by positivity)
  have hA : ∀ᶠ p : ℂ × ℂ in 𝓝 (c,z), p.1∈ball c (min δ r) := by
    exact continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (lt_min hδ hr)))
  have hB : ∀ᶠ p : ℂ × ℂ in 𝓝 (c,z), p.2∈ball z r :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hzz)
  have hC : ∀ᶠ p : ℂ × ℂ in 𝓝 (c,z),
      dist (dslope (fun w=>F (c,w)) z p.2) (dslope (fun w=>F (c,w)) z z)<ε/2 := by
    exact (hds.tendsto.comp continuous_snd.continuousAt.tendsto).eventually
      (Metric.ball_mem_nhds _ (by positivity : 0<ε/2))
  filter_upwards [hA,hB,hC] with p ha hb hc
  have hpa : p.1∈closedBall c r := (ball_subset_closedBall : ball c r ⊆ closedBall c r)
    (mem_ball.2 ((mem_ball.1 ha).trans_le (min_le_right _ _)))
  let f : ℂ → ℂ := fun w=>F (p.1,w)-F (c,w)
  have hf : DifferentiableOn ℂ f (ball z r) := (hh p.1 hpa).sub (hh c hcz)
  have hsmall : ∀ w∈ball z r,‖f w‖<ε*r/4 := by
    intro w hw
    have hw' := ball_subset_closedBall hw
    have hd : dist (p.1,w) (c,w)<δ := by
      rw [dist_prod_same_right]
      exact (mem_ball.1 ha).trans_le (min_le_left _ _)
    simpa only [dist_eq_norm] using hδ' (p.1,w) ⟨hpa,hw'⟩ (c,w) ⟨hcz,hw'⟩ hd
  have hm : MapsTo f (ball z r) (closedBall (f z) (ε*r/2)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hsmall w hw,hsmall z hzz])
  have hs := Complex.norm_dslope_le_div_of_mapsTo_ball hf hm hb
  have he : dslope f z p.2 =
      dslope (fun w=>F (p.1,w)) z p.2-dslope (fun w=>F (c,w)) z p.2 := by
    by_cases hp : p.2=z
    · rw [hp,dslope_same,dslope_same,dslope_same]
      exact deriv_sub ((hh p.1 hpa).differentiableAt (isOpen_ball.mem_nhds hzz)) h₀
    · rw [dslope_of_ne _ hp,dslope_of_ne _ hp,dslope_of_ne _ hp]
      simp only [slope_def_field,f]
      ring
  rw [he,show ε*r/2/r=ε/2 by field_simp] at hs
  exact (dist_triangle _ (dslope (fun w=>F (c,w)) z p.2) _).trans_lt
    (by rw [dist_eq_norm]; linarith)


/-- Local moving inverse derivative from a continuous actual inversion and
analytic forward slices. The base derivative must be nonzero. -/
theorem inverse_curve_hasDerivAt {F : ℂ × ℂ → ℂ} {c z w : ℂ → ℂ}
    {a : ℂ} {r : ℝ} (hr : 0<r)
    (hF : ContinuousOn F (closedBall (c a) r ×ˢ closedBall (z a) r))
    (hh : ∀ b∈closedBall (c a) r,DifferentiableOn ℂ (fun y=>F (b,y)) (ball (z a) r))
    (hc : ContinuousAt c a) (hz : ContinuousAt z a)
    (hw : DifferentiableAt ℂ w a) (hfixed : DifferentiableAt ℂ (fun x=>F (c x,z a)) a)
    (hvalue : F (c a,z a)=w a)
    (hInv : ∀ᶠ x in 𝓝 a,F (c x,z x)=w x)
    (hne : deriv (fun y=>F (c a,y)) (z a)≠0) :
    DifferentiableAt ℂ z a := by
  let B : ℂ → ℂ := fun x=>dslope (fun y=>F (c x,y)) (z a) (z x)
  have hB : ContinuousAt B a :=
    (moving_dslope_continuous hr hF hh).comp (f := fun x => (c x,z x)) (hc.prodMk hz)
  have hba : B a=deriv (fun y=>F (c a,y)) (z a) := dslope_same _ _
  have hba' : B a≠0 := by rw [hba]; exact hne
  let N : ℂ → ℂ := fun x=>w x-F (c x,z a)
  have hN : DifferentiableAt ℂ N a := hw.sub hfixed
  have hNa : N a=0 := by simp [N,hvalue]
  have hSlope := hN.hasDerivAt.tendsto_slope
  have hBL : Tendsto B (𝓝[≠] a) (𝓝 (B a)) := hB.tendsto.mono_left nhdsWithin_le_nhds
  have hBne : ∀ᶠ x in 𝓝[≠] a,B x≠0 :=
    hBL.eventually (isOpen_ne.mem_nhds hba')
  have hEq : (fun x=>slope N a x/B x)=ᶠ[𝓝[≠] a] slope z a := by
    filter_upwards [hInv.filter_mono nhdsWithin_le_nhds,hBne,
      self_mem_nhdsWithin] with x hx hb hxa
    have hxa' : x≠a := hxa
    have hs := sub_smul_dslope (fun y=>F (c x,y)) (z a) (z x)
    change (z x-z a)*B x=F (c x,z x)-F (c x,z a) at hs
    rw [hx] at hs
    change (z x-z a)*B x=N x at hs
    rw [slope_def_field,slope_def_field,hNa,sub_zero,←hs]
    field_simp
  exact (hasDerivAt_iff_tendsto_slope.2 ((hSlope.div hBL hba').congr' hEq)).differentiableAt

end GeneralMultibrot.LogRayMovingSlope
