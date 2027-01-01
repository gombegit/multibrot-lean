/- True marked periodic cycle continuation along *arbitrary* holomorphic
steps of the punctured conformal chart (not merely radial steps). The
same physical branch is propagated as a local analytic germ. -/
module
public import GeneralMultibrot.UnboundedLogSatelliteMarking
public import GeneralMultibrot.UnboundedAnnularNoncriticality
public import GeneralMultibrot.UnboundedMovingMarkedLog
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedMarkedMultiplierCover GeneralMultibrot.UnboundedLogSatelliteMarking
open GeneralMultibrot.UnboundedA2 GeneralMultibrot.UnboundedGlobalCollar
namespace GeneralMultibrot.UnboundedMovingGoodMark
set_option maxHeartbeats 1800000

/-- The actual multiplier covering is regular on one common punctured
full multiplier disk, including all nonzero attracting multipliers. -/
theorem actual_uniform_full_multiplier_regular {d:ℕ}(hd:2≤d):
    ∃ a:ℝ,0<a∧∀n:ℕ,0<n→∀v∈exactMarkedLocus d n ({μ:ℂ|‖μ‖<1+a∧μ≠0∧μ≠1}),∀γ:ℂ→ℂ,
      γ v.1=v.2→AnalyticAt ℂ γ v.1→(∀ᶠ t in 𝓝 v.1,orbitPoint d t (γ t) n=γ t)→
      deriv (fun t=>cycleMultiplier d t (γ t) n) v.1≠0:=by
  obtain ⟨a,ha,hAnn⟩:=actual_uniform_annular_noncriticality hd
  refine ⟨a,ha,?_⟩
  intro n hn v hv γ hγ0 hγ hfix
  by_cases h:‖markedMultiplier d n v‖≤1
  · exact Levin.nonrepelling_periodic_multiplier_branch_deriv_ne_zero hd hv.1 hγ0 hγ hfix hv.2.2.1 hv.2.2.2 h
  · apply hAnn n hn v _ γ hγ0 hγ hfix
    refine ⟨hv.1,?_,hv.2.2.2⟩
    change |‖markedMultiplier d n v‖-1|<a
    rw [abs_of_nonneg (by linarith)]
    exact (sub_lt_iff_lt_add').2 hv.2.1

-- Exact local analytic mark above a conformal coordinate of the same
-- physical chart. This is stronger than an isolated equality of multipliers.
def GoodMark (d n:ℕ)(Ψ:ℂ→ℂ)(x z:ℂ):Prop:=
  ∃ G:ℂ→ℂ,AnalyticAt ℂ G x∧G x=z∧∀ᶠ w in 𝓝 x,
    ExactPeriodicPoint d (Ψ w) (G w) n∧cycleMultiplier d (Ψ w) (G w) n=w^(d-1)

lemma GoodMark.mark {d n:ℕ}{Ψ:ℂ→ℂ}{x z:ℂ}(h:GoodMark d n Ψ x z):
    ExactPeriodicPoint d (Ψ x) z n∧cycleMultiplier d (Ψ x) z n=x^(d-1):=by
  obtain ⟨G,hG,hG0,hM⟩:=h
  simpa [hG0] using hM.self_of_nhds

variable {d n:ℕ}{U:Set ℂ}
variable (hd:2≤d)(hn:0<n)(hU1:(1:ℂ)∉U)
variable (hcrit:∀v∈exactMarkedLocus d n U,∀γ:ℂ→ℂ,γ v.1=v.2→
      AnalyticAt ℂ γ v.1→(∀ᶠ t in 𝓝 v.1,orbitPoint d t (γ t) n=γ t)→
      deriv (fun t=>cycleMultiplier d t (γ t) n) v.1≠0)
include hd hn hU1 hcrit

/-- Two continuous actual lifts agreeing at the base are the same locally,
where their exact periodic marks have already been checked. -/
lemma local_mark_lifts_eq {L C Z C' Z':ℂ→ℂ}{x:ℂ}
    (hL:ContinuousAt L x)(hC:ContinuousAt C x)(hZ:ContinuousAt Z x)
    (hC':ContinuousAt C' x)(hZ':ContinuousAt Z' x)
    (hLU:∀ᶠ t in 𝓝 x,L t∈U)
    (hM:∀ᶠ t in 𝓝 x,ExactPeriodicPoint d (C t) (Z t) n∧cycleMultiplier d (C t) (Z t) n=L t)
    (hM':∀ᶠ t in 𝓝 x,ExactPeriodicPoint d (C' t) (Z' t) n∧cycleMultiplier d (C' t) (Z' t) n=L t)
    (hLc:∀ᶠ t in 𝓝 x,ContinuousAt L t)(hCc:∀ᶠ t in 𝓝 x,ContinuousAt C t)(hZc:∀ᶠ t in 𝓝 x,ContinuousAt Z t)
    (hC'c:∀ᶠ t in 𝓝 x,ContinuousAt C' t)(hZ'c:∀ᶠ t in 𝓝 x,ContinuousAt Z' t)
    (h0:C x=C' x)(h1:Z x=Z' x):∀ᶠ t in 𝓝 x,C t=C' t∧Z t=Z' t:=by
  have hAll:=hLU.and (hM.and (hM'.and (hLc.and (hCc.and (hZc.and (hC'c.and hZ'c))))))
  obtain ⟨ρ,hρ,hB⟩:=Metric.mem_nhds_iff.1 hAll
  have hB':∀t∈ball x ρ,L t∈U∧(ExactPeriodicPoint d (C t) (Z t) n∧cycleMultiplier d (C t) (Z t) n=L t)∧
      (ExactPeriodicPoint d (C' t) (Z' t) n∧cycleMultiplier d (C' t) (Z' t) n=L t)∧
      ContinuousAt L t∧ContinuousAt C t∧ContinuousAt Z t∧ContinuousAt C' t∧ContinuousAt Z' t:=fun t ht=>hB ht
  have he:=actual_mark_lift_unique_convex hd hn hU1 hcrit isOpen_ball (convex_ball x ρ)
    (fun t ht=>(hB' t ht).2.2.2.1.continuousWithinAt) (fun t ht=>(hB' t ht).1)
    (fun t ht=>(hB' t ht).2.2.2.2.1.continuousWithinAt) (fun t ht=>(hB' t ht).2.2.2.2.2.1.continuousWithinAt)
    (fun t ht=>(hB' t ht).2.2.2.2.2.2.1.continuousWithinAt) (fun t ht=>(hB' t ht).2.2.2.2.2.2.2.continuousWithinAt)
    (fun t ht=>(hB' t ht).2.1) (fun t ht=>(hB' t ht).2.2.1) (mem_ball_self hρ) h0 h1
  exact (isOpen_ball.eventually_mem (mem_ball_self hρ)).mono (fun t ht=>he t ht)

omit hd hn hU1 hcrit in
lemma analytic_eventually_continuous {f:ℂ→ℂ}{x:ℂ}(hf:AnalyticAt ℂ f x):∀ᶠ t in 𝓝 x,ContinuousAt f t:=
  ((isOpen_analyticAt ℂ f).eventually_mem hf).mono (fun _ h=>h.continuousAt)

/-- A true physical step returns the same actual parameter coordinate on
its ENTIRE unit disk, and an anchored local good mark at its endpoint. -/
theorem actual_step_good_mark {Ψ φ:ℂ→ℂ}{V:Set ℂ}(hV:IsOpen V)
    (hΨ:AnalyticOnNhd ℂ Ψ V)(hφ:AnalyticOnNhd ℂ φ (ball 0 1))(hφV:MapsTo φ (ball 0 1) V)
    (hVU:MapsTo (fun w:ℂ=>w^(d-1)) V U){s z₀:ℂ}(hs:s∈ball (0:ℂ) 1)
    (h₀:GoodMark d n Ψ (φ 0) z₀):
    ∃ Z:ℂ→ℂ,AnalyticOnNhd ℂ Z (ball 0 1)∧Z 0=z₀∧
      (∀t∈ball (0:ℂ) 1,ExactPeriodicPoint d (Ψ (φ t)) (Z t) n∧cycleMultiplier d (Ψ (φ t)) (Z t) n=(φ t)^(d-1))∧
      GoodMark d n Ψ (φ s) (Z s):=by
  let L:=fun t:ℂ=>(φ t)^(d-1)
  have hL:AnalyticOnNhd ℂ L (ball 0 1):=fun t ht=>(hφ t ht).pow _
  have hLmap:MapsTo L (ball 0 1) U:=fun t ht=>hVU (hφV ht)
  have hzero:(0:ℂ)∈ball 0 1:=mem_ball_self one_pos
  obtain ⟨C,Z,hC,hZ,hC0,hZ0,hMark⟩:=actual_mark_lift_on_convex hd hn hU1 hcrit isOpen_ball (convex_ball _ _) hL hLmap
    hzero h₀.mark.1 h₀.mark.2
  obtain ⟨G,hG,hG0,hGM⟩:=h₀
  have hφ0:=hφ 0 hzero
  have hg:=hG.comp hφ0
  have hP:= (hΨ _ (hφV hzero)).comp hφ0
  have hLocal:=local_mark_lifts_eq hd hn hU1 hcrit (hL 0 hzero).continuousAt (hC 0 hzero).continuousAt (hZ 0 hzero).continuousAt
    hP.continuousAt hg.continuousAt ((isOpen_ball.eventually_mem hzero).mono (fun t ht=>hLmap ht))
    ((isOpen_ball.eventually_mem hzero).mono hMark) (hφ0.continuousAt.tendsto.eventually hGM)
    (analytic_eventually_continuous (hL 0 hzero)) (analytic_eventually_continuous (hC 0 hzero)) (analytic_eventually_continuous (hZ 0 hzero))
    (analytic_eventually_continuous hP) (analytic_eventually_continuous hg) hC0 (hZ0.trans hG0.symm)
  have hCE:EqOn C (Ψ∘φ) (ball 0 1):=hC.eqOn_of_preconnected_of_eventuallyEq
    (fun t ht=>(hΨ _ (hφV ht)).comp (hφ t ht)) isPreconnected_ball hzero (hLocal.mono (fun _ h=>h.1))
  have hM:∀t∈ball (0:ℂ) 1,ExactPeriodicPoint d (Ψ (φ t)) (Z t) n∧cycleMultiplier d (Ψ (φ t)) (Z t) n=(φ t)^(d-1):=by
    intro t ht;have h:=hMark t ht;rw [hCE ht] at h;exact h
  refine ⟨Z,hZ,hZ0,hM,?_⟩
  -- A local conformal lift around the terminal marked coordinate.
  obtain ⟨ρ,hρ,hB⟩:=Metric.isOpen_iff.1 hV _ (hφV hs)
  have hbs:φ s∈ball (φ s) ρ:=mem_ball_self hρ
  have hPow:AnalyticOnNhd ℂ (fun w:ℂ=>w^(d-1)) (ball (φ s) ρ):=fun _ _=>analyticAt_id.pow _
  obtain ⟨C₁,G₁,hC₁,hG₁,hC₁0,hG₁0,hMark₁⟩:=actual_mark_lift_on_convex hd hn hU1 hcrit isOpen_ball (convex_ball _ _) hPow
    (fun w hw=>hVU (hB hw)) hbs (hM s hs).1 (hM s hs).2
  have hφs:=hφ s hs
  have hC₁φ:AnalyticAt ℂ (C₁∘φ) s:=(hC₁ _ hbs).comp hφs
  have hG₁φ:AnalyticAt ℂ (G₁∘φ) s:=(hG₁ _ hbs).comp hφs
  have hLocal₁:=local_mark_lifts_eq hd hn hU1 hcrit (hL s hs).continuousAt (hC s hs).continuousAt (hZ s hs).continuousAt
    hC₁φ.continuousAt hG₁φ.continuousAt ((isOpen_ball.eventually_mem hs).mono (fun t ht=>hLmap ht))
    ((isOpen_ball.eventually_mem hs).mono hMark)
    ((hφs.continuousAt.tendsto.eventually (isOpen_ball.eventually_mem hbs)).mono (fun t ht=>hMark₁ _ ht))
    (analytic_eventually_continuous (hL s hs)) (analytic_eventually_continuous (hC s hs)) (analytic_eventually_continuous (hZ s hs))
    (analytic_eventually_continuous hC₁φ) (analytic_eventually_continuous hG₁φ) ((hCE hs).trans hC₁0.symm) hG₁0.symm
  have hComp:(C₁∘φ)=ᶠ[𝓝 s](Ψ∘φ):=by
    filter_upwards [hLocal₁,isOpen_ball.eventually_mem hs] with t ht htD
    exact ht.1.symm.trans (hCE htD)
  rcases hφs.eventually_constant_or_nhds_le_map_nhds with hconst|hopen
  · have hAll:=hφ.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_ball hs hconst
    have hφEq:∀t∈ball (0:ℂ) 1,φ t=φ 0:=fun t ht=>(hAll ht).trans (hAll hzero).symm
    have hSame:=actual_mark_lift_unique_convex hd hn hU1 hcrit isOpen_ball (convex_ball _ _) hL.continuousOn hLmap
      hC.continuousOn hZ.continuousOn continuousOn_const continuousOn_const hMark
      (fun t ht=>by rw [show L t=L 0 by unfold L;rw [hφEq t ht]];simpa [hC0,hZ0] using hMark 0 hzero)
      hzero hC0 hZ0 s hs
    refine ⟨G,(hφEq s hs).symm ▸ hG,?_,(hφEq s hs).symm ▸ hGM⟩
    rw [hφEq s hs,hG0,hSame.2]
  · have hEq:C₁=ᶠ[𝓝 (φ s)] Ψ:=show {w|C₁ w=Ψ w}∈𝓝 (φ s) from hopen (show {w|C₁ w=Ψ w}∈map φ (𝓝 s) from hComp)
    refine ⟨G₁,hG₁ _ hbs,hG₁0,?_⟩
    filter_upwards [hEq,isOpen_ball.eventually_mem hbs] with w hw hwB
    have hh:=hMark₁ w hwB;rw [hw] at hh;exact hh

end GeneralMultibrot.UnboundedMovingGoodMark
