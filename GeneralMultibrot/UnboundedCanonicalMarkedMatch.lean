/- Continuous actual marked divider on a compact copy determines
the inverse multiplier sheet. This is valid even if the chosen analytic
projection P folds at an inactive co-root; isolated partner sheets
cannot replace the physical marked branch. -/
module
public import GeneralMultibrot.UnboundedFilledMarkLocal
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedParameterChart GeneralMultibrot.UnboundedFilledMarkLocal
namespace GeneralMultibrot.UnboundedCanonicalMarkedMatch
set_option maxHeartbeats 2400000

def BranchMatch (d p:ℕ)(P Y:ℂ→ℂ)(c:ℂ):Prop:=
  ∃γ:ℂ→ℂ,AnalyticAt ℂ γ c∧γ c=Y c∧
    (∀ᶠ t in 𝓝 c,orbitPoint d t (γ t) p=γ t)∧
    (fun t=>P (cycleMultiplier d t (γ t) p))=ᶠ[𝓝 c] id

/-- Local exact simple periodic branches at a point coincide as germs. -/
lemma simple_branch_agreement {d p:ℕ}{c z:ℂ}
    (hμ:cycleMultiplier d c z p≠1){γ δ:ℂ→ℂ}
    (hγ:ContinuousAt γ c)(hδ:ContinuousAt δ c)(hγ0:γ c=z)(hδ0:δ c=z)
    (hγP:∀ᶠ t in 𝓝 c,orbitPoint d t (γ t) p=γ t)
    (hδP:∀ᶠ t in 𝓝 c,orbitPoint d t (δ t) p=δ t):
    γ=ᶠ[𝓝 c] δ:=by
  have hT:=tendsto_id.prodMk_nhds ((hγ0 ▸ hγ.tendsto).prodMk_nhds (hδ0 ▸ hδ.tendsto))
  filter_upwards [hT.eventually (simplePeriodic_unique_near hμ),hγP,hδP] with t ht hg hd
  exact ht hg hd

/-- On a connected tested compact-copy component, the actual periodic
mark's local multiplier chart identity propagates, using only simplicity
of the marked periodic root and the original local identity at attachment.
No global injectivity or arbitrary preimage fiber selection. -/
theorem branch_identity_on_connected {d p:ℕ}{P Y:ℂ→ℂ}{C:Set ℂ}
    (hC:IsPreconnected C)(hY:ContinuousOn Y C)
    (hPer:∀c∈C,ExactPeriodicPoint d c (Y c) p)
    (hNe:∀c∈C,cycleMultiplier d c (Y c) p≠1)
    {D:Set ℂ}(hDo:IsOpen D)(hPa:AnalyticOnNhd ℂ P D)
    (hMap:∀c∈C,cycleMultiplier d c (Y c) p∈D)
    {r:ℂ}(hr:r∈C)(hRoot:BranchMatch d p P Y r):
    ∀c∈C,BranchMatch d p P Y c:=by
  let S: Set C:={x|BranchMatch d p P Y x.1}
  letI:PreconnectedSpace C:=Subtype.preconnectedSpace hC
  have hLocal (c:ℂ)(hc:c∈C):
      ∃ γ:ℂ→ℂ,∃ R:ℝ,0<R∧γ c=Y c∧AnalyticOnNhd ℂ γ (ball c R)∧
        (∀t∈ball c R,ExactPeriodicPoint d t (γ t) p)∧
        (∀t∈C∩ball c R,γ t=Y t)∧
        AnalyticOnNhd ℂ (fun t=>P (cycleMultiplier d t (γ t) p)) (ball c R):=by
    obtain ⟨γ,hγ0,hγ,hγP,hγU⟩:=simple_local_graph (Ψ:=id) analyticAt_id (hPer c hc) (hNe c hc)
    have hYlim:Tendsto Y (𝓝[C] c) (𝓝 (Y c)):=hY c hc
    have hId:Tendsto id (𝓝[C] c) (𝓝 c):=tendsto_id'.2 nhdsWithin_le_nhds
    have hPair:=hId.prodMk_nhds hYlim
    have hYeq:∀ᶠ t in 𝓝[C] c,γ t=Y t:=by
      filter_upwards [hPair.eventually hγU,self_mem_nhdsWithin] with t ht htC
      exact (ht (hPer t htC).periodic.2).symm
    obtain ⟨R,hR,hRclose⟩:=Metric.mem_nhdsWithin_iff.1 hYeq
    have hMult:AnalyticAt ℂ (fun t=>cycleMultiplier d t (γ t) p) c:=
      AnalyticAt.comp (f:=fun t:ℂ=>(t,γ t)) (analyticAt_cycleMultiplier_joint d p (c,γ c)) (analyticAt_id.prod hγ)
    have hMult0:cycleMultiplier d c (γ c) p∈D:=by rw [hγ0];exact hMap c hc
    have hMultD:∀ᶠ t in 𝓝 c,cycleMultiplier d t (γ t) p∈D:=hMult.continuousAt.tendsto.eventually (hDo.mem_nhds hMult0)
    obtain ⟨s,hs,hBall⟩:=Metric.eventually_nhds_iff_ball.1 (hγ.eventually_analyticAt.and (hγP.and hMultD))
    refine ⟨γ,min R s,by positivity,hγ0,?_,?_,?_,?_⟩
    · intro t ht;exact (hBall t (ball_subset_ball (min_le_right _ _) ht)).1
    · intro t ht;exact (hBall t (ball_subset_ball (min_le_right _ _) ht)).2.1
    · intro t ht
      exact hRclose ⟨ball_subset_ball (min_le_left _ _) ht.2,ht.1⟩
    · intro t ht
      have hT:=hBall t (ball_subset_ball (min_le_right _ _) ht)
      exact AnalyticAt.comp (f:=fun u:ℂ=>cycleMultiplier d u (γ u) p) (hPa _ hT.2.2) (AnalyticAt.comp (f:=fun u:ℂ=>(u,γ u)) (analyticAt_cycleMultiplier_joint d p (t,γ t)) (analyticAt_id.prod hT.1))
  have hSo:IsOpen S:=by
    apply isOpen_iff_mem_nhds.2
    intro x hx
    obtain ⟨γ,hγ,hγ0,hγP,hInv⟩:=hx
    have hYlim:Tendsto (fun t:C=>Y t.1) (𝓝 x) (𝓝 (Y x.1)):=(continuousOn_iff_continuous_domRestrict.1 hY).continuousAt.tendsto
    have hU:∀ᶠ t in 𝓝 x,orbitPoint d t.1 (Y t.1) p=Y t.1→ orbitPoint d t.1 (γ t.1) p=γ t.1→Y t.1=γ t.1:=
      (continuous_subtype_val.continuousAt.tendsto.prodMk_nhds (hYlim.prodMk_nhds ((hγ0 ▸ hγ.continuousAt.tendsto).comp continuous_subtype_val.continuousAt.tendsto))).eventually (simplePeriodic_unique_near (hNe _ x.2))
    have hF:Tendsto ((↑):C→ℂ) (𝓝 x) (𝓝 x.1):=continuous_subtype_val.continuousAt.tendsto
    filter_upwards [hU,hF.eventually hγ.eventually_analyticAt,hF.eventually hγP,
      hF.eventually (eventually_eventually_nhds.2 hγP),hF.eventually (eventually_eventually_nhds.2 hInv)] with t ht hA hP hPer' hInv'
    exact ⟨γ,hA,(ht (hPer _ t.2).periodic.2 hP).symm,hPer',hInv'⟩
  have hSc:IsClosed S:=by
    apply closure_subset_iff_isClosed.1
    intro x hx
    obtain ⟨γ,R,hR,hγ0,hγ,hγP,hγY,hγI⟩:=hLocal x.1 x.2
    have hV:((↑):C→ℂ) ⁻¹' ball x.1 R∈𝓝 x:=continuous_subtype_val.continuousAt.tendsto.eventually (ball_mem_nhds _ hR)
    obtain ⟨t,htV,htS⟩:=mem_closure_iff_nhds.1 hx _ hV
    have ht: t.1∈ball x.1 R:=htV
    obtain ⟨δ,hδ,hδ0,hδP,hδI⟩:=htS
    have hEq:γ=ᶠ[𝓝 t.1] δ:=simple_branch_agreement (hNe _ t.2)
      (hγ _ ht).continuousAt hδ.continuousAt (hγY _ ⟨t.2,ht⟩) hδ0
      ((isOpen_ball.eventually_mem ht).mono (fun u hu=>(hγP u hu).periodic.2)) hδP
    have hH:(fun t=>P (cycleMultiplier d t (γ t) p))=ᶠ[𝓝 t.1] id:=by
      filter_upwards [hEq,hδI] with u hu hI
      rw [hu];exact hI
    have hAll:=hγI.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id isPreconnected_ball ht hH
    have hc: x.1∈ball x.1 R:=mem_ball_self hR
    exact ⟨γ,hγ _ hc,hγ0,(isOpen_ball.eventually_mem hc).mono (fun u hu=>(hγP u hu).periodic.2),
      (isOpen_ball.eventually_mem hc).mono hAll⟩
  have hAll:S=univ:=IsClopen.eq_univ ⟨hSc,hSo⟩ ⟨⟨r,hr⟩,hRoot⟩
  intro c hc
  have h:⟨c,hc⟩∈S:=by rw [hAll];exact mem_univ _
  exact h

end GeneralMultibrot.UnboundedCanonicalMarkedMatch
