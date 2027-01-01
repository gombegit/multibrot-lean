/- Fully marked uniform ordinary attachment chart: the physical normalized
root branch is retained, including every unit parameter and ramified
multiplier-one point. -/
module
public import GeneralMultibrot.UnboundedActualRecordSplit
public import GeneralMultibrot.UnboundedGlobalMarkedCollar
public import GeneralMultibrot.UnboundedOpenAttachmentGerm
@[expose] public section
noncomputable section
open Filter Topology Set Metric Complex Function
namespace GeneralMultibrot.ActualSibling21
open UnboundedCopyAttachmentChart UnboundedCopyRootChart UnboundedParameterChart UnboundedChartCollarGlue
open UnboundedGlobalMarkedCollar
set_option maxHeartbeats 2700000

/-- Actual parent-period branch, matched to a given local normalized
collar around a nontrivial attachment ζ. The true multiplier
coordinate and its holomorphic inverse coincide near the physical root;
no assumption that the extended projected collar is globally injective. -/
theorem actual_attachment_local_multiplier_chart_with_lift {d p:ℕ} (hd:2≤d) {c:ℂ}
    (hc:c∈attractingPeriodLocus d p) (A:HyperbolicMultiplierChart d p c)
    {F:ℂ→ℂ} (hF:ContinuousOn F (closedBall (0:ℂ) 1))
    (hEq:EqOn F A.ψ (ball 0 1)) {ζ:ℂ} (hζ:‖ζ‖=1)
    (hPar:ζ^(d-1)≠1) {R ε B:ℝ} (hR:0<R) (hR2:R≤1/2)
    (hRε:(2:ℝ)^((d-1)-1)*R≤ε) (hB:0≤B)
    {Ψ:ℂ→ℂ} (hΨ:AnalyticOnNhd ℂ Ψ (ball ζ ε))
    (hΨeq:EqOn Ψ A.ψ (ball ζ ε∩ball 0 1))
    (hΨder:∀ w∈ball ζ ε,‖deriv Ψ w‖≤B) :
    let a := F ζ
    let ξ := ζ^(d-1)
    ∃ z:ℂ,ExactPeriodicPoint d a z p ∧ cycleMultiplier d a z p=ξ ∧
    ∃ γ Q Z:ℂ→ℂ,γ a=z ∧ AnalyticAt ℂ γ a ∧
      (∀ᶠ c in 𝓝 a,ExactPeriodicPoint d c (γ c) p) ∧
      AnalyticOnNhd ℂ Q (ball ξ R) ∧ Q ξ=a ∧
      (∀ w∈ball ξ R,‖deriv Q w‖≤B*(2:ℝ)^((d-1)-1)) ∧
      ((Q∘(fun c=>cycleMultiplier d c (γ c) p))=ᶠ[𝓝 a] id)∧
      Q=Ψ∘Z∧AnalyticOnNhd ℂ Z (ball ξ R)∧Z ξ=ζ∧
      (∀w∈ball ξ R,Z w^(d-1)=w)∧(∀w∈ball ξ R,Z w∈ball ζ ε) := by
  intro a ξ
  obtain ⟨z,γ,P,r,hr,hz,hγ0,hγ,hγper,hγder,hP0,hPder,hP,hPeq,hPmatch⟩ :=
    nonparabolic_boundary_analytic_extension hd hc A hF hEq hζ hPar
  let μ := fun c=>cycleMultiplier d c (γ c) p
  have hμa : AnalyticAt ℂ μ a := analyticAt_branch_multiplier hγ
  have hμ0 : μ a=ξ := by
    have h := hPeq ζ (mem_ball_self hr)
    rw [hP0] at h
    exact h
  have hzμ : cycleMultiplier d a z p=ξ := by rw [←hγ0];exact hμ0
  have hε : 0<ε := (mul_pos (by positivity : 0<(2:ℝ)^((d-1)-1)) hR).trans_le hRε
  have hPPsi : EqOn P Ψ (ball ζ r∩ball ζ ε) :=
    unit_center_disks_extension_agree hζ hζ hr hε hP hΨ hPmatch hΨeq
  have hΨ0 : Ψ ζ=a := (hPPsi ⟨mem_ball_self hr,mem_ball_self hε⟩).symm.trans hP0
  obtain ⟨Q,Z,hQ,hQdef,hQξ,hZ,hZξ,hZpow,hZmap,hQDer,hQinv⟩ :=
    local_true_multiplier_chart (by omega:0<d-1) hζ (show ζ^(d-1)=ξ from rfl)
      hR hR2 hRε hB hΨ hΨder
  have hQ0 : Q ξ=a := hQξ.trans hΨ0
  have hQμInv : ∀ᶠ w in 𝓝 ξ,μ (Q w)=w := by
    have hZlim : Tendsto Z (𝓝 ξ) (𝓝 ζ) := by rw [←hZξ];exact
      (hZ ξ (mem_ball_self hR)).continuousAt.tendsto
    filter_upwards [ball_mem_nhds ξ hR,hZlim.eventually (ball_mem_nhds ζ hr),
      hZlim.eventually (ball_mem_nhds ζ hε)] with w hw hwR hwE
    rw [hQdef,Function.comp_apply,←hPPsi ⟨hwR,hwE⟩]
    exact (hPeq (Z w) hwR).trans (hZpow _ hw)
  have hμlim : Tendsto μ (𝓝 a) (𝓝 ξ) := by rw [←hμ0];exact hμa.continuousAt.tendsto
  have hQlim : Tendsto Q (𝓝 ξ) (𝓝 a) := by rw [←hQ0];exact
    (hQ ξ (mem_ball_self hR)).continuousAt.tendsto
  let I := hμa.hasStrictDerivAt.localInverse μ (deriv μ a) a hγder
  have hLeft : ∀ᶠ c in 𝓝 a,I (μ c)=c := hμa.hasStrictDerivAt.eventually_left_inverse hγder
  have hLeft' := (hQlim.comp hμlim).eventually hLeft
  have hEqEv : (Q∘μ)=ᶠ[𝓝 a] id := by
    filter_upwards [hLeft,hLeft',hμlim.eventually hQμInv] with c hc hc' hc''
    change I (μ (Q (μ c)))=Q (μ c) at hc'
    rw [hc'',hc] at hc'
    exact hc'.symm
  exact ⟨z,hz,hzμ,γ,Q,Z,hγ0,hγ,hγper,hQ,hQ0,hQDer,hEqEv,hQdef,hZ,hZξ,hZpow,hZmap⟩


/-- Uniform genuine ordinary multiplier chart, with normalized sheet and
actual physical closed boundary. Inactive co-root P(1), when present,
is a different point of the parent component boundary, not its actual
satellite attachment. The chart remains nonconstant but may ramify. -/
theorem actual_uniform_marked_attachment_chart_all_coroots {d:ℕ}(hd:2≤d):
    ∃ R M:ℝ,0<R∧0<M∧∀ p:ℕ,∀ c:ℂ,c∈attractingPeriodLocus d p→
      ∀ A:HyperbolicMultiplierChart d p c,∀ F:ℂ→ℂ,
      ContinuousOn F (closedBall 0 1)→EqOn F A.ψ (ball 0 1)→InjOn F (closedBall 0 1)→
      ∀ ζ:ℂ,‖ζ‖=1→ζ^(d-1)≠1→
      let a:=F ζ
      let ξ:=ζ^(d-1)
      ∃ z:ℂ,ExactPeriodicPoint d a z p∧cycleMultiplier d a z p=ξ∧
        ∃ γ P Z:ℂ→ℂ,γ a=z∧AnalyticAt ℂ γ a∧
          (∀ᶠ c in 𝓝 a,ExactPeriodicPoint d c (γ c) p)∧
          AnalyticOnNhd ℂ P (ball ξ R)∧P ξ=a∧
          (∀ w∈ball ξ R,‖deriv P w‖≤M*‖deriv A.ψ 0‖)∧
          (¬∃ v:ℂ,∀w∈ball ξ R,P w=v)∧
          ((P∘(fun c=>cycleMultiplier d c (γ c) p))=ᶠ[𝓝 a] id)∧
          AnalyticOnNhd ℂ Z (ball ξ R)∧Z ξ=ζ∧(∀w∈ball ξ R,(Z w)^(d-1)=w)∧
          (∀w∈ball ξ R,w≠1→∃ z:ℂ,ExactPeriodicPoint d (P w) z p∧cycleMultiplier d (P w) z p=w)∧
          (∀w∈ball ξ R,‖w‖=1→‖Z w‖=1∧P w=F (Z w))∧
          (1∈ball ξ R→P 1≠a):=by
  obtain ⟨ε,C,hε,hC,hCollar⟩:=actual_uniform_global_component_marked_collar
    UnboundedPunctureCharts.actual_cuspUniformization UnboundedPuncturedHalfplaneArea.actual_GaussBonnet hd
    (UnboundedA2.actual_uniform_annular_noncriticality hd)
  let s:=ε/2
  let L:ℝ:=(2:ℝ)^((d-1)-1)
  let R:=min (1/2:ℝ) (s/L)
  let M:=4*C/ε*L
  have hL:0<L:=by dsimp [L];positivity
  have hs:0<s:=by dsimp [s];positivity
  have hR:0<R:=lt_min (by norm_num) (div_pos hs hL)
  have hR2:R≤1/2:=min_le_left _ _
  have hRS:L*R≤s:=by have h:=min_le_right (1/2:ℝ) (s/L);rw [le_div_iff₀ hL] at h;nlinarith
  have hM:0<M:=by dsimp [M];positivity
  refine ⟨R,M,hR,hM,?_⟩
  intro p c hc A F hF hEq hFInj ζ hζ hPrim
  obtain ⟨Ψ,hΨ,hΨEq,hB,hDer,hMarks⟩:=hCollar p c hc A
  have hSub:ball ζ s⊆ball (0:ℂ) (1+ε):=by
    intro w hw
    have hw1:=mem_ball_iff_norm.1 hw
    apply mem_ball_zero_iff.2
    have he:=norm_sub_le (w-ζ) (-ζ)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg,hζ] at he
    dsimp [s] at hw1;linarith
  have hD:∀ w∈ball ζ s,‖deriv Ψ w‖≤(4*C/ε)*‖deriv A.ψ 0‖:=by
    intro w hw;apply hDer
    have h:=mem_ball_iff_norm.1 hw
    have he:=norm_sub_le (w-ζ) (-ζ)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg,hζ] at he
    dsimp [s] at h;linarith
  obtain ⟨z,hz,hμ,γ,P,Z,hγz,hγ,hΓ,hP,hP0,hPD,hInv,hPdef,hZ,hZ0,hPow,hZmap⟩:=
    actual_attachment_local_multiplier_chart_with_lift hd hc A hF hEq hζ hPrim hR hR2 hRS
      (by positivity : 0≤(4*C/ε)*‖deriv A.ψ 0‖) (hΨ.mono hSub) (hΨEq.mono inter_subset_right) hD
  have hNe:=actual_attachment_chart_nonconstant hR hγz hμ hγ hInv
  have hBound:∀w∈ball (ζ^(d-1)) R,w≠1→∃z:ℂ,ExactPeriodicPoint d (P w) z p∧cycleMultiplier d (P w) z p=w:=by
    intro w hw hw1
    obtain ⟨z,hz,hm⟩:=hMarks (Z w) (hSub (hZmap w hw)) ((hPow w hw).symm ▸ hw1)
    rw [hPdef]
    exact ⟨z,hz,hm.trans (hPow w hw)⟩
  have hClosed:EqOn Ψ F (closedBall (0:ℂ) 1):=by
    intro w hw
    have hwΨ:w∈ball (0:ℂ) (1+ε):=(closedBall_subset_ball (by linarith)) hw
    have hwCl:w∈closure (ball (0:ℂ) 1):=by rw [closure_ball _ (by norm_num:(1:ℝ)≠0)];exact hw
    letI:NeBot (𝓝[ball (0:ℂ) 1] w):=mem_closure_iff_nhdsWithin_neBot.1 hwCl
    have hΨlim:Tendsto Ψ (𝓝[ball (0:ℂ) 1] w) (𝓝 (Ψ w)):=(hΨ w hwΨ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hFlim:Tendsto F (𝓝[ball (0:ℂ) 1] w) (𝓝 (F w)):=(hF w hw).mono ball_subset_closedBall
    have hEv:Ψ=ᶠ[𝓝[ball (0:ℂ) 1] w] F:=by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hΨEq hx).trans (hEq hx).symm
    exact tendsto_nhds_unique hΨlim (hFlim.congr' hEv.symm)
  have hUnits:∀w∈ball (ζ^(d-1)) R,‖w‖=1→‖Z w‖=1∧P w=F (Z w):=by
    intro w hw hwN
    have hn:‖Z w‖=1:=by
      apply (pow_left_inj₀ (norm_nonneg _) (zero_le_one:(0:ℝ)≤1) (by omega:d-1≠0)).1
      rw [←norm_pow,hPow w hw,hwN,one_pow]
    refine ⟨hn,?_⟩
    rw [hPdef]
    exact hClosed (mem_closedBall_zero_iff.2 hn.le)
  have hP1:1∈ball (ζ^(d-1)) R→P 1≠F ζ:=by
    intro h1 he
    obtain ⟨hNorm,hEq'⟩:=hUnits 1 h1 norm_one
    have hzEq:Z 1=ζ:=hFInj (mem_closedBall_zero_iff.2 hNorm.le) (mem_closedBall_zero_iff.2 hζ.le) (hEq'.symm.trans he)
    apply hPrim
    rw [←hzEq,hPow _ h1]
  exact ⟨z,hz,hμ,γ,P,Z,hγz,hγ,hΓ,hP,hP0,fun w hw=>(hPD w hw).trans_eq (by dsimp [M,L];ring),hNe,hInv,hZ,hZ0,hPow,hBound,hUnits,hP1⟩

end GeneralMultibrot.ActualSibling21
