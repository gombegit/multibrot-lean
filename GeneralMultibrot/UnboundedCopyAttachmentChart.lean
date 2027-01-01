/- The local normalized hyperbolic-component collar is the inverse of
the ACTUAL parent-period multiplier at every nontrivial unit boundary
attachment, without assuming uniform continuation around the entire
unit circle. -/
module
public import GeneralMultibrot.UnboundedCopyChartTransfer
public import GeneralMultibrot.UnboundedChartCollarGlue

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedCopyRootChart GeneralMultibrot.UnboundedParameterChart
open GeneralMultibrot.UnboundedChartCollarGlue
namespace GeneralMultibrot.UnboundedCopyAttachmentChart
set_option maxHeartbeats 1000000

/-- Real metric bound for a local root chart centered at the chosen
normalized attachment, rather than an unnecessary global collar. -/
theorem local_true_multiplier_chart {k:ℕ} (hk:0<k) {ξ ζ:ℂ}
    (hζ:‖ζ‖=1) (hPow:ζ^k=ξ)
    {R ε B:ℝ} (hR:0<R) (hR2:R≤1/2) (hRε:(2:ℝ)^(k-1)*R≤ε) (hB:0≤B)
    {Ψ:ℂ→ℂ} (hΨ:AnalyticOnNhd ℂ Ψ (ball ζ ε))
    (hΨder:∀ w∈ball ζ ε,‖deriv Ψ w‖≤B) :
    ∃ Q Z:ℂ→ℂ,AnalyticOnNhd ℂ Q (ball ξ R) ∧ Q=Ψ∘Z ∧ Q ξ=Ψ ζ ∧
      AnalyticOnNhd ℂ Z (ball ξ R) ∧ Z ξ=ζ ∧
      (∀ w∈ball ξ R,Z w^k=w) ∧
      (∀ w∈ball ξ R,Z w∈ball ζ ε) ∧
      (∀ w∈ball ξ R,‖deriv Q w‖≤B*(2:ℝ)^(k-1)) ∧
      (∀ᶠ w in 𝓝 ζ,Q (w^k)=Ψ w) := by
  obtain ⟨Z,hZ,hZξ,hZpow,hNorm,hZDer,hInv⟩ :=
    normalized_unit_multiplier_root hk hζ hPow hR hR2
  let Q := Ψ∘Z
  have hMap : MapsTo Z (ball ξ R) (ball ζ ε) := by
    intro w hw
    let s:=‖w-ξ‖
    have hs0 : 0≤s := norm_nonneg _
    have hsR : s<R := mem_ball_iff_norm.mp hw
    have hD (v:ℂ) (hv:v∈closedBall ξ s) : DifferentiableAt ℂ Z v :=
      (hZ v (closedBall_subset_ball hsR hv)).differentiableAt
    have hB' (v:ℂ) (hv:v∈closedBall ξ s) : ‖deriv Z v‖≤(2:ℝ)^(k-1) :=
      hZDer v (closedBall_subset_ball hsR hv)
    have hwS : w∈closedBall ξ s := mem_closedBall_iff_norm.mpr le_rfl
    have h := (convex_closedBall ξ s).norm_image_sub_le_of_norm_deriv_le
      hD hB' (mem_closedBall_self hs0) hwS
    rw [hZξ] at h
    exact mem_ball_iff_norm.mpr (h.trans_lt (
      (mul_lt_mul_of_pos_left hsR (by positivity)).trans_le hRε))
  have hQa : AnalyticOnNhd ℂ Q (ball ξ R) := hΨ.comp hZ hMap
  refine ⟨Q,Z,hQa,rfl,by simp [Q,hZξ],hZ,hZξ,hZpow,hMap,?_,?_⟩
  · intro w hw
    have hD := ((hΨ _ (hMap hw)).differentiableAt.hasDerivAt).comp w (hZ w hw).differentiableAt.hasDerivAt
    rw [hD.deriv,norm_mul]
    exact mul_le_mul (hΨder _ (hMap hw)) (hZDer w hw) (norm_nonneg _) hB
  · exact hInv.mono fun w hw=>by change Ψ (Z (w^(k)))=Ψ w;rw [hw]

/-- Actual parent-period branch, matched to a given local normalized
collar around a nontrivial attachment ζ. The true multiplier
coordinate and its holomorphic inverse coincide near the physical root;
no assumption that the extended projected collar is globally injective. -/
theorem actual_attachment_local_multiplier_chart {d p:ℕ} (hd:2≤d) {c:ℂ}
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
    ∃ γ Q:ℂ→ℂ,γ a=z ∧ AnalyticAt ℂ γ a ∧
      (∀ᶠ c in 𝓝 a,ExactPeriodicPoint d c (γ c) p) ∧
      AnalyticOnNhd ℂ Q (ball ξ R) ∧ Q ξ=a ∧
      (∀ w∈ball ξ R,‖deriv Q w‖≤B*(2:ℝ)^((d-1)-1)) ∧
      (Q∘(fun c=>cycleMultiplier d c (γ c) p))=ᶠ[𝓝 a] id := by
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
  exact ⟨z,hz,hzμ,γ,Q,hγ0,hγ,hγper,hQ,hQ0,hQDer,hEqEv⟩

end GeneralMultibrot.UnboundedCopyAttachmentChart
