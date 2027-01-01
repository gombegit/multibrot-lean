/- Actual compact connected child-copy geometric transfer through a
local multiplier parameter chart. The chart equality is extended
through the connected multiplier sublevel by the identity theorem;
no path connectivity of the copy or global chart injectivity enters.
The complete continuum then shrinks by boundary bumping. -/
module
public import GeneralMultibrot.UnboundedCopyRootChart
public import GeneralMultibrot.UnboundedParameterChart
public import GeneralMultibrot.WholeCopy

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.WholeCopy
namespace GeneralMultibrot.UnboundedCopyChartTransfer
set_option maxHeartbeats 1000000

/-- Genuine analytic identity on the connected closed sublevel of a
parameter continuum, once both physical branches coincide locally at
the marked root. This is valid even if the extended normalized chart
has a co-root critical point in that neighborhood. -/
theorem multiplier_chart_identity_on_component {N V: Set ℂ} (hVo:IsOpen V)
    (hNV:N⊆V) {a ξ:ℂ} (ha:a∈N) {μ P:ℂ→ℂ}
    (hμ:AnalyticOnNhd ℂ μ V) (hμa:μ a=ξ)
    {ρ R:ℝ} (hρ:0<ρ) (hρR:ρ<R)
    (hP:AnalyticOnNhd ℂ P (ball ξ R))
    (hLocal:P∘μ =ᶠ[𝓝 a] id) :
    ∀ c∈connectedComponentIn {z∈N|‖μ z-ξ‖≤ρ} a,c=P (μ c) := by
  let W := V∩μ⁻¹' ball ξ R
  have hWo : IsOpen W := hμ.continuousOn.isOpen_inter_preimage hVo isOpen_ball
  have haW : a∈W := ⟨hNV ha,by rw [mem_preimage,hμa];exact mem_ball_self (hρ.trans hρR)⟩
  let W₀ := connectedComponentIn W a
  have hW₀o : IsOpen W₀ := hWo.connectedComponentIn
  have hWsub : W₀⊆W := connectedComponentIn_subset _ _
  have haW₀ : a∈W₀ := mem_connectedComponentIn haW
  have hQ : AnalyticOnNhd ℂ (P∘μ) W₀ :=
    hP.comp (hμ.mono (hWsub.trans inter_subset_left)) (fun c hc=>(hWsub hc).2)
  have hEq := hQ.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
    isPreconnected_connectedComponentIn haW₀ hLocal
  let K := {z∈N|‖μ z-ξ‖≤ρ}
  have hKW : K⊆W := by
    intro c hc
    exact ⟨hNV hc.1,mem_ball_iff_norm.mpr (hc.2.trans_lt hρR)⟩
  have haK : a∈K := ⟨ha,by rw [hμa,sub_self,norm_zero];exact hρ.le⟩
  have hQsub : connectedComponentIn K a⊆W₀ :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn haK) ((connectedComponentIn_subset _ _).trans hKW)
  intro c hc
  exact (hEq (hQsub hc)).symm

/-- Whole actual connected compact copy bound from a strict
multiplier estimate on its root component. The final radius is the
strong bound σ, not the larger bootstrap sublevel radius ρ. -/
theorem actual_whole_copy_diameter_from_local_chart {N V:Set ℂ}
    (hN:IsCompact N) (hConn:IsPreconnected N) (hVo:IsOpen V) (hNV:N⊆V)
    {a ξ:ℂ} (ha:a∈N) {μ P:ℂ→ℂ}
    (hμ:AnalyticOnNhd ℂ μ V) (hμa:μ a=ξ)
    {ρ σ R B:ℝ} (hρ:0<ρ) (hρR:ρ<R) (hσ:0≤σ) (hσρ:σ<ρ)
    (hB:0≤B)
    (hP:AnalyticOnNhd ℂ P (ball ξ R)) (hPDer:∀ w∈closedBall ξ ρ,‖deriv P w‖≤B)
    (hLocal:P∘μ =ᶠ[𝓝 a] id)
    (hBound:∀ c∈connectedComponentIn {z∈N|‖μ z-ξ‖≤ρ} a,c≠a→‖μ c-ξ‖≤σ) :
    N⊆closedBall a (B*σ) ∧
      (∀ x∈N,∀ y∈N,‖x-y‖≤2*B*σ) := by
  have hIdentity := multiplier_chart_identity_on_component hVo hNV ha hμ hμa hρ hρR hP hLocal
  have hμc : ContinuousOn μ N := hμ.continuousOn.mono hNV
  have hcont : ContinuousOn (fun z=>‖μ z-ξ‖) N := (hμc.sub continuousOn_const).norm
  have ha0 : ‖μ a-ξ‖=0 := by rw [hμa,sub_self,norm_zero]
  have hNo : ∀ c∈connectedComponentIn {z∈N|‖μ z-ξ‖≤ρ} a, ‖μ c-ξ‖≠ρ := by
    intro c hc
    by_cases h:c=a
    · rw [h,ha0];exact hρ.ne
    · exact (hBound c hc h).trans_lt hσρ |>.ne
  obtain ⟨hρBound,hQ⟩ := lt_of_component hN hConn hcont ha (by rw [ha0];exact hρ.le) hNo
  have hσBound (c:ℂ) (hc:c∈N) : ‖μ c-ξ‖≤σ := by
    by_cases h:c=a
    · simpa [h,ha0] using hσ
    · exact hBound c (hQ.symm ▸ hc) h
  have hchart (c:ℂ) (hc:c∈N) : c=P (μ c) := hIdentity c (hQ.symm ▸ hc)
  have hPa : P ξ=a := hμa ▸ (hchart a ha).symm
  have hNball (c:ℂ) (hc:c∈N) : ‖c-a‖≤B*σ := by
    have hw : μ c∈closedBall ξ ρ := mem_closedBall_iff_norm.mpr
      ((hσBound c hc).trans hσρ.le)
    have hD (w:ℂ) (hw':w∈closedBall ξ ρ) : DifferentiableAt ℂ P w :=
      (hP w (closedBall_subset_ball hρR hw')).differentiableAt
    have he := (convex_closedBall ξ ρ).norm_image_sub_le_of_norm_deriv_le hD hPDer
      (mem_closedBall_self hρ.le) hw
    rw [hPa,←hchart c hc] at he
    exact he.trans (mul_le_mul_of_nonneg_left (hσBound c hc) hB)
  refine ⟨fun c hc=>mem_closedBall_iff_norm.mpr (hNball c hc),?_⟩
  intro x hx y hy
  have h := norm_sub_le (x-a) (y-a)
  rw [sub_sub_sub_cancel_right] at h
  nlinarith [hNball x hx,hNball y hy]

end GeneralMultibrot.UnboundedCopyChartTransfer
