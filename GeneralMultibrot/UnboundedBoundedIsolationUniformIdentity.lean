/-
Private GeneralMultibrot research development.
The fixed-disk uniform identity conclusion of source Step B,
using actual bounded normalized return families and Montel.
-/
module
public import GeneralMultibrot.UnboundedBoundedIsolationIdentity

@[expose] public section
noncomputable section
open Set Filter Function Topology Metric Complex
namespace GeneralMultibrot.UnboundedBoundedIsolationUniformIdentity
open GeneralMultibrot.Levin GeneralMultibrot.RayNormalFamily
open UnboundedNearNeutralExtraction UnboundedBoundedIsolationCoefficients UnboundedBoundedIsolationIdentity

/-- On a genuine common holomorphic bounded disk, the actual
local identity extraction implies locally uniform identity on
the entire disk. This removes the potentially varying radius
from the ultrafilter-based Step B conclusion. -/
theorem bounded_IdAt_spread {ι : Type*} {𝒰 : Ultrafilter ι} {F : ι→ℂ→ℂ}
    {ρ B : ℝ} (hρ : 0<ρ) (hA : ∀ n,DifferentiableOn ℂ (F n) (ball 0 ρ))
    (hB : ∀ n,∀ x∈ball (0:ℂ) ρ,‖F n x‖≤B)
    (hId : IdAt (𝒰 : Filter ι) F 0) :
    TendstoLocallyUniformlyOn F id 𝒰 (ball (0:ℂ) ρ) := by
  obtain ⟨g,hg,hlim⟩ := montel (𝒰:=𝒰) (isOpen_ball (x:=(0:ℂ)) (ε:=ρ)) (F:=F) (by
    intro x hx
    obtain ⟨r,hr,hSub⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
    exact ⟨r,hr,B,Eventually.of_forall fun n=>⟨(hA n).mono hSub,fun w hw=>hB n w (hSub hw)⟩⟩)
  obtain ⟨r,hr,hId'⟩ := hId
  have hEq : g=ᶠ[𝓝 (0:ℂ)] id := by
    filter_upwards [ball_mem_nhds (0:ℂ) (lt_min hr hρ)] with x hx
    have hxρ : x∈ball (0:ℂ) ρ := ball_subset_ball (min_le_right _ _) hx
    have hxr : x∈ball (0:ℂ) r := ball_subset_ball (min_le_left _ _) hx
    have hFtox : Tendsto (fun n=>F n x) 𝒰 (𝓝 x) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hId' (ε/2) (half_pos hε)] with n hn
      rw [dist_eq_norm]
      exact (hn x hxr).trans_lt (by linarith)
    exact tendsto_nhds_unique (hlim.tendsto_at hxρ) hFtox
  have hGA : AnalyticOnNhd ℂ g (ball (0:ℂ) ρ) := fun x hx=>hg.analyticAt (isOpen_ball.mem_nhds hx)
  have hOn := hGA.eqOn_of_preconnected_of_eventuallyEq (fun x _=>analyticAt_id)
    ((convex_ball (0:ℂ) ρ).isPreconnected) (mem_ball_self hρ) hEq
  exact hlim.congr_right hOn

theorem actual_bounded_isolation_locallyUniform_identity
    {ι : Type*} {𝒰 : Ultrafilter ι} {d : ℕ} (hd : 2≤d)
    (p : ι→ℕ) (c z : ι→ℂ) (hp : ∀ n,ExactPeriodicPoint d (c n) (z n) (p n))
    (hm0 : ∀ n,cycleMultiplier d (c n) (z n) (p n)≠0)
    (hμ : Tendsto (fun n=>cycleMultiplier d (c n) (z n) (p n)) 𝒰 (𝓝 1))
    (A : ∀ n,InvariantCycleData d (p n) (c n) (z n))
    (s : ι→ℕ→ℝ) {ρ C : ℝ} (hρ : 0<ρ) (hC : 1≤C)
    (hG : ∀ n,BoundedPhaseTransport d (p n) (c n) (z n) (s n) ρ C) :
    TendstoLocallyUniformlyOn (fun n=>normalizedPartial d (c n) (z n) (s n) (p n))
      id (𝒰 : Filter ι) (ball (0:ℂ) ρ) := by
  have hId := actual_bounded_isolation_identity hd p c z hp hm0 hμ A s hρ hC hG
  refine bounded_IdAt_spread hρ (fun n x _=>(normalizedPartial_analytic ((hG n).pos _ le_rfl).ne' x
    (d:=d) (c:=c n) (z:=z n)).differentiableAt.differentiableWithinAt)
    (B:=C*ρ) ?_ hId
  intro n x hx
  exact ((normalizedPartial_control (hG n) (i:=p n) le_rfl hx).2).trans
    (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hx).le (by linarith))

/-- Fixed positive radius, not an index-dependent radius:
along any filter whose multipliers tend to one the true closest
phase return converges uniformly on the closed half disk. -/
theorem actual_bounded_isolation_fixed_disk_identity
    {ι : Type*} {l : Filter ι} {d : ℕ} (hd : 2≤d)
    (p : ι→ℕ) (c z : ι→ℂ) (hp : ∀ n,ExactPeriodicPoint d (c n) (z n) (p n))
    (hm0 : ∀ n,cycleMultiplier d (c n) (z n) (p n)≠0)
    (hμ : Tendsto (fun n=>cycleMultiplier d (c n) (z n) (p n)) l (𝓝 1))
    (A : ∀ n,InvariantCycleData d (p n) (c n) (z n))
    (s : ι→ℕ→ℝ) {ρ C : ℝ} (hρ : 0<ρ) (hC : 1≤C)
    (hG : ∀ n,BoundedPhaseTransport d (p n) (c n) (z n) (s n) ρ C) :
    ∀ ε>0,∀ᶠ n in l,∀ x∈closedBall (0:ℂ) (ρ/2),
      ‖normalizedPartial d (c n) (z n) (s n) (p n) x-x‖≤ε := by
  intro ε hε
  apply Filter.mem_iff_ultrafilter.2
  intro 𝒰 h𝒰
  have hL := actual_bounded_isolation_locallyUniform_identity (𝒰:=𝒰) hd p c z hp hm0
    (hμ.mono_left h𝒰) A s hρ hC hG
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall (0:ℂ) (ρ/2))).1
    (hL.mono (closedBall_subset_ball (by linarith : ρ/2<ρ)))
  have hh := Metric.tendstoUniformlyOn_iff.1 hu ε hε
  exact hh.mono fun n hn x hx=>by
    rw [norm_sub_rev]
    simpa only [id_eq,dist_eq_norm] using (hn x hx).le

end GeneralMultibrot.UnboundedBoundedIsolationUniformIdentity
