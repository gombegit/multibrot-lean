/- Uniform true QC extension of every noncollapsed bounded analytic
disk embedding, by one compact normal-family argument. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformAnalyticSew
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.ActualPrimitiveUniformAnalyticSew
open GeneralMultibrot.ActualUniformGRDiskExtension
namespace GeneralMultibrot.ActualPrimitiveUniformDiskTube
set_option maxHeartbeats 2200000
/-- Uniform actual whole-plane QC extension of all noncollapsed
univalent disk embeddings with common strict image bound. -/
theorem actual_uniform_disk_tube_family {r ρ₀ ρ δ c:ℝ}(hr:1<r)
    (hρ₀:0≤ρ₀)(hρ₀ρ:ρ₀<ρ)(hc:0<c)(hcρ:c<ρ)(hδ:0<δ):
    ∃Δ:ℝ,1≤Δ∧∀m:ℂ→ℂ,DifferentiableOn ℂ m (ball (0:ℂ) r)→
      InjOn m (ball (0:ℂ) r)→(∀z∈ball (0:ℂ) r,‖m z‖≤ρ₀)→δ≤‖deriv m 0‖→
      ∃Ω:ℂ→ℂ,∃β:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic Ω β∧β.K≤Δ∧
        (∀z:ℂ,‖z‖≤c→Ω z=m (z/(c:ℂ)))∧
        (∀z:ℂ,ρ≤‖z‖→Ω z=z):=by
  classical
  let Good(Δ:ℝ)(m:ℂ→ℂ):Prop:=∃Ω:ℂ→ℂ,∃β:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic Ω β∧β.K≤Δ∧
        (∀z:ℂ,‖z‖≤c→Ω z=m (z/(c:ℂ)))∧
        (∀z:ℂ,ρ≤‖z‖→Ω z=z)
  change ∃Δ:ℝ,1≤Δ∧∀m:ℂ→ℂ,DifferentiableOn ℂ m (ball (0:ℂ) r)→
      InjOn m (ball (0:ℂ) r)→(∀z∈ball (0:ℂ) r,‖m z‖≤ρ₀)→δ≤‖deriv m 0‖→Good Δ m
  by_contra! hn
  have hBad(j:ℕ):∃m:ℂ→ℂ,DifferentiableOn ℂ m (ball (0:ℂ) r)∧
      InjOn m (ball (0:ℂ) r)∧(∀z∈ball (0:ℂ) r,‖m z‖≤ρ₀)∧δ≤‖deriv m 0‖∧¬Good ((j:ℝ)+1) m:=
    hn ((j:ℝ)+1) (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  choose m hm him hbm hδm hBad' using hBad
  let l:Ultrafilter ℕ:=Ultrafilter.of atTop
  have hl:(l:Filter ℕ)≤atTop:=Ultrafilter.of_le atTop
  obtain ⟨m₀,m₀d,m₀i,hConv,hB⟩:=actual_bounded_univalent_disk_limit l (by linarith) hδ
    (Filter.Eventually.of_forall fun j=>⟨hm j,him j,hbm j,hδm j⟩)
  have hm₀:MapsTo m₀ (ball (0:ℂ) r) (ball 0 ρ):=fun z hz=>mem_ball_zero_iff.2 ((hB z hz).trans_lt hρ₀ρ)
  obtain ⟨r₁,hr₁,ε,hε,Δ,hΔ,hTube⟩:=actual_local_uniform_analytic_disk_tubing hr hc hcρ m₀d m₀i hm₀
  have hsub:closedBall (0:ℂ) r₁⊆ball 0 r:=closedBall_subset_ball hr₁.2
  have hUni:= (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hConv _ hsub (isCompact_closedBall _ _)
  have hDuni:= (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1
    (hConv.deriv (Filter.Eventually.of_forall hm) isOpen_ball) _ hsub (isCompact_closedBall _ _)
  obtain ⟨N,hN⟩:=exists_nat_gt Δ
  have hEventually:∀ᶠ j:ℕ in l,Δ≤(j:ℝ)+1:=by
    filter_upwards [(eventually_ge_atTop N).filter_mono hl] with j hj
    have hNat:(N:ℝ)≤j:=by exact_mod_cast hj
    linarith
  obtain ⟨j,⟨hj,hj'⟩,hJ⟩:=(((Metric.tendstoUniformlyOn_iff.1 hUni) ε hε).and
    ((Metric.tendstoUniformlyOn_iff.1 hDuni) ε hε) |>.and hEventually).exists
  obtain ⟨Ω,β,hΩ,hK,hRest⟩:=hTube (m j) (hm j) (fun w hw=>by
    have h1:=hj w hw
    have h2:=hj' w hw
    rw [dist_comm,dist_eq_norm] at h1 h2
    exact ⟨h1.le,h2.le⟩)
  exact hBad' j ⟨Ω,β,hΩ,hK.trans hJ,hRest⟩

end GeneralMultibrot.ActualPrimitiveUniformDiskTube
