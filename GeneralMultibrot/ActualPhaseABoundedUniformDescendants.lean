/- All genuine bounded relative periods share one uniform finite
nesting depth for actual diameter shrink and actual ordinary collar
inclusion. This is the physical B9 metric package with the exact
marked CellSystem/width tower premise, not an abstract packing law. -/
module
public import GeneralMultibrot.ActualPhaseABoundedDescendantMetrics
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualPhaseABoundedMetricTower
set_option maxHeartbeats 3800000

theorem actual_PhaseA_uniform_bounded_residue_geometry {d b:ℕ}(hd:2≤d)(hb:2≤b)
    {B L:ℝ}(hB:0<B)(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃δ R₀ γ:ℝ,0<δ∧1<R₀∧0<γ∧∀{τ R₁ S₁:ℝ},0<τ→1<R₁→1<S₁→
      ∃k:ℕ,0<k∧∀{c:ℂ}(hc:c∈RepellingInfinite d)(T:Tower hd c b B),
      ∃M:Metrics T δ R₀ γ,∀l≥k,∀n (a:Fin (T.p (n+l))),
        T.K (n+l) a⊆T.K n (T.residue n l a 0)∧
        δ^l*Metric.diam (T.K n (T.residue n l a 0))≤Metric.diam (T.K (n+l) a)∧
        Metric.diam (T.K (n+l) a)<τ*Metric.diam (T.K n (T.residue n l a 0))∧
        roundInside (T.K (n+l) a) (T.θ (n+l) a) S₁⊆
          roundInside (T.K n (T.residue n l a 0)) (T.θ n (T.residue n l a 0)) R₁∧
        ∀a':Fin (T.p (n+l)),a≠a'→
          Disjoint (roundInside (T.K (n+l) a) (T.θ (n+l) a) R₀)
            (roundInside (T.K (n+l) a') (T.θ (n+l) a') R₀)∧
          ∀x∈T.K (n+l) a,∀y∈T.K (n+l) a',
            γ*(δ^l*Metric.diam (T.K n (T.residue n l a 0)))≤dist x y:=by
  obtain ⟨δ,R₀,γ,hδ,hR₀,hγ,hMetrics⟩:=actual_PhaseA_bounded_tower_metrics hd hb hB hL0 hL
  refine ⟨δ,R₀,γ,hδ,hR₀,hγ,?_⟩
  intro τ R₁ S₁ hτ hR₁ hS₁
  let ε:=Real.exp (-(2*π*roundEnergyBound R₁ L+1))
  let τ':=min τ (ε/(4*S₁))
  have hε:0<ε:=Real.exp_pos _
  have hτ':0<τ':=lt_min hτ (by positivity)
  obtain ⟨k,hk⟩:=exists_nat_gt ((1+3/(γ*δ*τ'))^2)
  have hk0:0<k:=by
    by_contra! hn
    have he:k=0:=by omega
    rw[he,Nat.cast_zero] at hk
    exact (not_lt_of_ge (sq_nonneg _)) hk
  refine ⟨k,hk0,?_⟩
  intro c hc T
  obtain ⟨M⟩:=hMetrics hc T
  refine ⟨M,?_⟩
  intro l hl n a
  have hl0:0<l:=hk0.trans_le hl
  have hLen:(1+3/(γ*δ*τ'))^2<(l:ℝ):=hk.trans_le (by exact_mod_cast hl)
  obtain ⟨hNest,hLower⟩:=M.actual_residue_descendant_nesting hδ.le n l a
  have hShrink:=M.actual_residue_descendant_diameter_shrink hc hδ hγ hτ' hLen n a
  have hA:=T.flower_geometry hc n (T.residue n l a 0)
  have hD:=T.flower_geometry hc (n+l) a
  have hAD:0<Metric.diam (T.K n (T.residue n l a 0)):=Metric.diam_pos hA.2.2.2 hA.1.isBounded
  have hShrink₀:Metric.diam (T.K (n+l) a)<τ*Metric.diam (T.K n (T.residue n l a 0)):=
    hShrink.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hAD.le)
  have hSmall:Metric.diam (T.K (n+l) a)*S₁<Metric.diam (T.K n (T.residue n l a 0))*ε/2:=by
    have HH:=hShrink.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hAD.le)
    have H:=mul_lt_mul_of_pos_right HH (zero_lt_one.trans hS₁)
    have he:ε/(4*S₁)*Metric.diam (T.K n (T.residue n l a 0))*S₁=
        Metric.diam (T.K n (T.residue n l a 0))*ε/4:=by
      field_simp [ne_of_gt (zero_lt_one.trans hS₁)] <;>ring
    rw[he] at H
    nlinarith [mul_pos hAD hε]
  have hCollar:=actual_round_nested_disk_inclusion hA.1 hA.2.1 hA.2.2.2 hD.1 hD.2.2.2
    hNest (T.exterior n (T.residue n l a 0)) (T.exterior (n+l) a) hR₁ hS₁ hL0 hL hSmall
  refine ⟨hNest,hLower,hShrink₀,hCollar,?_⟩
  intro a' hne
  exact ⟨M.positive_level_collars (by omega:0<n+l) hne,
    fun x hx y hy=>M.actual_residue_descendants_separated hδ.le hγ.le hl0 n hne hx hy⟩

end GeneralMultibrot.ActualPhaseABoundedMetricTower
