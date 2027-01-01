/-
Weak maximum principle for continuous real functions on closure of a
bounded planar domain that are locally real parts of holomorphic
functions. This is all the harmonic theory needed for exact little-fill
equality by a true annular separator.
-/
module
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
@[expose] public section
open Set Filter Topology Metric Function Complex
namespace GeneralMultibrot.LocalRealMaximum
set_option maxHeartbeats 1000000

/-- A real function has local holomorphic real-part charts. -/
def LocalRealPartOn (u : ℂ→ℝ) (D : Set ℂ) : Prop :=
  ∀ z∈D,∃ O : Set ℂ,IsOpen O ∧ z∈O ∧ O⊆D ∧
    ∃ f : ℂ→ℂ,DifferentiableOn ℂ f O ∧ ∀ w∈O,u w=(f w).re

/-- Weak maximum principle without a global conjugate or any boundary
regularity assumption. Interior maximum sets are open by taking the
exponential of a local conjugate, and closed by continuity. -/
theorem localRealPart_le_on_closure {u : ℂ→ℝ} {D : Set ℂ}
    (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    (hu : ContinuousOn u (closure D)) (hLoc : LocalRealPartOn u D)
    {C : ℝ} (hFr : ∀ z∈frontier D,u z≤C) :
    ∀ z∈closure D,u z≤C := by
  intro z hz
  by_contra! hn
  have hComp := hDb.isCompact_closure
  obtain ⟨x,hx,hMax⟩ := hComp.exists_isMaxOn ⟨z,hz⟩ hu
  have hC : C<u x := lt_of_lt_of_le hn (hMax hz)
  let S : Set ℂ := closure D ∩ u ⁻¹' {u x}
  have hScl : IsClosed S := hu.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  have hxS : x∈S := ⟨hx,rfl⟩
  have hSD : S⊆D := by
    intro y hy
    by_contra hny
    have hyFr : y∈frontier D := by rw [hDo.frontier_eq]; exact ⟨hy.1,hny⟩
    have hyEq : u y=u x := hy.2
    exact (not_le_of_gt hC) (hyEq ▸ hFr y hyFr)
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨O,hOo,hyO,hOD,f,hfd,hEq⟩ := hLoc y (hSD hy)
    let g := fun w=>Complex.exp (f w)
    have hgd : DifferentiableOn ℂ g O := Complex.differentiable_exp.comp_differentiableOn hfd
    obtain ⟨r,hr,hrO⟩ := Metric.mem_nhds_iff.mp (hOo.mem_nhds hyO)
    have hgy : IsMaxOn (norm ∘ g) (ball y r) y := by
      intro w hw
      change ‖Complex.exp (f w)‖≤‖Complex.exp (f y)‖
      rw [Complex.norm_exp,Complex.norm_exp,← hEq w (hrO hw),← hEq y hyO,Real.exp_le_exp]
      have hyEq : u y=u x := hy.2
      rw [hyEq]
      exact hMax (subset_closure (hOD (hrO hw)))
    have hConst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
      (convex_ball y r).isPreconnected isOpen_ball (hgd.mono hrO) (mem_ball_self hr) hgy
    refine Filter.mem_of_superset (ball_mem_nhds y hr) ?_
    intro w hw
    have he : ‖Complex.exp (f w)‖=‖Complex.exp (f y)‖ := hConst hw
    rw [Complex.norm_exp,Complex.norm_exp,Real.exp_eq_exp,← hEq w (hrO hw),← hEq y hyO] at he
    refine ⟨subset_closure (hOD (hrO hw)),?_⟩
    exact he.trans hy.2
  rcases isClopen_iff.mp ⟨hScl,hSo⟩ with he|he
  · exact (show x∉(∅:Set ℂ) from notMem_empty x) (he ▸ hxS)
  · have hs := (show S⊆closure D from inter_subset_left)
    rw [he] at hs
    exact hComp.ne_univ (univ_subset_iff.mp hs)

end GeneralMultibrot.LocalRealMaximum
