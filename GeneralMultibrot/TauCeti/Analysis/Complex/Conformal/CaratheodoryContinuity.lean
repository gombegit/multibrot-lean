/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Crosscut.Inside
public import GeneralMultibrot.TauCeti.Topology.ClusterSet
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Area
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Crosscut.Basic
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Crosscut.SmallEnclosure
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.Ball.Cut
public import GeneralMultibrot.TauCeti.Topology.MetricSpace.Cut
public import GeneralMultibrot.TauCeti.Topology.UniformlyLocallyConnected

/-! Exact first four Carathéodory continuity theorem declarations from the pinned
Tau Ceti source, excluding later Jordan-domain results. Imports restricted to
these declarations; mathematical proofs and namespace unchanged. -/

public section

open Bornology Complex Filter Metric Set Topology

namespace TauCeti

variable {f : ℂ → ℂ} {c ζ : ℂ} {r : ℝ}

/-! ## The crosscut neighbourhoods have small images -/

/-- **The image of a crosscut neighbourhood can be made arbitrarily small.** Let `f` be holomorphic
and injective on `ball c r`, with bounded image whose boundary is locally connected, and let `ζ`
lie on the bounding circle. For every `ε > 0` there is a crosscut radius `ρ > 0` with

> `Metric.diam (f '' (ball c r ∩ ball ζ ρ)) ≤ ε`. -/
theorem exists_diam_image_ball_inter_ball_le_of_locallyConnectedSpace_frontier
    (hf : DifferentiableOn ℂ f (ball c r)) (hinj : InjOn f (ball c r))
    (hb : IsBounded (f '' ball c r)) [LocallyConnectedSpace (frontier (f '' ball c r))]
    (hζ : dist ζ c = r) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, diam (f '' (ball c r ∩ ball ζ ρ)) ≤ ε := by
  -- a degenerate disc is empty
  rcases (dist_nonneg.trans_eq hζ).eq_or_lt with rfl | hr
  · exact ⟨1, one_pos, by simp [hε.le]⟩
  -- The enclosure theorem
  -- `image_inter_ball_subset_filledHull_of_diam_lt_of_isPreconnected_sdiff_singleton` needs a
  -- compact enclosing set that stays preconnected minus a point, which
  -- `exists_isCompact_superset_image_ball_inter_sphere_diam_le` supplies; connectedness of both
  -- cut sides and a far side wider than the enclosing set are discharged here.
  -- the image of the disc has two distinct points, so the far side does not degenerate
  have hhalf : (0 : ℝ) < r / 2 := by linarith
  have hc : c ∈ ball c r := mem_ball_self hr
  have hc' : c + ((r / 2 : ℝ) : ℂ) ∈ ball c r := by
    simp only [mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hhalf]
    linarith
  have hne : c ≠ c + ((r / 2 : ℝ) : ℂ) := by simp [hr.ne']
  have hζball : ζ ∉ ball c r := by simp [mem_ball, hζ]
  have hnontriv : (f '' (ball c r \ closedBall ζ 0)).Nontrivial := by
    rw [closedBall_zero, sdiff_singleton_eq_self hζball]
    exact ⟨_, mem_image_of_mem f hc, _, mem_image_of_mem f hc', fun h => hne (hinj hc hc' h)⟩
  obtain ⟨d, hd, ρ₀, hρ₀, hfar⟩ := exists_pos_forall_le_diam_image_sdiff_closedBall hnontriv hb
  -- a small enclosing set along the image crosscut, narrower than half the far-side width
  have hulc : IsUniformlyLocallyConnected (frontier (f '' ball c r)) :=
    (isCompact_of_isClosed_isBounded isClosed_frontier
      (hb.closure.subset frontier_subset_closure)).isUniformlyLocallyConnected
  obtain ⟨ρ, hρmem, hρr, K, hK, hγK, hKsub, hKp, hdiamK⟩ :=
    exists_isCompact_superset_image_ball_inter_sphere_diam_le hζ hr hf hinj
      (lintegral_enorm_deriv_sq_ne_top_of_isBounded
        (fun _ hz => hf.differentiableAt (isOpen_ball.mem_nhds hz))
        measurableSet_ball.nullMeasurableSet hinj hb)
      hulc (lt_min hε (half_pos hd)) hρ₀
  refine ⟨ρ, hρmem.1, ?_⟩
  have hKb : IsBounded K := hK.isBounded
  have hlt : diam K < diam (f '' (ball c r \ closedBall ζ ρ)) := by
    have h₁ : diam K ≤ d / 2 := hdiamK.trans (min_le_right _ _)
    have h₂ := hfar ρ hρmem.2.le
    linarith
  obtain ⟨z, hz⟩ := nonempty_ball_inter_sphere hζ hρmem.1 hρr
  have hAc : IsPreconnected (ball c r ∩ ball ζ ρ) :=
    (isConnected_ball_inter_ball hr hρmem.1
      (by rw [dist_comm, hζ]; linarith [hρmem.1])).isPreconnected
  have hBc : IsPreconnected (ball c r \ closedBall ζ ρ) :=
    (isConnected_ball_diff_closedBall hζ hρmem.1 hρr).isPreconnected
  calc diam (f '' (ball c r ∩ ball ζ ρ))
      ≤ diam K := diam_le_diam_of_subset_filledHull hKb
        (image_inter_ball_subset_filledHull_of_diam_lt_of_isPreconnected_sdiff_singleton
          isOpen_ball hρmem.1 hf hinj hAc hBc hK.isClosed hKb hγK hKsub hz (hKp z hz) hlt)
    _ ≤ ε := hdiamK.trans (min_le_left _ _)

/-! ## The boundary limit -/

/-- **Such a map has at most one cluster value at each point of the bounding circle.** Let `f` be
holomorphic and injective on `ball c r`, with bounded image whose boundary is locally connected.
Then the cluster set of `f` from inside the disc at any point `ζ` of the bounding circle is a
subsingleton. -/
theorem subsingleton_clusterSetOn_of_locallyConnectedSpace_frontier
    (hf : DifferentiableOn ℂ f (ball c r)) (hinj : InjOn f (ball c r))
    (hb : IsBounded (f '' ball c r)) [LocallyConnectedSpace (frontier (f '' ball c r))]
    (hζ : dist ζ c = r) :
    (clusterSetOn f (ball c r) ζ).Subsingleton := by
  -- Cauchy criterion: two points of a crosscut neighbourhood have images within its diameter of
  -- each other.
  refine subsingleton_clusterSetOn_of_forall_exists fun ε hε => ?_
  obtain ⟨ρ, hρ, hdiam⟩ :=
    exists_diam_image_ball_inter_ball_le_of_locallyConnectedSpace_frontier hf hinj hb hζ hε
  exact ⟨ρ, hρ, fun _ hx _ hy => (dist_le_diam_of_mem
    (hb.subset (image_mono inter_subset_left))
    (mem_image_of_mem f hx) (mem_image_of_mem f hy)).trans hdiam⟩

/-- **Such a map has a boundary limit at each point of the bounding circle.** The values of `f`
converge as the argument approaches `ζ` from inside the disc. This is the pointwise form of
`TauCeti.exists_continuousOn_closedBall_eqOn_of_locallyConnectedSpace_frontier`. -/
theorem exists_tendsto_nhdsWithin_of_locallyConnectedSpace_frontier
    (hf : DifferentiableOn ℂ f (ball c r)) (hinj : InjOn f (ball c r))
    (hb : IsBounded (f '' ball c r)) [LocallyConnectedSpace (frontier (f '' ball c r))]
    (hζ : dist ζ c = r) :
    ∃ v, Tendsto f (𝓝[ball c r] ζ) (𝓝 v) := by
  -- a degenerate disc is empty
  rcases (dist_nonneg.trans_eq hζ).eq_or_lt with rfl | hr
  · exact ⟨f ζ, by simp⟩
  -- the cluster set is a subsingleton, and nonempty since `f` maps into a compact closure
  exact exists_tendsto_of_clusterSetOn_subsingleton hb.isCompact_closure
    (fun w hw => subset_closure ⟨w, hw, rfl⟩)
    (by rw [closure_ball c hr.ne']; exact mem_closedBall.mpr hζ.le)
    (subsingleton_clusterSetOn_of_locallyConnectedSpace_frontier hf hinj hb hζ)

/-- **Carathéodory's continuity theorem.** A holomorphic injection of a disc onto a bounded region
whose boundary is locally connected extends continuously to the closed disc.

No injectivity is claimed for the extension on the circle, and none is needed for continuity. -/
theorem exists_continuousOn_closedBall_eqOn_of_locallyConnectedSpace_frontier
    (hf : DifferentiableOn ℂ f (ball c r)) (hinj : InjOn f (ball c r))
    (hb : IsBounded (f '' ball c r)) [LocallyConnectedSpace (frontier (f '' ball c r))] :
    ∃ F : ℂ → ℂ, ContinuousOn F (closedBall c r) ∧ EqOn F f (ball c r) := by
  -- a degenerate disc is empty and its closed disc has at most one point
  rcases le_or_gt r 0 with hr | hr
  · exact ⟨f, (subsingleton_closedBall c hr).continuousOn f, by simp [ball_eq_empty.2 hr]⟩
  -- every boundary cluster set is a subsingleton, as the extension theorem asks
  have h := exists_continuousOn_closure_eqOn_of_isBounded hf.continuousOn hb
    fun w hw => subsingleton_clusterSetOn_of_locallyConnectedSpace_frontier hf hinj hb
      (mem_sphere.mp (by rwa [frontier_ball c hr.ne'] at hw))
  rwa [closure_ball c hr.ne'] at h

end TauCeti


-- NOTICE OF MODIFICATION: Modified for this Multibrot formalization. See ported/CHANGES.md.
