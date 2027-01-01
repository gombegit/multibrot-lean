/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Crosscut.Inside
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
public import GeneralMultibrot.TauCeti.Topology.ClusterSet
public import GeneralMultibrot.TauCeti.Topology.JordanCurve.Basic
import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Area
import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Crosscut.Basic
import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Crosscut.SmallEnclosure
import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Inverse.Function
import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Domain
import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.LocallyConnectedBoundary
import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization
import GeneralMultibrot.TauCeti.Analysis.Normed.Module.Ball.Cut
import GeneralMultibrot.TauCeti.Topology.MetricSpace.Cut
import GeneralMultibrot.TauCeti.Topology.UniformlyLocallyConnected

public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.CaratheodoryContinuity

-- Restore Tau Ceti package default; the enclosing project sets it to false.
set_option autoImplicit true

/-! Remaining declarations from the same pinned Carathéodory source.
The exact first four declarations are already in CaratheodoryContinuity;
this module imports them to avoid duplicate definitions. All theorem proofs
in the retained suffix are verbatim. -/

public section

open Bornology Complex Filter Metric Set Topology

namespace TauCeti

variable {f : ℂ → ℂ} {c ζ : ℂ} {r : ℝ}

/-- **Carathéodory's continuity theorem, as a characterization.** A holomorphic injection of a disc
onto a bounded region extends continuously to the closed disc if and only if the boundary of the
region is locally connected. -/
theorem exists_continuousOn_closedBall_eqOn_iff_locallyConnectedSpace_frontier
    (hf : DifferentiableOn ℂ f (ball c r)) (hinj : InjOn f (ball c r))
    (hb : IsBounded (f '' ball c r)) :
    (∃ F : ℂ → ℂ, ContinuousOn F (closedBall c r) ∧ EqOn F f (ball c r)) ↔
      LocallyConnectedSpace (frontier (f '' ball c r)) := by
  -- a degenerate disc is empty and its closed disc has at most one point
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr, image_empty, frontier_empty]
    exact iff_of_true ⟨f, (subsingleton_closedBall c hr).continuousOn f, by simp⟩ inferInstance
  -- necessity: the continuous extension carries the locally connected circle onto the boundary
  refine ⟨fun ⟨F, hFc, hFf⟩ => ?_, fun _ =>
    exists_continuousOn_closedBall_eqOn_of_locallyConnectedSpace_frontier hf hinj hb⟩
  exact (isJordanDomain_ball c hr).locallyConnectedSpace_frontier_image hf hinj
    (by rwa [closure_ball c hr.ne']) hFf

/-! ## The Riemann-map form -/

/-- **A bounded simply connected domain with locally connected boundary is the image of the disc
under a holomorphic bijection continuous up to the closed disc, sending the centre to any
prescribed point of the domain.** No hypothesis that `Ω ≠ ℂ` is needed, `ℂ` being unbounded. -/
theorem exists_continuousOn_closedBall_bijOn_ball_of_locallyConnectedSpace_frontier_of_mem
    {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω) (hΩb : IsBounded Ω)
    [LocallyConnectedSpace (frontier Ω)] {p : ℂ} (hp : p ∈ Ω) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall 0 1) ∧ DifferentiableOn ℂ g (ball 0 1) ∧
      BijOn g (ball 0 1) Ω ∧ g 0 = p := by
  -- Extend the inverse of the Riemann map `Ω → ball 0 1` normalized at `p`; the extension agrees
  -- with it on the open disc, so it keeps the holomorphy, the bijectivity onto `Ω` and the value
  -- `p` at the centre.
  have hΩne : Ω ≠ univ := by
    rintro rfl
    exact NormedSpace.unbounded_univ ℝ ℂ hΩb
  obtain ⟨φ, hφ⟩ := exists_isNormalizedRiemannMapOn hΩo hΩs hΩne hp
  -- Dot notation would resolve to `Function.invFunOn`; name the lemma explicitly.
  have hgd := DifferentiableOn.invFunOn hφ.differentiableOn hΩo hφ.injOn
  rw [hφ.image_eq] at hgd
  have hgbij : BijOn (Function.invFunOn φ Ω) (ball 0 1) Ω :=
    BijOn.symm hφ.bijOn.invOn_invFunOn.symm hφ.bijOn
  have hg0 : Function.invFunOn φ Ω 0 = p :=
    hφ.injOn (hgbij.mapsTo (mem_ball_self one_pos)) hp
      (by rw [hφ.map_base]; exact hφ.bijOn.surjOn.rightInvOn_invFunOn (mem_ball_self one_pos))
  have himg : Function.invFunOn φ Ω '' ball 0 1 = Ω := hgbij.image_eq
  have hb : IsBounded (Function.invFunOn φ Ω '' ball 0 1) := by rw [himg]; exact hΩb
  have : LocallyConnectedSpace (frontier (Function.invFunOn φ Ω '' ball 0 1)) := by
    rw [himg]; infer_instance
  obtain ⟨G, hGc, hGeq⟩ :=
    exists_continuousOn_closedBall_eqOn_of_locallyConnectedSpace_frontier hgd
      hgbij.injOn hb
  exact ⟨G, hGc, hgd.congr fun _ hz => hGeq hz, hgbij.congr fun _ hz => (hGeq hz).symm,
    (hGeq (mem_ball_self one_pos)).trans hg0⟩

/-- **A bounded simply connected domain with locally connected boundary is the image of the disc
under a holomorphic bijection continuous up to the closed disc.** No hypothesis that `Ω ≠ ℂ` is
needed, `ℂ` being unbounded. -/
theorem exists_continuousOn_closedBall_bijOn_ball_of_locallyConnectedSpace_frontier {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω) (hΩb : IsBounded Ω)
    [LocallyConnectedSpace (frontier Ω)] :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall 0 1) ∧ DifferentiableOn ℂ g (ball 0 1) ∧
      BijOn g (ball 0 1) Ω :=
  have ⟨_, hp⟩ := hΩs.isPathConnected.nonempty
  have ⟨g, hgc, hgd, hgbij, _⟩ :=
    exists_continuousOn_closedBall_bijOn_ball_of_locallyConnectedSpace_frontier_of_mem hΩo hΩs
      hΩb hp
  ⟨g, hgc, hgd, hgbij⟩

/-- **A bounded Jordan domain is the image of the disc under a holomorphic bijection continuous up
to the closed disc.** This is the form the Carathéodory boundary correspondence for Jordan domains
is stated in, minus the injectivity of the boundary values. -/
theorem exists_continuousOn_closedBall_bijOn_ball_of_isJordanCurve_frontier {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : IsBounded Ω)
    (hΩJ : IsJordanCurve (frontier Ω)) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall 0 1) ∧ DifferentiableOn ℂ g (ball 0 1) ∧
      BijOn g (ball 0 1) Ω :=
  haveI := hΩJ.locallyConnectedSpace
  exists_continuousOn_closedBall_bijOn_ball_of_locallyConnectedSpace_frontier hΩo
    (IsJordanDomain.mk hΩo hΩc hΩb hΩJ).isSimplyConnected hΩb

end TauCeti


-- NOTICE OF MODIFICATION: Modified for this Multibrot formalization. See ported/CHANGES.md.
