module

public import GeneralMultibrot.Base
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section

open Set Filter Topology Metric

namespace GeneralMultibrot

/-- The ambient complex plane has a basis of connected open balls. -/
theorem complex_locallyConnected : LocallyConnectedSpace ℂ := by
  refine locallyConnectedSpace_iff_connected_subsets.2 ?_
  intro z U hU
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨Metric.ball z ε, Metric.ball_mem_nhds z hε, isPreconnected_ball, hsub⟩

/-- Degree zero: the critical orbit is bounded for every complex parameter. -/
theorem multibrot_zero_locallyConnected : LocallyConnectedSpace (multibrotSet 0) := by
  rw [multibrotSet_zero]
  let _ : LocallyConnectedSpace ℂ := complex_locallyConnected
  exact isOpen_univ.locallyConnectedSpace

/-- Degree one: the critical orbit is bounded only for parameter zero. -/
theorem multibrot_one_locallyConnected : LocallyConnectedSpace (multibrotSet 1) := by
  rw [multibrotSet_one]
  let _ : Subsingleton ({0} : Set ℂ) := ⟨fun a b => by
    apply Subtype.ext
    have ha : a.1 = 0 := Set.mem_singleton_iff.mp a.2
    have hb : b.1 = 0 := Set.mem_singleton_iff.mp b.2
    exact ha.trans hb.symm⟩
  infer_instance

end GeneralMultibrot
