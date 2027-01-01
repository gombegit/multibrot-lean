/- Uniform size input for the actual bounded native integer
correction: this is the real marked child hole from the retained
axis tower, not an arbitrary normalized model hole. The finite
relative-period envelope is chosen once, before all stages. -/
module
public import GeneralMultibrot.ActualB13RetainedB8CrossTower
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_retained_uniform_child_hole_diameter
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    (V:RetainedB8Tower T hc Hphys m H C):
    ∃δ:ℝ,0<δ∧∀n i (j:Fin (T.q n)),
      δ≤Metric.diam ((V.W n i).D.ψ '' ((V.W n i).A.H '' T.K (n+1) (T.child n i j))) :=by
  obtain ⟨δ,_,_,hδ,_,_,hEnv⟩:=actual_positive_finite_scale_envelope (relativeIndex T 0)
    (fun j=>(V.scales j).δ) (fun j=>(V.scales j).HOuter) (fun j=>(V.scales j).Cr)
    (fun j=>(V.scales j).δpos) (fun j=>(V.scales j).HOuterpos) (fun j=>(V.scales j).Crpos)
  refine ⟨δ,hδ,?_⟩
  intro n i j
  exact (hEnv (relativeIndex T n)).1.trans ((V.full n i).data.outer.hSize j)

end GeneralMultibrot.ActualNormalizedFilledEnd
