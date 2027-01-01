/- The true fixed dividing vertex is separated in each actual
child's ordinary exterior coordinate, with constants independent
of absolute period and continuum shape. -/
module
public import GeneralMultibrot.ActualPhaseAChildCycle
public import GeneralMultibrot.ActualPhaseARoundReturnGeometry
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_PhaseA_fixed_anchor_child_gap {d p q r:ℕ}(hd:2≤d)(hq:2≤q)(hr:2≤r)
    {c y:ℂ}(hc:c∈RepellingInfinite d)
    (hy:ExactPeriodicPoint d c y (p*q)){X:Set ℂ}
    (L:LittleReturn d c (p*q))(Lnext:LittleReturn d c ((p*q)*r))
    (G:ReturnGeom L)(Gnext:ReturnGeom Lnext)
    (St:CellSystem hd c 1 L X)
    (N:CellSystem hd c 1 Lnext (X∪range (fun i:Fin (p*q)=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnext⊆littleFill L)(i:Fin p):
    let K:=actualFlower L i
    let Y:Fin q→Set ℂ:=fun j=>actualFlower Lnext (childPhase i j)
    ∀{U:Set ℂ}{D:Fin q→Set ℂ}{φK θK:ℂ→ℂ}{φ θ:Fin q→ℂ→ℂ},
    IsCompact K → K.Nontrivial →
    ExteriorPair K φK θK → (∀j,ExteriorPair (Y j) (φ j) (θ j)) →
    ∀{Rparent Rchild R δ:ℝ},1<Rparent → 1<Rchild → 0<R → 0<δ →
    (∀j,δ*Metric.diam K≤Metric.diam (Y j)) →
    roundInside K θK Rparent⊆U →
    (∀j,roundInside (Y j) (θ j) Rchild⊆D j) →
    Pairwise (Disjoint on D) →
    (∀z:ℂ,∀s:ℝ,0<s → K⊆closedBall z s → ∀w∈U,dist ((criticalIter d c)^[p] w) z≤s*R) →
    ∀{R₀ ρ:ℝ},1<R₀ → R₀<Rparent → 1<ρ → ρ<R₀ → ρ<Rchild →
    ∀{m:ℕ},0<m → max 2 (32*R/δ)≤R₀^m → ρ^m<Rchild →
    ∀j:Fin q,∀z:ℂ,(criticalIter d c)^[p] z=z → z∉Y j∧ρ≤‖θ j z‖:=by
  intro K Y U D φK θK φ θ hK hKn EK E Rparent Rchild R δ hRp hRc hR hδ
    hD hU hIn hDis hBound R₀ ρ hR₀ hR₀p hρ hρ₀ hρC m hm hM hρP
  have hGeo:=actual_state_next_flowers hd hr hc hy (show (0:ℝ)<1 by norm_num) L Lnext G Gnext St N hSub
  have hYK:∀j:Fin q,Y j⊆K:=by
    intro j
    apply (hGeo (childPhase i j)).2.2.2.1.trans
    intro z hz
    exact mem_iUnion.2 ⟨j,hz⟩
  have hNext:∀j:Fin q,∃k≠j,MapsTo ((criticalIter d c)^[p]) (Y j) (Y k):=
    fun j=>actual_phase_child_cycle hq (by omega:0<r) Lnext i j
  exact actual_uniform_fixed_all_children_exterior_gap hK hKn
    (fun j=>(hGeo (childPhase i j)).1)
    (fun j=>⟨_,(hGeo (childPhase i j)).2.2.1⟩)
    hYK EK E (LittleCycleDynamics.iterate_holo d c p) hNext hRp hRc hR hδ
    hD hU hIn hDis hBound hR₀ hR₀p hρ hρ₀ hρC hm hM hρP

end GeneralMultibrot.ActualCircleEnergySeparation
