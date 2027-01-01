/- Actual nested child-flower diameter is bounded below relative to
its own physical parent if the parent's real peripheral widths are
bounded. Every child contains both a true critical and true repelling
point of the bounded next return. -/
module
public import GeneralMultibrot.ActualPhaseAChildCriticalPoints
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualShortestPortraitSector
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_PhaseA_child_diameter_lower {d p q r b:ℕ}(hd:2≤d)(hq:0<q)(hr:2≤r)(hqb:q≤b)
    {c y:ℂ}(hc:c∈RepellingInfinite d)
    (hy:ExactPeriodicPoint d c y (p*q)){X:Set ℂ}
    (L:LittleReturn d c (p*q))(Lnext:LittleReturn d c ((p*q)*r))
    (G:ReturnGeom L)(Gnext:ReturnGeom Lnext)
    (St:CellSystem hd c 1 L X)
    (N:CellSystem hd c 1 Lnext (X∪range (fun i:Fin (p*q)=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnext⊆littleFill L)
    (k:Fin (p*q)):
    let i:Fin p:=⟨k.val%p,by
      have hp:0<p:=Nat.pos_of_ne_zero (fun H=>by simpa [H] using k.isLt)
      exact Nat.mod_lt _ hp⟩
    let K:=actualFlower L i
    let Y:=actualFlower Lnext k
    ∀{U:Set ℂ}{ε R:ℝ},0<ε→0<R→IsBounded K→K.Nontrivial→
      MapsTo ((criticalIter d c)^[p]) K K→
      (∀z∈K,∀t∈K,∀w∉U,dist z t*ε≤dist z w)→
      (∀z:ℂ,∀s:ℝ,0<s→K⊆closedBall z s→∀w∈U,dist ((criticalIter d c)^[p] w) z≤s*R)→
      let C:=max 1 (16*R/ε)
      let t₀:=ε/(64*C^b)
      min t₀ (t₀^2/R)*Metric.diam K≤Metric.diam Y:=by
  intro i K Y U ε R he hR hK hKn hInv hSep hBound C t₀
  let f:=criticalIter d c
  let F:=f^[p]
  obtain ⟨hNPer,hNVal⟩:=actual_next_state_anchor hd hr hy L Lnext St N
  have hGeo:=actual_state_next_flowers hd hr hc hy (show (0:ℝ)<1 by norm_num) L Lnext G Gnext St N hSub k
  have hYK:Y⊆K:=actual_child_flower_parent_inclusion L Lnext k hGeo.2.2.2.1
  let a:=f^[k.val] N.y
  have ha:a∈Y:=hGeo.2.2.1
  obtain ⟨z,hz,hCrit⟩:=actual_flower_contains_critical_return hd (by omega:0<r) Lnext Gnext k
  have hP:ExactPeriodicPoint d c a (p*q):=exact_periodic_shift hNPer k.val
  have hRep:1<‖deriv (F^[q]) a‖:=by
    rw [show F^[q]=f^[p*q] from (iterate_mul f p q).symm,
      show f^[p*q]=((criticalIter d c)^[p*q]) from rfl,deriv_iterate_eq_cycleMultiplier]
    exact hc.2.1 _ _ hP.periodic
  have hCrit':deriv (F^[q]) z=0:=by
    rw [show F^[q]=f^[p*q] from (iterate_mul f p q).symm]
    exact hCrit
  have hGap:=actual_relative_critical_repelling_gap (LittleCycleDynamics.iterate_holo d c p)
    hK hKn hInv he hR hSep hBound hq hqb (hYK ha) (hYK hz) hRep hCrit'
  exact hGap.trans (Metric.dist_le_diam_of_mem hGeo.1.isBounded ha hz)

end GeneralMultibrot.ActualCircleEnergySeparation
