/- The actual Phase A host captures the entire true old phase
punctured at its sole old divider. Closed-cut geometry and actual
filled intersection justify using this OPEN physical host in
the reference path split, not merely its closure. -/
module
public import GeneralMultibrot.ActualPhaseANestedRefinement
public import GeneralMultibrot.ActualDLBetaWindowHost
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.CutTopology
open GeneralMultibrot.ActualDLBetaWindowHost
namespace GeneralMultibrot.ActualDLStateHostMaterial
set_option maxHeartbeats 1100000

/-- Actual old host phase puncture containment. -/
theorem actual_state_punctured_phase_in_host {d p:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈RepellingInfinite d){H:ℝ}(hH:0<H){X:Set ℂ}
    (L:LittleReturn d c p)(S:CellSystem hd c H L X)(i:Fin p):
    ((criticalIter d c)^[i.val+1] ''littleFill L)\{(criticalIter d c)^[i.val] S.y}⊆cell d hd c X H (S.sample i):=by
  let K:=(criticalIter d c)^[i.val+1] ''littleFill L
  have hp:0<p:=by have:=i.isLt;omega
  have hK:K⊆filledJuliaSet d c:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=hz
    have hwK:w∈filledJuliaSet d c:=littleCycle_subset_filled hp L (mem_littleCycle.2 ⟨0,hp,w,hw,by simp⟩)
    have hMap:MapsTo (criticalIter d c) (filledJuliaSet d c) (filledJuliaSet d c):=fun z hz=>by
      change z∈(criticalIter d c)⁻¹'filledJuliaSet d c;rw[preimage_filledJuliaSet hd];exact hz
    exact (hMap.iterate _) hwK
  have hRep:∀x∈X,∃n,ExactPeriodicPoint d c x n∧1<‖cycleMultiplier d c x n‖:=by
    intro x hx
    obtain ⟨n,_,hEx⟩:=S.oldPeriods x hx
    exact ⟨n,hEx,hc.2.1 _ _ hEx.periodic⟩
  have hPh:∀x∈X,(phases d hd c x).Nonempty:=by
    intro x hx;obtain ⟨n,hEx,hμ⟩:=hRep x hx
    exact (full_phases_finite_nonempty hd hc.1 hEx hμ).2
  have hCut:= (truncatedCuts_closed_connected hd hc.1 S.oldFinite hRep hH).1
  have hCl:=closure_comp hCut (S.sample i)
  intro z hz
  have hzCl:=S.capture i hz.1
  rcases hCl hzCl with hzHost|hzCut
  · exact hzHost
  · have hzX:z∈X:=by
      rcases hzCut with h|h
      · exact oldCuts_filled_inter hd hc.1 hPh ▸ (show z∈filledJuliaSet d c∩oldCuts d hd c X from ⟨hK hz.1,h⟩)
      · have hG:=greenPotential_zero_of_mem_filled hd (hK hz.1)
        change H≤greenPotential d c z at h;rw[hG] at h
        exact False.elim (not_le_of_gt hH h)
    exact False.elim (hz.2 (mem_singleton_iff.1 (S.contact i ▸ (show z∈X∩K from ⟨hzX,hz.1⟩))))

end GeneralMultibrot.ActualDLStateHostMaterial
