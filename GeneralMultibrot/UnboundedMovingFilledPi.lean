/- The physical Π region for all conformal unit marks: the designated
root lower-defect estimate is retained and extra co-roots are excluded
for navigation only. -/
module
public import GeneralMultibrot.UnboundedMovingActualSatFunction
public import GeneralMultibrot.UnboundedMovingActualPi
public import GeneralMultibrot.UnboundedActualParentCapMark
@[expose] public section
noncomputable section
open Set Metric Filter Topology Complex Function
open GeneralMultibrot.UnboundedMovingActualSatFunction GeneralMultibrot.UnboundedMovingMarkedLog
open GeneralMultibrot.UnboundedParentLocalInverse GeneralMultibrot.UnboundedParameterChart
open GeneralMultibrot.UnboundedMovingActualPi
namespace GeneralMultibrot.UnboundedMovingFilledPi
set_option maxHeartbeats 1000000

/-- True uniform physical defect and navigation domain on the same
all-degree Π region. -/
theorem actual_filled_pi_deficit {d:ℕ}(hd:2≤d){e e' C cV:ℝ}(he:0<e)(he':0<e')(hee:e'≤e)(hC:1≤C)(hV:0<cV):
    ∃ a:ℝ,0<a∧a≤1/4∧a≤e'/2∧
    ∀ p k:ℕ,2≤k→∀ζ:ℂ,‖ζ‖=1→∀Ψ Z B:ℂ→ℂ,MarkLog d p k e C ζ Ψ Z B→
    (∀w:ℂ,‖w‖≤1→cV*(1-w.re)≤(Z w).re)→∀η:ℂ,‖η‖=1→∀δ:ℝ,0<δ→δ≤1→
    (∀u:ℂ,u^1=1→δ≤‖η-u‖)→∀w∈Pi 1 a η δ,
    ‖w‖<1+e'/2∧(∀u:ℂ,u^1=1→δ/4≤‖w-u‖)∧
      a*δ^2/(k:ℝ)≤1-(‖cycleMultiplier d (Ψ w) (B w) p‖^k)⁻¹:=by
  obtain ⟨c8,hc8,hc8e,hDef⟩:=buffered_deficit hd he hC hV
  let a:=min c8 (min (1/4:ℝ) (e'/2))
  have ha:0<a:=by unfold a;positivity
  have ha8:a≤c8:=min_le_left _ _
  have ha1:a≤1/4:=(min_le_right _ _).trans (min_le_left _ _)
  have hae:a≤e'/2:=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨a,ha,ha1,hae,?_⟩
  intro p k hk ζ hζ Ψ Z B hM hLower η hη δ hδ hδ1 hsep w hw
  have hb:=Pi_bounds hη ha ha1 hae he' hδ hδ1 hsep hw
  have hsep1:δ≤‖1-η‖:=by rw [norm_sub_rev];exact hsep 1 (one_pow _)
  have hwOld:(‖w‖<1∧δ/4≤‖1-w‖)∨w∈ball η (c8*δ^2):=by
    rcases hw with h|h
    · exact Or.inl ⟨h.1,by rw [norm_sub_rev];exact h.2 1 (one_pow _)⟩
    · exact Or.inr (ball_subset_ball (by gcongr) h)
  have hh:=(hDef p k hk ζ hζ Ψ Z B hM hLower η hη δ hδ hδ1 hsep1 w hwOld).2.2
  refine ⟨hb.1,hb.2,?_⟩
  exact (show a*δ^2/(k:ℝ)≤c8*δ^2/k by gcongr).trans hh

end GeneralMultibrot.UnboundedMovingFilledPi
