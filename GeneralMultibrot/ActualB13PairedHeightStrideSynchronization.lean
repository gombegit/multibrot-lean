/- The two actual towers choose the same ordinary radii, fixed
before calibrated chart construction. The small physical height
fits BOTH native prescribed-path thresholds and the already
reserved root radius. A single sufficiently large stride then
works in both physical towers, not depth-dependent. -/
module
public import GeneralMultibrot.ActualB13SideHeightMargins
public import GeneralMultibrot.ActualB13PairedHighCutoffBeforeCharts
@[expose] public section
noncomputable section
open Set Metric Topology Complex Real
open GeneralMultibrot GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_paired_side_height_choice
    {yA yB θA θB Rcap:ℝ}(hyA:0<yA)(hyB:0<yB)(hθA:0<θA)(hθB:0<θB)
    (hCap:1<Rcap):
    ∃s:ℝ,0<s∧5*s≤yA∧5*s≤yB∧5*s<θA∧5*s<θB∧heightRadius (6*s)<Rcap:=by
  let s:=min (min (yA/10) (yB/10))
    (min (min (θA/10) (θB/10)) (Real.log Rcap/(24*π)))
  have hs:0<s:=lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min (by positivity) (by positivity)) (by positivity [Real.log_pos hCap]))
  have hA:s≤yA/10:=(min_le_left _ _).trans (min_le_left _ _)
  have hB:s≤yB/10:=(min_le_left _ _).trans (min_le_right _ _)
  have hθ1:s≤θA/10:=(min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hθ2:s≤θB/10:=(min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hR:s≤Real.log Rcap/(24*π):=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨s,hs,by linarith,by linarith,by linarith,by linarith,?_⟩
  unfold heightRadius
  rw[←Real.exp_log (zero_lt_one.trans hCap)]
  apply Real.exp_lt_exp.2
  have H:=(le_div_iff₀ (by positivity : 0<24*π)).1 hR
  nlinarith [Real.log_pos hCap,Real.pi_pos]

/-- Common final-hole coefficient after genuine last-metric and
geometry thresholds from both towers have been selected. -/
theorem actual_paired_side_hole_coefficient
    {cA cB γA γB r Rχ Λ L:ℝ}(hcA:0<cA)(hcB:0<cB)(hγA:0<γA)(hγB:0<γB)
    (hr:0<r):
    ∃c₁:ℝ,0<c₁∧c₁≤cA∧c₁≤cB∧2*r*c₁≤γA∧2*r*c₁≤γB∧
      r*c₁≤Real.exp (-(2*π*roundEnergyBound (Rχ/(Λ*r)) L+1))/2:=by
  let e:=Real.exp (-(2*π*roundEnergyBound (Rχ/(Λ*r)) L+1))
  let c₁:=min (min cA cB) (min (min (γA/(2*r)) (γB/(2*r))) (e/(2*r)))
  have he:0<e:=Real.exp_pos _
  have hc₁:0<c₁:=lt_min (lt_min hcA hcB)
    (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
  have hA:c₁≤cA:=(min_le_left _ _).trans (min_le_left _ _)
  have hB:c₁≤cB:=(min_le_left _ _).trans (min_le_right _ _)
  have hSA:c₁≤γA/(2*r):=(min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hSB:c₁≤γB/(2*r):=(min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hE:c₁≤e/(2*r):=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c₁,hc₁,hA,hB,?_,?_,?_⟩
  · simpa only[mul_comm c₁] using (le_div_iff₀ (by positivity : 0<2*r)).1 hSA
  · simpa only[mul_comm c₁] using (le_div_iff₀ (by positivity : 0<2*r)).1 hSB
  · have H:= (le_div_iff₀ (by positivity : 0<2*r)).1 hE
    dsimp[e] at H
    nlinarith

theorem actual_paired_side_stride_choice (lGeomA lGeomB lMetricA lMetricB:ℕ):
    ∃l:ℕ,0<l∧lGeomA≤l∧lGeomB≤l∧lMetricA≤l∧lMetricB≤l:=by
  let l:=max 1 (max (max lGeomA lGeomB) (max lMetricA lMetricB))
  have hPos:0<l:=Nat.zero_lt_one.trans_le (le_max_left _ _)
  exact ⟨l,hPos,(le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
