/-
SPDX-License-Identifier: Apache-2.0
Actual primitive center divider with two genuine external rays, both
of exact phase period p. The physical Julia cut is used to find
two different accesses, rather than assuming a characteristic portrait.
-/
module
public import GeneralMultibrot.CenterPrimitiveAttachment
public import GeneralMultibrot.ActualCutPointTwoRays
public import GeneralMultibrot.ActualFiniteLandingPortrait
public import GeneralMultibrot.RepellingAccessFinish

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveRegulatedTopology
open GeneralMultibrot.CenterPrimitiveAttachment GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.CenterFatouNull GeneralMultibrot.CenterDynamicalLC
open GeneralMultibrot.CenterInternalFixedMarks GeneralMultibrot.CenterExactMarkRayPeriod
open GeneralMultibrot.ActualCutPointTwoRays GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.RepellingAccessibility
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.CenterUniformExpansion GeneralMultibrot.FatouComponentCover

namespace GeneralMultibrot.CenterPrimitiveRayDivider
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

/-- TRUE primitive-center ray witness for the periodic parameter-ray
census: two distinct external phases of exact p, landing at one genuine
repelling phase boundary point of exact period p. -/
theorem actual_primitive_ray_divider {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p)
    (M : MarkedCoordinates d p c)
    (hDisj : ∀ i<p,∀ j<p,i≠j→Disjoint (closure (U d c i)) (closure (U d c j))) (hp : 2≤p) :
    ∃ q∈frontier (U d c 1),ExactPeriodicPoint d c q p ∧ 1<‖cycleMultiplier d c q p‖ ∧
      ∃ a b : ℝ,a<b ∧ b<a+1 ∧ a∈landingAngles d hd c q ∧ b∈landingAngles d hd c q ∧
        phaseAngle a≠phaseAngle b ∧ phaseAngle a^(d^p)=phaseAngle a ∧ phaseAngle b^(d^p)=phaseAngle b ∧
        (∀ n : ℕ,0<n→phaseAngle a^(d^n)=phaseAngle a→p∣n) ∧
        (∀ n : ℕ,0<n→phaseAngle b^(d^n)=phaseAngle b→p∣n) := by
  obtain ⟨q,hq,hqp,hqRep,hqS,hqSep⟩ := actual_primitive_dividing_exact hd hc M hDisj hp
  have hqJ := fatou_frontier_in_julia hd (compU hd hc 1) hq
  have hcM := (center_finite_interiority hd hc).2.2
  let K := filledJuliaSet d c
  have hqK : q∈K := by
    change q∈filledJuliaSet d c
    rw [←(isClosed_filledJuliaSet hd c).closure_eq]
    exact hqJ.1
  have h0q : (0:ℂ)∈K\{q} := ⟨zeroFill hd hc,fun h=>hqJ.2 (h ▸ zInt hd hc 0)⟩
  have h1q : Z d c 1∈K\{q} := ⟨zFill hd hc 1,fun h=>hqJ.2 (h ▸ zInt hd hc 1)⟩
  have hNotConn : ¬IsPreconnected (K\{q}) := by
    intro h
    exact hqSep (h.subset_connectedComponentIn h0q Subset.rfl h1q)
  obtain ⟨a,b,hab,hba,ha,hb,hne⟩ := actual_cutpoint_has_two_rays hd hcM hqK hNotConn
  obtain ⟨u,hu,⟨n,hn,hnper⟩,huL⟩ := repelling_periodic_ray_accessible hd hqp.1 (globalChart d hd) hcM hqp.periodic.2 hqRep
  have hμ : cycleMultiplier d c q p≠0 := norm_pos_iff.1 (zero_lt_one.trans hqRep)
  have haper := periodic_anchor_forces_every_landing_phase hd hcM hqp hμ hn hu (norm_phaseAngle a) huL ha hnper
  have hbper := periodic_anchor_forces_every_landing_phase hd hcM hqp hμ hn hu (norm_phaseAngle b) huL hb hnper
  have hqFix : q∈phaseBoundaryFixed d p c 1 := ⟨hq,hqp.periodic.2⟩
  obtain ⟨hpa,hdvdA⟩ := center_exact_fixed_mark_angle_period hd hc 1 (by omega) hqFix hqp ha hn haper
  obtain ⟨hpb,hdvdB⟩ := center_exact_fixed_mark_angle_period hd hc 1 (by omega) hqFix hqp hb hn hbper
  exact ⟨q,hq,hqp,hqRep,a,b,hab,hba,ha,hb,hne,hpa,hpb,hdvdA,hdvdB⟩

end
end GeneralMultibrot.CenterPrimitiveRayDivider
