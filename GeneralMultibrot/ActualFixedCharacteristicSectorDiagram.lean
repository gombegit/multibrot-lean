/-
Actual fixed satellite characteristic sector diagram, including the
uniqueness of the complementary inverse sheet at the fixed dividing
point. A lift carrying material in the critical gap must use a distinct
one of the d actual preimage vertices; this is the finite attachment
count interface, with exact physical sectors.
-/
module
public import GeneralMultibrot.ActualFixedNoncriticalGaps
@[expose] public section
open Set Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualFixedCriticalSector GeneralMultibrot.ActualFixedNoncriticalGaps
open GeneralMultibrot.RayPullbackLanding
open GeneralMultibrot.ActualLandingPhasePeriod
noncomputable section
namespace GeneralMultibrot.ActualFixedCharacteristicSectorDiagram
set_option maxHeartbeats 1000000

/-- A pair of actual inverse sector angles with the same first image
phase and same width at a noncritical fixed b differs by exactly one
common turn. Hence the actual sectors (not only their phase labels)
coincide. -/
theorem actual_inverse_gap_sheet_at_fixed_unique {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈multibrotSet d) (hμ:cycleMultiplier d c b 1≠0)
    {P Q α β:ℝ} (hP:P∈landingAngles d hd c b) (hα:α∈landingAngles d hd c b)
    (he:(phaseAngle P)^d=(phaseAngle α)^d) (hLen:Q-P=β-α) :
    gapSector hd c b P Q=gapSector hd c b α β := by
  have he' := landing_power_injective hd (globalChart d hd) hc hμ
    (norm_phaseAngle P) (norm_phaseAngle α) hP hα (by simpa only [pow_one] using he)
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.mp he'
  have hQ:Q=β+(k:ℝ) := by linarith
  rw [hk,hQ,gapSector_int_shift]

/-- A genuine complementary inverse sheet containing material of
the critical open gap cannot be attached at the fixed divider itself. -/
theorem actual_critical_material_inverse_vertex_ne_fixed {d:ℕ} (hd:2≤d)
    {c b x:ℂ} (hc:c∈multibrotSet d) (hμ:cycleMultiplier d c b 1≠0)
    {P Q α β:ℝ}
    (hP:P∈landingAngles d hd c x) (hα:α∈landingAngles d hd c b)
    (he:(phaseAngle P)^d=(phaseAngle α)^d) (hLen:Q-P=β-α)
    (hSheet:gapSector hd c b α β=(closure (gapSector hd c b β (α+1)))ᶜ)
    (hMat:(gapSector hd c x P Q∩gapSector hd c b β (α+1)).Nonempty) :
    x≠b := by
  intro hx
  subst x
  have hEq:=actual_inverse_gap_sheet_at_fixed_unique hd hc hμ hP hα he hLen
  obtain ⟨z,hzP,hzC⟩:=hMat
  rw [hEq,hSheet] at hzP
  exact hzP (subset_closure hzC)

/-- Complete actual degree-d fixed dividing portrait critical and
noncritical sector map, derived from the actual selected characteristic
pair. -/
theorem actual_fixed_portrait_sector_diagram {d:ℕ} (hd:2≤d)
    {c b:ℂ} (hc:c∈multibrotSet d) (hFix:criticalIter d c b=b)
    (hRep:1<‖cycleMultiplier d c b 1‖)
    {A B:ℝ} (hG:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1)
    (hcS:c∈gapSector hd c b A B) :
    ∃ α β:ℝ,NextGap (landingAngles d hd c b) β (α+1) ∧ β<α+1 ∧ α<β ∧
      1/(d:ℝ)<α+1-β ∧ β-α=(A+1-B)/(d:ℝ) ∧
      (phaseAngle β)^d=phaseAngle A ∧ (phaseAngle (α+1))^d=phaseAngle B ∧
      (0:ℂ)∈gapSector hd c b β (α+1) ∧
      gapSector hd c b α β=(closure (gapSector hd c b β (α+1)))ᶜ ∧
      BijOn (criticalIter d c) (gapSector hd c b α β) (gapSector hd c b B (A+1)) ∧
      ∀ x y:ℝ,NextGap (landingAngles d hd c b) x y→y<x+1→phaseAngle x≠phaseAngle β→
        y-x<1/(d:ℝ) ∧ ∃ X Y:ℝ,NextGap (landingAngles d hd c b) X Y ∧ Y<X+1 ∧
          Y-X=(d:ℝ)*(y-x) ∧ (phaseAngle x)^d=phaseAngle X ∧ (phaseAngle y)^d=phaseAngle Y ∧
          c∉gapSector hd c b X Y ∧
          BijOn (criticalIter d c) (gapSector hd c b x y) (gapSector hd c b X Y) := by
  obtain ⟨α,β,hC,hβ1,hαβ,hBig,hLen,hβ,hα,h0,hSheet,hBij⟩ :=
    actual_fixed_critical_gap_of_characteristic hd hc hFix hRep hG hB1 hcS
  refine ⟨α,β,hC,hβ1,hαβ,hBig,hLen,hβ,hα,h0,hSheet,hBij,?_⟩
  intro x y hXY hy1 hxNe
  exact actual_noncritical_consecutive_gap_map hd hc hFix hRep hG hB1 hcS hC hBig hβ hXY hy1 hxNe

end GeneralMultibrot.ActualFixedCharacteristicSectorDiagram
