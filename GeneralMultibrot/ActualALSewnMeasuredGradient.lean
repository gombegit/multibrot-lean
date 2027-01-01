/- Recovery reconstruction: actual measured repeated-sheet gradient,
defined on the identical physical partial-flow field. Local source
holomorphy suffices. Exact transverse mass transfer includes arbitrary
sets in the deck-crossing inequality. -/
module
public import GeneralMultibrot.ActualALPartialLiteralGradient
public import GeneralMultibrot.ActualALSewnMeasuredUpperFlow
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.PrimitiveCountablePhysicalCoverCharts
open GeneralMultibrot.PrimitiveVerticalInitialSamples GeneralMultibrot.PrimitiveMeasurableLiftPatching
open GeneralMultibrot.PrimitiveIndexedLiftField
open GeneralMultibrot.ActualALIndexedPartialLift GeneralMultibrot.ActualALSewnMeasuredUpperFlow
open GeneralMultibrot.ActualPrimitiveFiniteLiftFlow GeneralMultibrot.ActualPrimitiveLiftFlowMeasureTransport
open GeneralMultibrot.PrimitiveActualGradientTransport GeneralMultibrot.PrimitiveActualLiteralGradient
open GeneralMultibrot.ActualALPartialLiteralGradient GeneralMultibrot.PrimitiveFiniteFlowCoarea
namespace GeneralMultibrot.ActualALSewnMeasuredGradient
set_option maxHeartbeats 3000000
variable {m e N:ℕ}{X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}{f:ℂ→ℂ}{D E:Set ℂ}
variable (L:∀i,MarkedInitialLift (X i) (q i) f D)(hE:IsOpen E)
variable {S:Type}[TopologicalSpace S][PolishSpace S][MeasurableSpace S][BorelSpace S]
variable {F:S→E}(hF:IsCoveringMap F)
variable (T:ℕ→Chart F e)(hT:∀z:E,∃k,z∈(T k).U)
variable (η:Fin N≃Fin m×Fin e)
variable {G:ℂ→ℂ}(hG:DifferentiableOn ℂ G E)
variable (π:S→ℂ)(hπ:∀z,π z=G (F z))
variable (hπc:Continuous π)(hLoc:∀z:S,∃O∈𝓝 z,InjOn π O)
variable (hReg:∀z:E,deriv G z.val≠0)
variable {AS:Measure S}(hA:∀B,MeasurableSet B→AS B=∫⁻z,((B∩π⁻¹'{z}).encard:ℝ≥0∞))
variable (hqI:∀i,InjOn (q i) (Bx (X i)))
variable (hqD:∀i j,i≠j→Disjoint (q i '' Bx (X i)) (q j '' Bx (X j)))
variable {J:Set (Fin m×ℝ)}(hJ:MeasurableSet J)
def actualCoord: J×Fin e→Fin N×ℝ:=actualUpCoord η (Equiv.refl J)
include hJ in
theorem actual_coordinate_embed:MeasurableEmbedding (actualCoord η (J:=J)):=by
  letI : StandardBorelSpace J := hJ.standardBorel
  apply (actual_up_coord_measurable η (Equiv.refl J) measurable_id).measurableEmbedding
  intro a b hab
  have he:= (mergeEquiv η).injective hab
  exact Prod.ext (Subtype.ext (Prod.mk.inj he).1) (Prod.mk.inj he).2
include hJ in
theorem actual_coordinate_mass:
    Measure.map (actualCoord η (J:=J)) (((lm X).comap (Subtype.val:J→Fin m×ℝ)).prod (Measure.count:Measure (Fin e)))=(lm (repeatedWidth X η)).restrict (range (actualCoord η (J:=J))):=
  actual_up_coord_mass_exact X η hJ (Equiv.refl J) measurable_id Measure.map_id

def sourceCoordinate (k:Fin N):ℂ→ℂ:=(L (η k).1).endpoint
def sourceChart (k:Fin N):Set ℂ:=(L (η k).1).Good∩(sourceCoordinate L η k)⁻¹'E
include hE in
theorem actual_source_chart_open(k:Fin N):IsOpen (sourceChart (E:=E) L η k):=
  (L (η k).1).actual_partial_lift_open_holomorphic.2.2.1.continuousOn.isOpen_inter_preimage
    (L (η k).1).actual_partial_lift_open_holomorphic.1 hE
theorem actual_source_chart_hol(k:Fin N):DifferentiableOn ℂ (sourceCoordinate L η k) (sourceChart (E:=E) L η k):=
  (L (η k).1).actual_partial_lift_open_holomorphic.2.2.1.mono inter_subset_left
theorem actual_source_chart_maps(k:Fin N):MapsTo (sourceCoordinate L η k) (sourceChart (E:=E) L η k) E:=
  fun _ hz=>hz.2
include hqI in
theorem actual_source_chart_inj(k:Fin N):InjOn (sourceCoordinate L η k) (sourceChart (E:=E) L η k):=by
  intro z hz w hw he
  let A:=L (η k).1
  have hA:=A.actual_partial_lift_open_holomorphic
  exact hqI (η k).1 (hA.2.1 hz.1) (hA.2.1 hw.1)
    ((hA.2.2.2.2 z hz.1).symm.trans ((congrArg f he).trans (hA.2.2.2.2 w hw.1)))
theorem actual_source_chart_coordinate(z:((Fin N×ℝ)×ℝ))(hz:z∈upDomain (E:=E) L η):
    coord z∈sourceChart (E:=E) L η z.1.1:=
  initial_domain_sub L (η z.1.1).1 hz
def ugrad(z₀:S)(A:Set (J×Fin e)):S→ℝ≥0∞:=
  partialLiteralGrad (upLift L hF T hT η) z₀ (sourceCoordinate L η) G (actualCoord η '' A)
include hE hG hπ hπc hReg hLoc hA hqI hqD hJ in
theorem actual_ugrad_energy(z₀:S)(A:Set (J×Fin e))(hAm:MeasurableSet A):
    Measurable (ugrad L hF T hT η (G:=G) z₀ A)∧
    ∫⁻z,(ugrad L hF T hT η (G:=G) z₀ A z)^2 ∂AS≤(((lm X).comap (Subtype.val:J→Fin m×ℝ)).prod (Measure.count:Measure (Fin e))) A:=by
  have hImg:MeasurableSet (actualCoord η '' A):=(actual_coordinate_embed η hJ).measurableSet_image.2 hAm
  have he:=actual_partial_literal_gradient_energy (actual_up_domain_measurable L hE η)
    (upLift L hF T hT η) (actual_up_lift_measurable L hE hF T hT η)
    (actual_up_lift_injective L hF T hT η hqI hqD) z₀ (repeatedWidth X η)
    (sourceCoordinate L η) G hE hG hπc (continuous_subtypeVal.comp hF.continuous)
    hπ (fun z=>hReg (F z)) hLoc hA (sourceChart (E:=E) L η)
    (actual_source_chart_open L hE η) (actual_source_chart_hol L η) (actual_source_chart_inj L η hqI)
    (actual_source_chart_maps L η) (actual_source_chart_coordinate L η) (actual_up_box L η)
    (actual_up_source_coordinate L hF T hT η) (actualCoord η '' A) hImg
  have hM:=actual_image_mass (actualCoord η) (actual_coordinate_embed η hJ) (actual_coordinate_mass (X:=X) η hJ) A
  exact ⟨he.1,he.2.trans_eq hM⟩
include hReg in
theorem actual_ugrad_coarea(z₀:S)(A B:Set (J×Fin e))(hAm:MeasurableSet A)(hBm:MeasurableSet B)
    (γ:S≃ₜ S)(hγ:∀z,π (γ z)=π z):
    ((((lm X).comap (Subtype.val:J→Fin m×ℝ)).prod (Measure.count:Measure (Fin e))).prod (((lm X).comap (Subtype.val:J→Fin m×ℝ)).prod (Measure.count:Measure (Fin e)))) {z|z.1∈A∧z.2∈B∧∃t∈udom (E:=E) L z.1,∃v∈udom (E:=E) L z.2,
      (upperFlow L hE hF T hT η hG π hπ hπc hLoc hA hqI hqD hJ z₀).pos (z.1,t)=
        γ ((upperFlow L hE hF T hT η hG π hπ hπc hLoc hA hqI hqD hJ z₀).pos (z.2,v))}≤
      ∫⁻z,ugrad L hF T hT η (G:=G) z₀ A z*ugrad L hF T hT η (G:=G) z₀ B (γ.symm z) ∂AS:=by
  let qc:=actualCoord η (J:=J)
  let pos₀:=ActualPrimitiveFiniteLiftFlow.pos (upLift L hF T hT η) z₀
  let dom₀:=rowDom (upDomain (E:=E) L η)
  letI : IsFiniteMeasure ((lm X).comap (Subtype.val:J→Fin m×ℝ)):=GeneralMultibrot.FoliatedRectangleFlow.finite_comap hJ
  have hImg:MeasurableSet (qc '' A):=(actual_coordinate_embed η hJ).measurableSet_image.2 hAm
  have hImg':MeasurableSet (qc '' B):=(actual_coordinate_embed η hJ).measurableSet_image.2 hBm
  have hOuter:=actual_pull_crossing_le qc (actual_coordinate_embed η hJ) (actual_coordinate_mass (X:=X) η hJ)
    pos₀ dom₀ γ.toMeasurableEquiv A B
  have hEnergy:=actual_partial_literal_crossing (actual_up_domain_measurable L hE η)
    (upLift L hF T hT η) (actual_up_lift_measurable L hE hF T hT η)
    (actual_up_lift_injective L hF T hT η hqI hqD) z₀ (repeatedWidth X η)
    (sourceCoordinate L η) G hE hG hπc (continuous_subtypeVal.comp hF.continuous)
    hπ (fun z=>hReg (F z)) hLoc hA (sourceChart (E:=E) L η)
    (actual_source_chart_open L hE η) (actual_source_chart_hol L η) (actual_source_chart_inj L η hqI)
    (actual_source_chart_maps L η) (actual_source_chart_coordinate L η) (actual_up_box L η)
    (actual_up_source_coordinate L hF T hT η) (qc '' A) (qc '' B) hImg hImg' γ hγ
  have hEq(ℓ:J×Fin e):udom (E:=E) L ℓ=pullDom qc dom₀ ℓ:=by
    ext t
    exact (actual_up_domain_iff L η ℓ t).symm
  have hL:(fun z:(J×Fin e)×ℝ=>(upperFlow L hE hF T hT η hG π hπ hπc hLoc hA hqI hqD hJ z₀).pos z)=pullPos qc pos₀:=rfl
  simp_rw[hEq,hL]
  exact hOuter.trans hEnergy
end GeneralMultibrot.ActualALSewnMeasuredGradient
