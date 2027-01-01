/- Exact physical frame area through the true covering projection into
an open planar regular target. Area is literal sheet counting over
Lebesgue measure, so the finite real QR flow can act on this same
surface without any global MRMT. -/
module
public import GeneralMultibrot.GaloisMeasure
public import GeneralMultibrot.ActualPrimitivePseudoFiniteFactorCover
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.GaloisMeasure
namespace GeneralMultibrot.ActualPrimitivePseudoPhysicalFrameArea
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {S:Type}[TopologicalSpace S][PolishSpace S][MeasurableSpace S][BorelSpace S]
variable {X:Set ℂ}(hX:IsOpen X){g:S→X}(cov:IsCoveringMap g)

include cov in
/-- The complex coordinate of the target is literal subtype inclusion. -/
theorem actual_physical_projection_locally_injective:
    ∀z:S,∃O∈𝓝 z,InjOn (fun w:S=>(g w:ℂ)) O:=by
  intro z
  obtain ⟨O,hOo,hzO,hI⟩:=cov.isLocalHomeomorph.isLocallyInjective z
  exact ⟨O,hOo.mem_nhds hzO,fun _ ha _ hb he=>hI ha hb (Subtype.ext he)⟩

def physicalArea:Measure S:=coverArea cov ((volume:Measure ℂ).comap Subtype.val)

include hX in
theorem actual_physical_frame_area_apply {B:Set S}(hB:MeasurableSet B):
    physicalArea cov B=∫⁻y:ℂ,((B∩(fun w:S=>(g w:ℂ))⁻¹'{y}).encard:ℝ≥0∞):=by
  rw[physicalArea,coverArea_apply cov _ hB]
  let G:=fun w:S=>(g w:ℂ)
  let r:ℂ→ℝ≥0∞:=fun y=>((B∩G⁻¹'{y}).encard:ℝ≥0∞)
  have hFib(y:X):B∩g⁻¹'{y}=B∩G⁻¹'{(y:ℂ)}:=by
    ext z;constructor
    · rintro ⟨hz,he⟩;exact ⟨hz,congrArg Subtype.val (mem_singleton_iff.1 he)⟩
    · rintro ⟨hz,he⟩;exact ⟨hz,Subtype.ext (mem_singleton_iff.1 he)⟩
  have hEq:(fun y:X=>((B∩g⁻¹'{y}).encard:ℝ≥0∞))=fun y:X=>r y:=by
    funext y;rw[hFib]
  rw[hEq,lintegral_subtype_comap hX.measurableSet r,←lintegral_indicator hX.measurableSet]
  apply lintegral_congr
  intro y
  by_cases hy:y∈X
  · rw[indicator_of_mem hy]
  · have he:B∩G⁻¹'{y}=∅:=by
      apply eq_empty_iff_forall_notMem.2
      intro z hz
      exact hy ((mem_singleton_iff.1 hz.2) ▸ (g z).property)
    rw[indicator_of_notMem hy]
    change 0 = ((B∩G⁻¹'{y}).encard:ℝ≥0∞)
    rw[he]; simp

include hX in
/-- Exact physical push-forward, with the actual finite covering fiber cardinal. -/
theorem actual_physical_frame_area_push [PathConnectedSpace X](x₀:X)[Finite (g⁻¹'{x₀})]:
    Measure.map (fun z:S=>(g z:ℂ)) (physicalArea cov)=
      (Nat.card (g⁻¹'{x₀}):ℝ≥0∞) • (volume:Measure ℂ).restrict X:=by
  change Measure.map (Subtype.val∘g) (coverArea cov ((volume:Measure ℂ).comap Subtype.val))=_
  rw[←Measure.map_map measurable_subtype_coe cov.continuous.measurable,
    map_coverArea_eq_degree cov _ x₀,Measure.map_smul,map_comap_subtype_coe hX.measurableSet]
  exact measurable_subtype_coe.aemeasurable
end GeneralMultibrot.ActualPrimitivePseudoPhysicalFrameArea
