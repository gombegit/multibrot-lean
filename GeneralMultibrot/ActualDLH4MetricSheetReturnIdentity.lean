/- The literal rectangle slide retains the selected physical inverse sheet
under the same marked positive return. No independent sheet rechoice,
deck-shift, or path-class substitution. Source candidate. -/
module
public import GeneralMultibrot.ActualDLH4LiteralPrescribedMetricRegistry
public import GeneralMultibrot.ActualDLH4PinnedReturnProperArc
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.ActualUntrimmedRectangleLift
open GeneralMultibrot.ActualProperMarkedCoverHomotopy
namespace GeneralMultibrot.ActualDLH4MetricSheetReturnIdentity

/-- Two full coordinate lifts sharing the actual measured point share the
literal physical sheet on the whole rectangle, even outside its trim. -/
theorem actual_H4_measured_return_full_sheet
    {A X Y:Set ℂ}{F k L T:ℂ→ℂ}
    (hA:IsPreconnected A)(Fm:MapsTo F X Y)(Fc:IsCoveringMap Fm.restrict)
    (hL:ContinuousOn L A)(hT:ContinuousOn T A)
    (hLm:MapsTo L A X)(hTm:MapsTo T A X)
    (hLrel:∀w∈A,F (L w)=k w)(hTrel:∀w∈A,F (T w)=k w)
    {u v:ℝ→ℂ}{t:ℝ}(hu:u t∈A)
    (hMeasured:v t=L (u t))(hReturn:v t=T (u t)):
    EqOn L T A:=
  actual_cover_lifts_eq_on_preconnected hA Fm Fc hL hT hLm hTm hLrel hTrel hu
    (hMeasured.symm.trans hReturn)

/-- The literal slide, not merely its endpoints, identifies the chosen
return-lifted physical reference with the measured star reference. -/
theorem actual_H4_measured_star_return
    {U V W:Type*}[TopologicalSpace U][TopologicalSpace V][TopologicalSpace W]
    [PreconnectedSpace U] {g:V→W}(hg:IsCoveringMap g)
    {L R:U→V}(hL:Continuous L)(hR:Continuous R)
    (hrel:∀u,g (L u)=g (R u)){u₀:U}(hbase:L u₀=R u₀):L=R:=
  hg.eq_of_comp_eq hL hR (funext hrel) u₀ hbase

/-- The chosen star section of the marked return is continuous over the
actual physical star chart; one anchor on the known inverse component
places its entire image in the SAME component. In particular the genuine
fixed center is its unique center, not some other physical inverse tip. -/
theorem actual_H4_same_star_center
    {B X Y W:Set ℂ}{F q L:ℂ→ℂ}
    (hB:IsPreconnected B)(hLm:MapsTo L B X)(hLc:ContinuousOn L B)
    (hRel:∀u∈B,F (L u)=q u)
    {u₀ u₁ z:ℂ}(hu₀:u₀∈B)(hu₁:u₁∈B)
    (hW:W=connectedComponentIn (X∩F⁻¹'(q '' B)) z)
    (hBase:L u₀∈W)(hzuniq:∀w∈W,F w=q u₁→w=z):
    (∀u∈B,L u∈W)∧L u₁=z:=by
  have hLsub:L '' B⊆X∩F⁻¹'(q '' B):=by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨hLm hu,⟨u,hu,(hRel u hu).symm⟩⟩
  have hC:IsPreconnected (L '' B):=hB.image L hLc
  have hComp:L '' B⊆connectedComponentIn (X∩F⁻¹'(q '' B)) (L u₀):=
    hC.subset_connectedComponentIn (mem_image_of_mem _ hu₀) hLsub
  have hEq:connectedComponentIn (X∩F⁻¹'(q '' B)) (L u₀)=W:=by
    rw [hW]
    exact (connectedComponentIn_eq (hW.le hBase)).symm
  have hWhole:∀u∈B,L u∈W:=fun u hu=>hEq ▸ hComp (mem_image_of_mem _ hu)
  exact ⟨hWhole,hzuniq _ (hWhole _ hu₁) (hRel _ hu₁)⟩

end GeneralMultibrot.ActualDLH4MetricSheetReturnIdentity
