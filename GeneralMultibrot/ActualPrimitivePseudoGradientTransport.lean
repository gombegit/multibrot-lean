/- Exact selected transverse outer measure, including pairs not
assumed measurable. This bookkeeping is independent of analyticity. -/
module
public import GeneralMultibrot.FoliatedRectangleFlow
public import GeneralMultibrot.PrimitiveQuantitative
@[expose] public section
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal Classical
namespace GeneralMultibrot.ActualPrimitivePseudoGradientTransport
set_option maxHeartbeats 1400000
variable {L R:Type}[MeasurableSpace L][MeasurableSpace R]
variable {μ:Measure L}{ν:Measure R}(q:L→R)(hq:MeasurableEmbedding q)
    (hMass:Measure.map q μ=ν.restrict (range q))

include hq hMass in
/-- Exact outer transverse mass on actual images, not just a
bound for measurable subsets. -/
theorem actual_image_mass (A:Set L):ν (q '' A)=μ A:=by
  calc ν (q '' A)=(ν.restrict (range q)) (q '' A):=
        (Measure.restrict_eq_self _ (image_subset_range _ _)).symm
    _=(Measure.map q μ) (q '' A):=by rw [hMass]
    _=μ A:=by rw [hq.map_apply,hq.injective.preimage_image]

include hq hMass in
/-- The literal pair-coordinate mapping preserves the full product
outer measure on every set. This is needed for genuine crossed-leaf
pairs, which were not assumed Borel in the width argument. -/
theorem actual_pair_image_mass [SFinite μ][SFinite ν](A:Set (L×L)):
    (ν.prod ν) ((Prod.map q q) '' A)=(μ.prod μ) A:=by
  have hEmb:MeasurableEmbedding (Prod.map q q):=hq.prodMap hq
  have hSub:(Prod.map q q) '' A⊆range q ×ˢ range q:=by
    rintro _ ⟨⟨u,v⟩,hu,rfl⟩
    exact ⟨mem_range_self u,mem_range_self v⟩
  calc (ν.prod ν) ((Prod.map q q) '' A)=
      ((ν.prod ν).restrict (range q ×ˢ range q)) ((Prod.map q q) '' A):=
        (Measure.restrict_eq_self _ hSub).symm
    _=((ν.restrict (range q)).prod (ν.restrict (range q))) ((Prod.map q q) '' A):=by rw [Measure.prod_restrict]
    _=(Measure.map (Prod.map q q) (μ.prod μ)) ((Prod.map q q) '' A):=by
      rw [←hMass,Measure.map_prod_map _ _ hq.measurable hq.measurable]
    _=(μ.prod μ) A:=by rw [hEmb.map_apply,hEmb.injective.preimage_image]

variable {S:Type}[MeasurableSpace S]
variable (pos:R×ℝ→S)(dom:R→Set ℝ)
def pullDom (ℓ:L):Set ℝ:=dom (q ℓ)
def pullPos (z:L×ℝ):S:=pos (q z.1,z.2)

include hq hMass in
/-- True crossed pair labels inject into the repeated actual
rectangle crossing set. The full pair outer measure, rather than
a measurability assumption on intersections, controls the transfer. -/
theorem actual_pull_crossing_le [SFinite μ][SFinite ν]
    (γ:S≃ᵐS)(A B:Set L):
    (μ.prod μ) {z | z.1∈A∧z.2∈B∧∃s∈pullDom q dom z.1,∃t∈pullDom q dom z.2,
       pullPos q pos (z.1,s)=γ (pullPos q pos (z.2,t))}≤
      (ν.prod ν) {z | z.1∈q '' A∧z.2∈q '' B∧∃s∈dom z.1,∃t∈dom z.2,
       pos (z.1,s)=γ (pos (z.2,t))}:=by
  let V:Set (L×L):={z | z.1∈A∧z.2∈B∧∃s∈pullDom q dom z.1,∃t∈pullDom q dom z.2,
       pullPos q pos (z.1,s)=γ (pullPos q pos (z.2,t))}
  change (μ.prod μ) V≤_
  rw [←actual_pair_image_mass q hq hMass V]
  apply measure_mono
  rintro _ ⟨⟨u,v⟩,hu,rfl⟩
  exact ⟨⟨u,hu.1,rfl⟩,⟨v,hu.2.1,rfl⟩,hu.2.2⟩

end GeneralMultibrot.ActualPrimitivePseudoGradientTransport
