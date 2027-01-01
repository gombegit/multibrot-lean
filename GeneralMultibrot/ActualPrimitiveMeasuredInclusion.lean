/- The genuine primitive inclusion flow after restricting to good
horizontal leaves and actually measurable retained height pieces.
The null leaf omissions do not change the exact transverse mass,
and the actual physical speed/area inequality is inherited from
the canonical univalent rectangles, not from a polynomial pullback
flow. Literal PrimitiveWalkLossFull.Base flow type. -/
module
public import GeneralMultibrot.PrimitiveActualCompleteArcsMass
public import GeneralMultibrot.FoliatedRectangleFlow
public import GeneralMultibrot.CanonicalMeasuredFamily
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalIdeal
namespace GeneralMultibrot.ActualPrimitiveMeasuredInclusion
set_option maxHeartbeats 2200000

def goodHorizontal {m:ℕ}(X:Fin m→ℝ)(J:Finset (Fin m))(E:Fin m→Set ℝ):Set (Fin m×ℝ):=
  ⋃ k∈J,({k}:Set (Fin m))×ˢ (Ioo 0 (X k)\E k)

theorem actual_good_horizontal_mass {m:ℕ}{X:Fin m→ℝ}(hX:∀k,0≤X k)
    (J:Finset (Fin m))(E:Fin m→Set ℝ)(hE:∀k,MeasurableSet (E k))
    (hNull:∀k,volume (E k)=0):
    let S:=goodHorizontal X J E
    let μ:Measure S:=(lm X).comap Subtype.val
    MeasurableSet S∧S⊆Lv X∧IsFiniteMeasure μ∧(∀x:S,μ {x}=0)∧
      μ.real univ=∑ k,if k∈J then X k else 0:=by
  intro S μ
  have hS:MeasurableSet S:=Finset.measurableSet_biUnion J fun k hk=>(measurableSet_singleton k).prod (measurableSet_Ioo.diff (hE k))
  have hSub:S⊆Lv X:=by
    intro x hx
    obtain ⟨k,hk,hx⟩:=mem_iUnion₂.1 hx
    have he:x.1=k:=hx.1
    change x.2∈Ioo 0 (X x.1)
    rw [he];exact hx.2.1
  have hMass:lm X S=ENNReal.ofReal (∑ k,if k∈J then X k else 0):=by
    rw [lm_apply hS,ENNReal.ofReal_sum_of_nonneg (fun k _=>by split_ifs;exact hX k;exact le_rfl)]
    refine Finset.sum_congr rfl fun k _=>?_
    by_cases hk:k∈J
    · rw [if_pos hk]
      have hEq:{x|(k,x)∈S}=Ioo 0 (X k)\E k:=by
        ext x
        change (k,x)∈goodHorizontal X J E↔_
        simp [goodHorizontal,hk]
      rw [hEq,inter_eq_left.2 sdiff_subset,measure_sdiff_null (hNull k),Real.volume_Ioo,sub_zero]
    · rw [if_neg hk]
      have hEq:{x|(k,x)∈S}=∅:=by
        ext x
        change (k,x)∈goodHorizontal X J E↔x∈∅
        simp [goodHorizontal,hk]
      rw [hEq,empty_inter,measure_empty,ENNReal.ofReal_zero]
  refine ⟨hS,hSub,finite_comap hS,?_,?_⟩
  · intro x
    change ((lm X).comap (Subtype.val:S→Fin m×ℝ)) {x}=0
    rw [(MeasurableEmbedding.subtype_coe hS).comap_apply, image_singleton]
    exact lm_noatom x.val
  · rw [measureReal_def,show μ univ=lm X S from by
      change ((lm X).comap (Subtype.val:S→Fin m×ℝ)) univ=lm X S
      rw [(MeasurableEmbedding.subtype_coe hS).comap_apply,image_univ,Subtype.range_coe],
      hMass,ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _=>by split_ifs;exact hX k;exact le_rfl)]

/-- Actual measurable retained physical heights and restricted leaves
produce the exact PrimitiveQuantitative Flow for identity inclusion.
The geometric positions and speeds come directly from the same
canonical univalent rectangles. -/
theorem actual_restricted_physical_inclusion_flow {ι:Type*}{Y V:Set ℂ}
    {N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}{H:Sys Y N P h}
    {m:ℕ}{a:Fin m→Arc P h}(D:MeasuredCanonicalFamily H a)
    {S:Set (Fin m×ℝ)}(hS:MeasurableSet S)
    {T:Set ((Fin m×ℝ)×ℝ)}(hT:MeasurableSet T)
    (hTB:∀z∈T,z.1∈Lv D.X ∧ z.2∈Ioo (0:ℝ) 1)
    (hTV:∀z∈T,FoliatedRectangleFlow.lp D.q z∈V):
    ∃ F:GeneralMultibrot.PrimitiveQuantitative.Flow ((lm D.X).comap (Subtype.val:S→Fin m×ℝ))
        (volume.restrict V) 1,
      (∀ℓ:S,∀t:ℝ,(ℓ.val,t)∈T→F.pos (ℓ,t)=FoliatedRectangleFlow.lp D.q (ℓ.val,t))∧
      (∀ℓ:S,∀t:ℝ,(ℓ.val,t)∈T→F.speed (ℓ,t)=‖deriv (D.q ℓ.val.1) ((ℓ.val.2:ℂ)+t*I)‖ₑ)∧
      ∀ℓ:S,∀t:ℝ,(ℓ.val,t)∉T→F.speed (ℓ,t)=0:=by
  have hDil:∀z∈V,‖fderiv ℝ (id:ℂ→ℂ) z‖^2≤(1:ℝ)*(fderiv ℝ (id:ℂ→ℂ) z).det:=by
    intro z hz
    simp [ContinuousLinearMap.det]
  have hArea:AN (id:ℂ→ℂ) V=volume.restrict V:=by
    unfold AN
    have he:(fun z:ℂ=>ENNReal.ofReal ((fderiv ℝ (id:ℂ→ℂ) z).det))=1:=by
      funext z;simp [ContinuousLinearMap.det]
    rw [he,withDensity_one]
  obtain ⟨F,hPos,hSp,hOff⟩:=D.flow (V:=V) (g:=id) (κ:=1) zero_le_one hDil hT hTB hTV
  let G:=flowOn F S hS
  let F':GeneralMultibrot.PrimitiveQuantitative.Flow ((lm D.X).comap (Subtype.val:S→Fin m×ℝ))
      (volume.restrict V) 1:=⟨G.pos,G.speed,G.pos_meas,G.speed_meas,fun B hB=>by
        simpa [hArea] using G.area_le B hB⟩
  refine ⟨F',fun ℓ t ht=>hPos _ ht,fun ℓ t ht=>?_,fun ℓ t ht=>hOff _ ht⟩
  have he:=hSp (ℓ.val,t) ht
  simpa [F',G,flowOn,FoliatedRectangleFlow.lp,norm_mul,ofReal_norm] using he


/-- Taking every actual leaf portion inside the physical source
domain is already a Borel inclusion flow. Later retained segments
are measured subportions of this very flow, so construction of
Base.flow does not require arbitrary choices of a measurable trim. -/
theorem actual_physical_source_domain_flow {ι:Type*}{Y V:Set ℂ}
    {N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}{H:Sys Y N P h}
    {m:ℕ}{a:Fin m→Arc P h}(D:MeasuredCanonicalFamily H a)
    {S:Set (Fin m×ℝ)}(hS:MeasurableSet S)(hSL:S⊆Lv D.X)(hV:MeasurableSet V):
    ∃ F:GeneralMultibrot.PrimitiveQuantitative.Flow ((lm D.X).comap (Subtype.val:S→Fin m×ℝ))
        (volume.restrict V) 1,
      (∀ℓ:S,∀t∈Ioo (0:ℝ) 1,FoliatedRectangleFlow.lp D.q (ℓ.val,t)∈V→F.pos (ℓ,t)=FoliatedRectangleFlow.lp D.q (ℓ.val,t)∧
        F.speed (ℓ,t)=‖deriv (D.q ℓ.val.1) ((ℓ.val.2:ℂ)+t*I)‖ₑ)∧
      ∀ℓ:S,∀t∈Ioo (0:ℝ) 1,FoliatedRectangleFlow.lp D.q (ℓ.val,t)∉V→F.speed (ℓ,t)=0:=by
  classical
  let Q:Fin m × ℂ→ℂ:=fun z=>(Bx (D.X z.1)).piecewise (D.q z.1) 0 z.2
  have hQ:Measurable Q:=measurable_from_prod_countable_right fun k=>
    (D.rect.hol k).continuousOn.measurable_piecewise continuousOn_const (isOpen_Bx _).measurableSet
  let r:((Fin m×ℝ)×ℝ)→Fin m × ℂ:=fun z=>(z.1.1,z.1.2+z.2*I)
  have hr:Measurable r:=by fun_prop
  let T₀: Set ((Fin m×ℝ)×ℝ):=Lv D.X×ˢ Ioo (0:ℝ) 1
  have hT₀:MeasurableSet T₀:=meas_Lv.prod measurableSet_Ioo
  let T:=T₀∩(Q∘r)⁻¹' V
  have hT:MeasurableSet T:=hT₀.inter ((hQ.comp hr) hV)
  have he(z:(Fin m×ℝ)×ℝ)(hz:z∈T₀):Q (r z)=FoliatedRectangleFlow.lp D.q z:=by
    change (Bx (D.X z.1.1)).piecewise (D.q z.1.1) 0 (z.1.2+z.2*I)=_
    exact piecewise_eq_of_mem _ _ _ (GeneralMultibrot.CanonicalQuadCore.bx_pt hz.1 hz.2)
  obtain ⟨F,hPos,hSp,hOff⟩:=actual_restricted_physical_inclusion_flow D hS hT
    (fun z hz=>hz.1) (fun z hz=>by rw [←he z hz.1];exact hz.2)
  refine ⟨F,?_,?_⟩
  · intro ℓ t ht hMem
    have hZ:(ℓ.val,t)∈T₀:=⟨hSL ℓ.property,ht⟩
    have hZ':(ℓ.val,t)∈T:=⟨hZ,by change Q (r (ℓ.val,t))∈V;rw [he _ hZ];exact hMem⟩
    exact ⟨hPos ℓ t hZ',hSp ℓ t hZ'⟩
  · intro ℓ t ht hNot
    have hZ:(ℓ.val,t)∈T₀:=⟨hSL ℓ.property,ht⟩
    exact hOff ℓ t (fun hz=>hNot (he _ hZ ▸ hz.2))

end GeneralMultibrot.ActualPrimitiveMeasuredInclusion
