/- Exact degree-independent repeated transverse measure and Flow pullback,
reused under a distinct namespace for the corrected physical atlas. -/
module
public import GeneralMultibrot.FoliatedRectangleFlow
public import GeneralMultibrot.PrimitiveQuantitative
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.FoliatedRectangleFlow
namespace GeneralMultibrot.ActualPrimitivePseudoLiftFlowMeasureTransport
set_option maxHeartbeats 2300000
variable {m e N:ℕ}(X:Fin m→ℝ)(η:Fin N≃Fin m×Fin e)

def merge (z:(Fin m×ℝ)×Fin e):Fin N×ℝ:=(η.symm (z.1.1,z.2),z.1.2)
theorem merge_measurable:Measurable (merge η):=
  ((measurable_of_finite η.symm).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    (measurable_snd.comp measurable_fst)

def repeatedWidth (k:Fin N):ℝ:=X (η k).1

/-- Replacing the left finite rectangle index by the product with
the genuine finite sheet label exactly repeats dx measure. -/
theorem actual_repeated_lm:
    Measure.map (merge η) ((lm X).prod (Measure.count:Measure (Fin e)))=lm (repeatedWidth X η):=by
  apply Measure.ext_of_lintegral
  intro f hf
  have hM:Measurable (f ∘ merge η):=hf.comp (merge_measurable η)
  rw [lintegral_map hf (merge_measurable η)]
  change (∫⁻ z,(f ∘ merge η) z ∂((lm X).prod (Measure.count:Measure (Fin e))))=_
  rw [lintegral_prod _ hM.aemeasurable, lint_lm hM.lintegral_prod_right']
  rw [lint_lm hf]
  have he:(∑j:Fin m,∫⁻ x in Ioo 0 (X j),∫⁻ i:Fin e,f (merge η ((j,x),i)) ∂Measure.count)=
      ∑j:Fin m,∑i:Fin e,∫⁻ x in Ioo 0 (X j),f (η.symm (j,i),x):=by
    apply Finset.sum_congr rfl
    intro j hj
    simp_rw [lintegral_count,tsum_fintype]
    rw [lintegral_finsetSum]
    · rfl
    · intro i hi
      change Measurable (fun x:ℝ=>f (η.symm (j,i),x))
      exact hf.comp measurable_prodMk_left
  change (∑j:Fin m,∫⁻ x in Ioo 0 (X j),∫⁻ i:Fin e,f (merge η ((j,x),i)) ∂Measure.count)=_ 
  rw [he,←Fintype.sum_prod_type']
  exact Fintype.sum_equiv η.symm _ _ (fun ji=>by simp [repeatedWidth])

variable {L:Type}[MeasurableSpace L]{μ:Measure L}
variable {J:Set (Fin m×ℝ)} (hJ:MeasurableSet J)
variable (q:L≃J)(hq:Measurable q)(hμ:Measure.map q μ=(lm X).comap Subtype.val)

def actualUpCoord (z:L×Fin e):Fin N×ℝ:=merge η ((q z.1).val,z.2)
include hq in
theorem actual_up_coord_measurable:Measurable (actualUpCoord η q):=
  (merge_measurable η).comp (((measurable_subtype_coe.comp hq).comp measurable_fst).prodMk measurable_snd)

include hJ hq hμ in
/-- The actual selected leaf mass, duplicated by the finite physical
factor degree, maps into (and only restricts) the repeated
unweighted transverse rectangle measure. -/
theorem actual_up_coord_mass_le:
    Measure.map (actualUpCoord η q) (μ.prod (Measure.count:Measure (Fin e)))≤lm (repeatedWidth X η):=by
  have he:Measure.map (Subtype.val ∘ q) μ=(lm X).restrict J:=by
    rw [←Measure.map_map measurable_subtype_coe hq,hμ,map_comap_subtype_coe hJ]
  let A : L × Fin e → (Fin m × ℝ) × Fin e := Prod.map (Subtype.val ∘ q) id
  have hA : Measurable A := by
    change Measurable (fun z:L×Fin e=>((q z.1).val,z.2))
    exact ((measurable_subtype_coe.comp hq).comp measurable_fst).prodMk measurable_snd
  have hM:Measure.map A (μ.prod (Measure.count:Measure (Fin e)))=
      ((lm X).restrict J).prod Measure.count:=by
    change Measure.map (Prod.map (Subtype.val ∘ q) id) _ = _
    rw [←Measure.map_prod_map _ _ (measurable_subtype_coe.comp hq) measurable_id,he,Measure.map_id]
  rw [show actualUpCoord η q = merge η ∘ A from rfl,
    ←Measure.map_map (merge_measurable η) hA, hM,←actual_repeated_lm X η]
  exact Measure.map_mono (Measure.prod_mono Measure.restrict_le_self le_rfl) (merge_measurable η)

/-- Literal finite-coordinate merge is a measurable equivalence. -/
def mergeEquiv:( (Fin m×ℝ)×Fin e)≃ᵐ (Fin N×ℝ) where
  toFun:=merge η
  invFun:=fun z=>(((η z.1).1,z.2),(η z.1).2)
  left_inv:=fun z=>by rcases z with ⟨⟨i,x⟩,a⟩;simp [merge]
  right_inv:=fun z=>by rcases z with ⟨k,x⟩;simp [merge]
  measurable_toFun:=merge_measurable η
  measurable_invFun:=
    (((measurable_fst.comp ((measurable_of_finite η).comp measurable_fst))).prodMk measurable_snd).prodMk
      (measurable_snd.comp ((measurable_of_finite η).comp measurable_fst))

include hJ hq hμ in
/-- Repeated physical transverse mass is exactly the restriction to
the selected actual image, not merely bounded by it.  This stronger
identity is necessary to transfer the gradient-energy inequality
back to the original leaf mass. -/
theorem actual_up_coord_mass_exact:
    Measure.map (actualUpCoord η q) (μ.prod (Measure.count:Measure (Fin e)))=
      (lm (repeatedWidth X η)).restrict (range (actualUpCoord η q)):=by
  have he:Measure.map (Subtype.val ∘ q) μ=(lm X).restrict J:=by
    rw [←Measure.map_map measurable_subtype_coe hq,hμ,map_comap_subtype_coe hJ]
  let A : L × Fin e → (Fin m × ℝ) × Fin e := Prod.map (Subtype.val ∘ q) id
  have hA : Measurable A := by
    change Measurable (fun z:L×Fin e=>((q z.1).val,z.2))
    exact ((measurable_subtype_coe.comp hq).comp measurable_fst).prodMk measurable_snd
  have hM:Measure.map A (μ.prod (Measure.count:Measure (Fin e)))=
      ((lm X).restrict J).prod Measure.count:=by
    change Measure.map (Prod.map (Subtype.val ∘ q) id) _ = _
    rw [←Measure.map_prod_map _ _ (measurable_subtype_coe.comp hq) measurable_id,he,Measure.map_id]
  have hR:range (actualUpCoord η q)=merge η '' (J ×ˢ (univ:Set (Fin e))):=by
    ext z
    constructor
    · rintro ⟨u,rfl⟩;exact ⟨((q u.1).val,u.2),⟨(q u.1).property,trivial⟩,rfl⟩
    · rintro ⟨⟨u,v⟩,hUv,rfl⟩
      exact ⟨(q.symm ⟨u,hUv.1⟩,v),by simp [actualUpCoord]⟩
  rw [show actualUpCoord η q = merge η ∘ A from rfl,
    ←Measure.map_map (merge_measurable η) hA, hM,←actual_repeated_lm X η]
  -- The range statement is unchanged under the explicit composition.
  have hR':range (merge η ∘ A)=merge η '' (J ×ˢ (univ:Set (Fin e))):=hR
  rw [hR',Measure.restrict_prod_eq_prod_univ]
  ext B hB
  have hI:MeasurableSet (merge η '' (J×ˢ (univ:Set (Fin e)))):=
    (mergeEquiv η).measurableEmbedding.measurableSet_image.2 (hJ.prod MeasurableSet.univ)
  rw [Measure.map_apply (merge_measurable η) hB,Measure.restrict_apply (hB.preimage (merge_measurable η)),
    Measure.restrict_apply hB,Measure.map_apply (merge_measurable η) (hB.inter hI),
    preimage_inter]
  have hi:Injective (merge η):=(mergeEquiv η).injective
  rw [preimage_image_eq _ hi]

section FlowPullback
variable {L L' S:Type}[MeasurableSpace L][MeasurableSpace L'][MeasurableSpace S]
variable {μ:Measure L}{ν:Measure L'}{AS:Measure S}{κ:ℝ≥0∞}
variable (F:GeneralMultibrot.PrimitiveQuantitative.Flow ν AS κ)
variable (q:L→L')(hq:Measurable q)(hMass:Measure.map q μ≤ν)

include hq hMass in
/-- Actual measured Flow is transported to the selected physical
leaf labels without increasing the area-energy constant. -/
def pullback_flow:GeneralMultibrot.PrimitiveQuantitative.Flow μ AS κ where
  pos z:=F.pos (q z.1,z.2)
  speed z:=F.speed (q z.1,z.2)
  pos_meas:=F.pos_meas.comp ((hq.comp measurable_fst).prodMk measurable_snd)
  speed_meas:=F.speed_meas.comp ((hq.comp measurable_fst).prodMk measurable_snd)
  area_le B hB:=by
    let T:L×ℝ→L'×ℝ:=fun z=>(q z.1,z.2)
    let v:=volume.restrict (Ioo (0:ℝ) 1)
    have hT:Measurable T:=(hq.comp measurable_fst).prodMk measurable_snd
    have hMap:Measure.map T (μ.prod v)≤ν.prod v:=by
      change Measure.map (Prod.map q id) (μ.prod v)≤_
      rw [←Measure.map_prod_map _ _ hq measurable_id,Measure.map_id]
      exact Measure.prod_mono hMass le_rfl
    let g:L'×ℝ→ℝ≥0∞:=(F.pos ⁻¹' B).indicator (fun z=>F.speed z^2)
    have hg:Measurable g:=(F.speed_meas.pow_const 2).indicator (hB.preimage F.pos_meas)
    change (∫⁻ z in T ⁻¹' (F.pos ⁻¹' B), F.speed (T z)^2 ∂(μ.prod v))≤κ*AS B
    rw [←lintegral_indicator ((hB.preimage F.pos_meas).preimage hT)]
    change (∫⁻ z,g (T z) ∂(μ.prod v))≤κ*AS B
    rw [←lintegral_map hg hT]
    exact (lintegral_mono' hMap le_rfl).trans (by
      change (∫⁻ z,(F.pos ⁻¹' B).indicator (fun z=>F.speed z^2) z ∂(ν.prod v))≤_
      rw [lintegral_indicator (hB.preimage F.pos_meas)]
      exact F.area_le B hB)

end FlowPullback
end GeneralMultibrot.ActualPrimitivePseudoLiftFlowMeasureTransport
