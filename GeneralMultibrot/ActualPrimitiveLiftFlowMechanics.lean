/- Genuine sheet-area Flow with exact repeated transverse measure transport. -/
module
public import GeneralMultibrot.ActualPrimitiveLiftAreaOnly
public import GeneralMultibrot.FoliatedRectangleFlow
public import GeneralMultibrot.PrimitiveQuantitative
@[expose] public section
section
/- Archived original ActualPrimitiveFiniteLiftFlow SHA256 603528807da722a5edfa0cba3143cbac3fe391b0f33658467b53eac042309994 -/

noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualPrimitiveLiftArea
namespace GeneralMultibrot.ActualPrimitiveFiniteLiftFlow
set_option maxHeartbeats 3200000
set_option Elab.async false
variable {S:Type}[TopologicalSpace S][PolishSpace S][MeasurableSpace S][BorelSpace S]
variable {G:S→ℂ}(hG:Continuous G)(hLocal:∀z:S,∃O∈𝓝 z,InjOn G O)
variable {AS:Measure S}(hA:∀B,MeasurableSet B→AS B=∫⁻ z,((B∩G ⁻¹' {z}).encard:ℝ≥0∞))
variable {m:ℕ}(X:Fin m→ℝ)(f:Fin m→ℂ→ℂ)
local notation "V"=>((Fin m×ℝ)×ℝ)

def coord (z : ((Fin m × ℝ) × ℝ)):ℂ:=(z.1.2:ℂ)+(z.2:ℂ)*Complex.I
theorem coord_continuous:Continuous (coord (m:=m)):=by unfold coord;fun_prop
def reconstruct (j:Fin m)(z:ℂ):((Fin m × ℝ) × ℝ):=((j,z.re),z.im)
theorem reconstruct_continuous (j:Fin m):Continuous (reconstruct j):=by unfold reconstruct;fun_prop
@[simp] theorem coord_reconstruct (j:Fin m)(z:ℂ):coord (reconstruct j z)=z:=Complex.re_add_im z
@[simp] theorem reconstruct_coord (z : ((Fin m × ℝ) × ℝ)):reconstruct z.1.1 (coord z)=z:=by rcases z with ⟨⟨j,x⟩,y⟩;simp [reconstruct,coord]

variable {U : Set ((Fin m × ℝ) × ℝ)}(hU:MeasurableSet U)
variable (hBox:∀z∈U,coord (m:=m) z∈Bx (X z.1.1))
variable (L:U→S)(hL:Measurable L)(hInj:Function.Injective L)
variable (hPr:∀z:U,G (L z)=f z.val.1.1 (coord z.val))
variable (hHol:∀j,DifferentiableOn ℂ (f j) (Bx (X j)))

def trueSpeed (z : ((Fin m × ℝ) × ℝ)):ℝ≥0∞:=‖deriv (f z.1.1) (coord z)‖ₑ
theorem true_speed_measurable:Measurable (trueSpeed f):=by
  have h:Measurable (fun (z : Fin m × ℂ) =>‖deriv (f z.1) z.2‖ₑ):=
    measurable_from_prod_countable_right fun j=>(measurable_deriv (f j)).enorm
  exact h.comp ((measurable_fst.comp measurable_fst).prodMk coord_continuous.measurable)

def pos (z₀:S)(z : ((Fin m × ℝ) × ℝ)):S:=if hz:z∈U then L ⟨z,hz⟩ else z₀
include hU hL in
theorem pos_measurable (z₀:S):Measurable (pos L z₀):=by
  let e:U→((Fin m × ℝ) × ℝ):=Subtype.val
  have he:MeasurableEmbedding e:=MeasurableEmbedding.subtype_coe hU
  have hEq:pos L z₀=Function.extend e L (fun _=>z₀):=by
    funext z
    by_cases hz:z∈U
    · rw [pos,dif_pos hz]
      exact (he.injective.extend_apply L (fun _=>z₀) ⟨z,hz⟩).symm
    · rw [pos,dif_neg hz,Function.extend_def]
      have hNo:¬∃y:U,e y=z:=fun ⟨y,hy⟩=>hz (hy ▸ y.property)
      rw [dif_neg hNo]
  rw [hEq]
  exact he.measurable_extend hL measurable_const

def speed (U : Set ((Fin m × ℝ) × ℝ))(f:Fin m→ℂ→ℂ):((Fin m × ℝ) × ℝ)→ℝ≥0∞:=U.indicator (trueSpeed f)
include hU in
theorem speed_measurable:Measurable (speed U f):=(true_speed_measurable f).indicator hU

-- Actual chartwise change of variable, including selected Borel leaf
-- restrictions and finite sheet labels as the finite index.
include hU hBox hL hInj hPr hHol hG hLocal hA in
theorem actual_selected_flow_area (B:Set S)(hB:MeasurableSet B)(z₀:S):
    ∫⁻ z in (pos L z₀) ⁻¹' B,(speed U f z)^2 ∂((lm X).prod (volume.restrict (Ioo (0:ℝ) 1)))≤AS B:=by
  let T:=U∩(pos L z₀) ⁻¹' B
  have hT:MeasurableSet T:=hU.inter (hB.preimage (pos_measurable hU L hL z₀))
  let J:Fin m→Set ℂ:=fun j=>(reconstruct j) ⁻¹' T
  have hJ(j:Fin m):MeasurableSet (J j):=hT.preimage (reconstruct_continuous j).measurable
  have hJBox(j:Fin m):J j⊆Bx (X j):=by
    intro z hz
    have hh:=hBox (reconstruct j z) hz.1
    change coord (reconstruct j z)∈Bx (X j) at hh
    rwa [coord_reconstruct] at hh
  have hInd:(fun (z : ((Fin m × ℝ) × ℝ)) =>((pos L z₀) ⁻¹' B).indicator (fun z=>(speed U f z)^2) z)=
      T.indicator (fun z=>trueSpeed f z^2):=by
    funext z
    by_cases hz:z∈U <;> by_cases hb:pos L z₀ z∈B <;>
      simp [speed,T,hz,hb,indicator_of_mem,indicator_of_notMem]
  let g:((Fin m × ℝ) × ℝ)→ℝ≥0∞:=T.indicator (fun z=>trueSpeed f z^2)
  have hg:Measurable g:=((true_speed_measurable f).pow_const 2).indicator hT
  have hIntegral:∫⁻ z,g z ∂((lm X).prod (volume.restrict (Ioo (0:ℝ) 1)))=
      ∑ j,∫⁻ z in J j,‖deriv (f j) z‖ₑ^2:=by
    rw [lintegral_prod _ hg.aemeasurable,lint_lm hg.lintegral_prod_right']
    apply Finset.sum_congr rfl
    intro j hj
    let v:ℂ→ℝ≥0∞:=fun z=>g (reconstruct j z)
    have hv:Measurable v:=hg.comp (reconstruct_continuous j).measurable
    have he:=box_int (x:=X j) hv
    have he1:∫⁻ x in Ioo 0 (X j),∫⁻ y in Ioo (0:ℝ) 1,g ((j,x),y)=
        ∫⁻ z in Bx (X j),v z:=by
      convert he using 3 <;> simp [v,reconstruct]
    rw [he1,←lintegral_indicator (isOpen_Bx _).measurableSet,←lintegral_indicator (hJ j)]
    apply lintegral_congr
    intro z
    by_cases hz:z∈J j
    · rw [indicator_of_mem (hJBox j hz),indicator_of_mem hz]
      change g (reconstruct j z)=_
      have hTz:reconstruct j z∈T:=hz
      change T.indicator (fun z=>trueSpeed f z^2) (reconstruct j z)=_
      rw [indicator_of_mem hTz]
      change ‖deriv (f j) (coord (reconstruct j z))‖ₑ^2=_
      rw [coord_reconstruct]
    · rw [indicator_of_notMem hz]
      have hTz:reconstruct j z∉T:=hz
      by_cases hBz:z∈Bx (X j)
      · rw [indicator_of_mem hBz]
        exact indicator_of_notMem hTz _
      · exact indicator_of_notMem hBz _
  let lift:(j:Fin m)→J j→S:=fun j z=>L ⟨reconstruct j z.val,z.property.1⟩
  have hLiftM(j:Fin m):Measurable (lift j):=hL.comp (((reconstruct_continuous j).measurable.comp measurable_subtype_coe).subtype_mk)
  have hLiftI(j:Fin m):Function.Injective (lift j):=by
    intro z w he
    have hh:=congrArg (fun z:U=>coord z.val) (hInj he)
    exact Subtype.ext (by simpa [lift] using hh)
  have hLiftPr(j:Fin m)(z:J j):G (lift j z)=f j z.val:=by
    change G (L ⟨reconstruct j z.val,z.property.1⟩)=_
    rw [hPr]
    change f j (coord (reconstruct j z.val))=f j z.val
    rw [coord_reconstruct]
  have hArea(j:Fin m):∫⁻ z in J j,‖deriv (f j) z‖ₑ^2=AS (range (lift j)):=
    actual_holomorphic_lift_area hG hA hLocal (hJ j)
      (fun z hz=>(hHol j).differentiableAt ((isOpen_Bx _).mem_nhds (hJBox j hz)))
      (lift j) (hLiftM j) (hLiftI j) (hLiftPr j)
  have hDis:Pairwise (Disjoint on fun j=>range (lift j)):=by
    intro j k hjk
    apply disjoint_left.2
    rintro _ ⟨z,rfl⟩ ⟨v,he⟩
    have hh:=congrArg (fun z:U=>z.val.1.1) (hInj he)
    exact hjk (by simpa [lift,reconstruct] using hh.symm)
  have hMeas(j:Fin m):MeasurableSet (range (lift j)):=by
    letI:StandardBorelSpace (J j):=(hJ j).standardBorel
    exact ((hLiftM j).measurableEmbedding (hLiftI j)).measurableSet_range
  have hSub:(⋃j,range (lift j))⊆B:=by
    rintro z hz
    obtain ⟨j,u,rfl⟩:=mem_iUnion.1 hz
    have hTz:reconstruct j u.val∈T:=u.property
    have hU':reconstruct j u.val∈U:=hTz.1
    have hB':pos L z₀ (reconstruct j u.val)∈B:=hTz.2
    simpa [pos,hU',lift] using hB'
  rw [←lintegral_indicator (hB.preimage (pos_measurable hU L hL z₀)),hInd,hIntegral]
  simp_rw [hArea]
  have hSum:AS (⋃j,range (lift j))=∑j,AS (range (lift j)):=by
    simpa only [Finset.mem_univ,iUnion_true] using
      (measure_biUnion_finset (μ:=AS) (s:=Finset.univ) (f:=fun j=>range (lift j))
        (fun i _ k _ hik=>hDis hik) (fun i _=>hMeas i))
  rw [←hSum]
  exact measure_mono hSub

include hU hBox hL hInj hPr hHol hG hLocal hA in
/-- The actual proof supplies the exact Flow field required by the
retained-walk Cover: true position, projection derivative, and
area-energy with κ=1. -/
def actualFlow (z₀:S):GeneralMultibrot.PrimitiveQuantitative.Flow (lm X) AS 1 where
  pos:=pos L z₀
  speed:=speed U f
  pos_meas:=pos_measurable hU L hL z₀
  speed_meas:=speed_measurable f hU
  area_le B hB:=by
    rw [one_mul]
    exact actual_selected_flow_area hG hLocal hA X f hU hBox L hL hInj hPr hHol B hB z₀

end GeneralMultibrot.ActualPrimitiveFiniteLiftFlow

end
section
/- Archived original ActualPrimitiveLiftFlowMeasureTransport SHA256 3e39eee676cc8b50f25ad6586998c3725284763070d96856e52c120293e4824d -/

noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.FoliatedRectangleFlow
namespace GeneralMultibrot.ActualPrimitiveLiftFlowMeasureTransport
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
end GeneralMultibrot.ActualPrimitiveLiftFlowMeasureTransport

end
