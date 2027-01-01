/- Exact disjoint Borel chart/sample patching and genuine whole
finite-factor lift fiber bijections. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoCountableCharts
public import GeneralMultibrot.ActualPrimitivePseudoVerticalInitialSamples
public import GeneralMultibrot.ActualMonodromyQA
@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped unitInterval
open GeneralMultibrot.ActualPrimitivePseudoCountableCharts
open GeneralMultibrot.ActualPrimitivePseudoVerticalInitialSamples
open GeneralMultibrot.ActualPrimitivePseudoVerticalCoverLiftContinuity
namespace GeneralMultibrot.ActualPrimitivePseudoMeasurableLiftPatching
set_option maxHeartbeats 4000000
set_option Elab.async false
variable {X S:Type*}[TopologicalSpace X][TopologicalSpace S]
variable [MeasurableSpace X][BorelSpace X][MeasurableSpace S][BorelSpace S]
variable {P:S→X}{n:ℕ}(hP:IsCoveringMap P)
variable (Ω:Set (ℝ×ℝ))(f:C(Ω,X))(T:ℕ→Chart P n)

def chartRegion (k:ℕ):Set X:=(T k).U\⋃i<k,(T i).U
theorem chart_region_measurable (k:ℕ):MeasurableSet (chartRegion T k):=
  (T k).openU.measurableSet.diff (MeasurableSet.iUnion fun i=>MeasurableSet.iUnion fun _=>(T i).openU.measurableSet)
theorem chart_regions_disjoint:Pairwise (Disjoint on chartRegion T):=by
  intro i j hij
  apply disjoint_left.2
  intro x hx hy
  rcases lt_or_gt_of_ne hij with h|h
  · exact hy.2 (mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨h,hx.1⟩⟩)
  · exact hx.2 (mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨h,hy.1⟩⟩)
theorem chart_region_exists (hT:∀x:X,∃k,x∈(T k).U)(x:X):∃k,x∈chartRegion T k:=by
  classical
  let k:=Nat.find (hT x)
  refine ⟨k,Nat.find_spec (hT x),?_⟩
  intro h
  obtain ⟨i,hi⟩:=mem_iUnion.1 h
  obtain ⟨hL,he⟩:=mem_iUnion.1 hi
  exact Nat.find_min (hT x) (show i<Nat.find (hT x) from hL) he

def initialPoint (j:ℕ)(q:verticalDomain Ω (sample j)):X:=physicalPath Ω (sample j) f q 0
theorem initial_point_continuous (j:ℕ):Continuous (initialPoint Ω f j):=
  f.continuous.comp ((physical_point_continuous Ω (sample j)).comp (continuous_id.prodMk continuous_const))
def stratum (j k:ℕ):Set (verticalDomain Ω (sample j)):=
  {q|q.val.1∈firstSample Ω j∧initialPoint Ω f j q∈chartRegion T k}
theorem stratum_measurable (hΩ:IsOpen Ω)(j k:ℕ):MeasurableSet (stratum Ω f T j k):=
  ((first_sample_measurable Ω hΩ j).preimage (measurable_fst.comp measurable_subtype_coe)).inter
    ((chart_region_measurable T k).preimage (initial_point_continuous Ω f j).measurable)

def initSection (j k:ℕ)(i:Fin n)(q:stratum Ω f T j k):S:=
  (T k).sections ⟨initialPoint Ω f j q.val,q.property.2.1⟩ i
theorem init_section_projection (j k:ℕ)(i:Fin n)(q:stratum Ω f T j k):
    P (initSection Ω f T j k i q)=physicalPath Ω (sample j) f q.val 0:=(T k).section_proj _ i
theorem init_section_continuous (j k:ℕ)(i:Fin n):Continuous (initSection Ω f T j k i):=
  ((T k).section_cont i).comp (((initial_point_continuous Ω f j).comp continuous_subtype_val).subtype_mk _)

def patchLift (j k:ℕ)(i:Fin n):stratum Ω f T j k→S:=
  liftEval Ω (sample j) hP f (initSection Ω f T j k i) (init_section_projection Ω f T j k i)

theorem patch_lift_continuous (hΩ:IsOpen Ω)(j k:ℕ)(i:Fin n):Continuous (patchLift hP Ω f T j k i):=
  actual_vertical_lift_eval_continuous Ω (sample j) hP f _ _ hΩ (init_section_continuous Ω f T j k i)
theorem patch_lift_projection (j k:ℕ)(i:Fin n)(q:stratum Ω f T j k):
    P (patchLift hP Ω f T j k i q)=physicalPath Ω (sample j) f q.val 1:=
  lift_eval_projection Ω (sample j) hP f _ _ q

/-- At each true point of a patch the lifted labels enumerate all
actual fiber elements, by genuine covering monodromy. -/
theorem patch_lift_bijective (j k:ℕ)(q:stratum Ω f T j k):
    Function.Bijective (fun i:Fin n=>(⟨patchLift hP Ω f T j k i q,
      patch_lift_projection hP Ω f T j k i q⟩:↥(P ⁻¹' {physicalPath Ω (sample j) f q.val 1}))) :=by
  let v:C(unitInterval,X):=physicalPath Ω (sample j) f q.val
  let γ:Path (v 0) (v 1):=⟨v,rfl,rfl⟩
  let x:(T k).U:=⟨v 0,q.property.2.1⟩
  let s:Fin n→↥(P ⁻¹' {v 0}):=fun i=>⟨(T k).sections x i,(T k).section_proj x i⟩
  have hs:Function.Bijective s:=(T k).every_fiber x
  have hMono:=hP.monodromy_bijective (Path.Homotopic.Quotient.mk γ)
  have hEq:(fun i:Fin n=>(⟨patchLift hP Ω f T j k i q,patch_lift_projection hP Ω f T j k i q⟩:↥(P ⁻¹' {v 1})))=hP.monodromy (Path.Homotopic.Quotient.mk γ) ∘ s:=by
    funext i
    apply Subtype.ext
    exact (hP.coe_monodromy_mk γ (s i)).symm
  rw [hEq]
  exact hMono.comp hs

def patchEmbed (j k:ℕ)(q:stratum Ω f T j k):initialDomain Ω:=
  ⟨q.val.val,mem_iUnion.2 ⟨j,q.property.1,q.val.property⟩⟩

theorem patch_embed_measurableEmbedding (hΩ:IsOpen Ω)(j k:ℕ):
    MeasurableEmbedding (patchEmbed Ω f T j k):=by
  let e:stratum Ω f T j k→ℝ×ℝ:=fun q=>q.val.val
  have he:MeasurableEmbedding e:=(MeasurableEmbedding.subtype_coe ((vertical_domain_open Ω (sample j) hΩ).measurableSet)).comp
    (MeasurableEmbedding.subtype_coe (stratum_measurable Ω f T hΩ j k))
  have hE:MeasurableEmbedding ((↑):initialDomain Ω→ℝ×ℝ):=
    MeasurableEmbedding.subtype_coe (initial_domain_measurable Ω hΩ)
  refine ⟨?_,?_,?_⟩
  · exact fun q r h=>Subtype.ext (Subtype.ext (congrArg (fun z:initialDomain Ω=>z.val) h))
  · exact he.measurable.subtype_mk
  · intro s hs
    have hImg:patchEmbed Ω f T j k '' s=(↑)⁻¹' (e '' s):=by
      ext q
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z,hz,rfl⟩
      · rintro ⟨z,hz,heq⟩
        exact ⟨z,hz,Subtype.ext heq⟩
    rw [hImg]
    exact (he.measurableSet_image.2 hs).preimage hE.measurable

abbrev Patches := Σ j:ℕ, Σ k:ℕ, stratum Ω f T j k
def wholeEmbed (q:Patches Ω f T):initialDomain Ω:=patchEmbed Ω f T q.1 q.2.1 q.2.2

theorem whole_embed_bijective (hT:∀x:X,∃k,x∈(T k).U):
    Function.Bijective (wholeEmbed Ω f T):=by
  constructor
  · rintro ⟨j,k,z⟩ ⟨j',k',z'⟩ he
    have hVal:z.val.val=z'.val.val:=congrArg Subtype.val he
    have hj:j=j':=by
      by_contra h
      exact disjoint_left.1 (first_samples_disjoint Ω h) z.property.1 (hVal ▸ z'.property.1)
    subst j'
    have hz:z.val=z'.val:=Subtype.ext hVal
    have hk:k=k':=by
      by_contra h
      exact disjoint_left.1 (chart_regions_disjoint T h) z.property.2 (hz ▸ z'.property.2)
    subst k'
    have hZ:z=z':=Subtype.ext hz
    subst z'
    rfl
  · intro q
    obtain ⟨j,hj,hV⟩:=mem_iUnion.1 q.property
    let z:verticalDomain Ω (sample j):=⟨q.val,hV⟩
    obtain ⟨k,hk⟩:=chart_region_exists T hT (initialPoint Ω f j z)
    exact ⟨⟨j,k,⟨z,hj,hk⟩⟩,Subtype.ext rfl⟩

variable (hT:∀x:X,∃k,x∈(T k).U)
def patchEquiv : Patches Ω f T≃initialDomain Ω:=Equiv.ofBijective _ (whole_embed_bijective Ω f T hT)

def globalLift (i:Fin n)(q:initialDomain Ω):S:=
  let z:=(patchEquiv Ω f T hT).symm q
  patchLift hP Ω f T z.1 z.2.1 i z.2.2

theorem global_lift_patch (i:Fin n)(j k:ℕ)(q:stratum Ω f T j k):
    globalLift hP Ω f T hT i (patchEmbed Ω f T j k q)=patchLift hP Ω f T j k i q:=by
  have he:patchEmbed Ω f T j k q=patchEquiv Ω f T hT ⟨j,k,q⟩:=rfl
  rw [he,globalLift,Equiv.symm_apply_apply]

/-- Countable physical patching gives globally Borel genuine lift
evaluation. All charts are relative even when strata are irregular. -/
theorem global_lift_measurable (hΩ:IsOpen Ω)(i:Fin n):Measurable (globalLift hP Ω f T hT i):=by
  intro B hB
  have he:globalLift hP Ω f T hT i ⁻¹' B=
      ⋃j:ℕ,⋃k:ℕ,patchEmbed Ω f T j k '' (patchLift hP Ω f T j k i ⁻¹' B):=by
    ext q
    constructor
    · intro hq
      obtain ⟨⟨j,k,z⟩,hz⟩:=(whole_embed_bijective Ω f T hT).2 q
      change patchEmbed Ω f T j k z=q at hz
      refine mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨k,z,?_,hz⟩⟩
      rw [←hz,mem_preimage,global_lift_patch] at hq
      exact hq
    · intro hq
      obtain ⟨j,hj⟩:=mem_iUnion.1 hq
      obtain ⟨k,z,hz,rfl⟩:=mem_iUnion.1 hj
      rw [mem_preimage,global_lift_patch]
      exact hz
  rw [he]
  exact MeasurableSet.iUnion fun j=>MeasurableSet.iUnion fun k=>
    (patch_embed_measurableEmbedding Ω f T hΩ j k).measurableSet_image.2
      (hB.preimage (patch_lift_continuous hP Ω f T hΩ j k i).measurable)

/-- The physical map in the genuine vertical coordinate. -/
def baseValue (q:initialDomain Ω):X:=
  f ⟨q.val,by
    obtain ⟨j,hj,hV⟩:=mem_iUnion.1 q.property
    have he:=hV 1
    simpa [affine] using he⟩

theorem base_value_patch (j k:ℕ)(q:stratum Ω f T j k):
    baseValue Ω f (patchEmbed Ω f T j k q)=physicalPath Ω (sample j) f q.val 1:=by
  change f _=f _
  congr 1
  apply Subtype.ext
  simp [patchEmbed,physicalPoint,affine]

theorem global_lift_projection (i:Fin n)(q:initialDomain Ω):
    P (globalLift hP Ω f T hT i q)=baseValue Ω f q:=by
  obtain ⟨⟨j,k,z⟩,hz⟩:=(whole_embed_bijective Ω f T hT).2 q
  change patchEmbed Ω f T j k z=q at hz
  rw [←hz,global_lift_patch,base_value_patch]
  exact patch_lift_projection hP Ω f T j k i z

theorem global_lift_bijective (q:initialDomain Ω):
    Function.Bijective (fun i:Fin n=>(⟨globalLift hP Ω f T hT i q,
      global_lift_projection hP Ω f T hT i q⟩:↥(P ⁻¹' {baseValue Ω f q}))) :=by
  obtain ⟨⟨j,k,z⟩,hz⟩:=(whole_embed_bijective Ω f T hT).2 q
  change patchEmbed Ω f T j k z=q at hz
  subst q
  let E:↥(P ⁻¹' {baseValue Ω f (patchEmbed Ω f T j k z)})≃
        ↥(P ⁻¹' {physicalPath Ω (sample j) f z.val 1}):=
    Equiv.subtypeEquivRight (fun x=>by rw [base_value_patch])
  have hEq:E ∘ (fun i:Fin n=>(⟨globalLift hP Ω f T hT i (patchEmbed Ω f T j k z),
      global_lift_projection hP Ω f T hT i _⟩:↥(P ⁻¹' {baseValue Ω f (patchEmbed Ω f T j k z)})))=
      (fun i:Fin n=>(⟨patchLift hP Ω f T j k i z,patch_lift_projection hP Ω f T j k i z⟩:
        ↥(P ⁻¹' {physicalPath Ω (sample j) f z.val 1}))) :=by
    funext i
    apply Subtype.ext
    exact global_lift_patch hP Ω f T hT i j k z
  have hB:Function.Bijective (E ∘ (fun i:Fin n=>(⟨globalLift hP Ω f T hT i (patchEmbed Ω f T j k z),
      global_lift_projection hP Ω f T hT i _⟩:↥(P ⁻¹' {baseValue Ω f (patchEmbed Ω f T j k z)})))) := by
    rw [hEq]
    exact patch_lift_bijective hP Ω f T j k z
  constructor
  · intro a b h
    exact hB.1 (congrArg E h)
  · intro y
    obtain ⟨a,ha⟩:=hB.2 (E y)
    exact ⟨a,E.injective ha⟩

end GeneralMultibrot.ActualPrimitivePseudoMeasurableLiftPatching
