/- Integrated genuine countable physical covering and measurable simultaneous vertical lifts. -/
module
public import GeneralMultibrot.ActualPrimitiveFactorCoverChain
public import GeneralMultibrot.ActualPrimitiveUpperEndAndLiftChain
public import Mathlib.Topology.Compactness.Lindelof
public import GeneralMultibrot.ActualPrimitivePhysicalContactAtlas
public import Mathlib.Topology.Homotopy.Lifting
@[expose] public section
section
/- Archived original PrimitiveCountablePhysicalCoverCharts SHA256 bc2878c37164f9fc7e3ff4a5527925c6f13e20876741886337160fd0ef76e0a7 -/

noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace GeneralMultibrot.PrimitiveCountablePhysicalCoverCharts
set_option maxHeartbeats 2600000
set_option Elab.async false
variable {X S:Type*}[TopologicalSpace X][TopologicalSpace S]
variable (P:S→X)(n:ℕ)

structure Chart where
  U:Set X
  openU:IsOpen U
  sections : U→Fin n→S
  section_cont : ∀i,Continuous (fun x=>sections x i)
  section_proj : ∀x i,P (sections x i)=x.val
  every_fiber : ∀x:U,Function.Bijective (fun i:Fin n=>(⟨sections x i,section_proj x i⟩:↥(P ⁻¹' {x.val})))

variable (hP:IsCoveringMap P)(hFin:∀x:X,(P ⁻¹' {x}).Finite)(hCard:∀x:X,Nat.card ↥(P ⁻¹' {x})=n)

include hP hFin hCard in
/-- Real covering trivializations, numbered by the fixed actual
physical fiber cardinal. -/
theorem local_numbered_chart (x:X):∃T:Chart P n,x∈T.U:=by
  obtain ⟨hDisc,U,hxU,hU,hPU,H,hH⟩:=hP x
  letI:Finite ↥(P ⁻¹' {x}):=(hFin x).to_subtype
  letI:Fintype ↥(P ⁻¹' {x}):=Fintype.ofFinite _
  let e:Fin n≃↥(P ⁻¹' {x}):=(Fintype.equivFinOfCardEq ((Nat.card_eq_fintype_card).symm.trans (hCard x))).symm
  let f:U→Fin n→S:=fun z i=>(H.symm (z,e i)).val
  have hProj(z:U)(i:Fin n):P (f z i)=z.val:=by
    have hv:=hH (H.symm (z,e i))
    rw [H.apply_symm_apply] at hv
    exact hv.symm
  refine ⟨⟨U,hU,f,fun i=>continuous_subtype_val.comp (H.symm.continuous.comp (continuous_id.prodMk continuous_const)),hProj,?_⟩,hxU⟩
  intro z
  constructor
  · intro i j he
    have hF:f z i=f z j:=congrArg (fun q:↥(P ⁻¹' {z.val})=>q.val) he
    have hH':H.symm (z,e i)=H.symm (z,e j):=Subtype.ext hF
    exact e.injective (congrArg Prod.snd (H.symm.injective hH'))
  · intro v
    let w:P ⁻¹' U:=⟨v.val,by change P v.val∈U;rw [v.property];exact z.property⟩
    obtain ⟨i,hi⟩:=e.surjective (H w).2
    have hz:(H w).1=z:=Subtype.ext ((hH w).trans v.property)
    have he:(z,e i)=H w:=Prod.ext hz.symm hi
    refine ⟨i,Subtype.ext ?_⟩
    change (H.symm (z,e i)).val=v.val
    rw [he,H.symm_apply_apply]

include hP hFin hCard in
/-- Actual numbered covering charts admit a countable cover in the
physical second countable base. -/
theorem countable_numbered_chart_cover [SecondCountableTopology X][Nonempty X]:
    ∃T:ℕ→Chart P n,∀x:X,∃k,x∈(T k).U:=by
  choose T hT using local_numbered_chart P n hP hFin hCard
  have hCov:(univ:Set X)⊆⋃x,(T x).U:=fun x _=>mem_iUnion.2 ⟨x,hT x⟩
  obtain ⟨k,hk⟩:=isLindelof_univ.indexed_countable_subcover (fun x=>(T x).U) (fun x=>(T x).openU) hCov
  refine ⟨fun j=>T (k j),fun x=>mem_iUnion.1 (hk trivial)⟩
end GeneralMultibrot.PrimitiveCountablePhysicalCoverCharts

end

section
/- Archived original PrimitiveVerticalInitialSamples SHA256 053a948c8da23c823750e416e77921912f45bba477393dca46ce5049cd3d339a -/

noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped unitInterval
namespace GeneralMultibrot.PrimitiveVerticalInitialSamples
open GeneralMultibrot.PrimitiveVerticalCoverLiftContinuity
set_option maxHeartbeats 2500000
set_option Elab.async false
variable (Ω:Set (ℝ×ℝ))

def sample (j:ℕ):ℝ:=1/(j+2:ℝ)
lemma sample_pos (j:ℕ):0<sample j:=by unfold sample;positivity
lemma sample_lt_one (j:ℕ):sample j<1:=by
  unfold sample
  have h:1<(j:ℝ)+2:=by linarith [show 0≤(j:ℝ) by positivity]
  exact (div_lt_one (by positivity)).2 h

def goodSample (j:ℕ):Set ℝ:={x|∀t∈Ioc (0:ℝ) (sample j),(x,t)∈Ω}

/-- A fixed rational sampling height lies in the initial regular
vertical component exactly on a Borel set. The bad event is a
countable union of closed projections over compact height windows. -/
theorem good_sample_measurable (hΩ:IsOpen Ω)(j:ℕ):MeasurableSet (goodSample Ω j):=by
  let B:(n:ℕ)→Set (ℝ×Icc (sample n) (sample j)):=fun n=>{q|(q.1,q.2.val)∉Ω}
  have hB(n:ℕ):IsClosed (B n):=hΩ.isClosed_compl.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have he:(goodSample Ω j)ᶜ=⋃n:ℕ,Prod.fst '' B n:=by
    ext x
    constructor
    · intro hx
      change ¬∀t∈Ioc (0:ℝ) (sample j),(x,t)∈Ω at hx
      push_neg at hx
      obtain ⟨t,ht,hNot⟩:=hx
      obtain ⟨n,hn⟩:=exists_nat_one_div_lt ht.1
      have hL:sample n<t:=lt_of_le_of_lt (by unfold sample;apply div_le_div_of_nonneg_left zero_le_one (by positivity);linarith) hn
      exact mem_iUnion.2 ⟨n,(x,⟨t,hL.le,ht.2⟩),hNot,rfl⟩
    · intro h
      obtain ⟨n,⟨q,hq,rfl⟩⟩:=mem_iUnion.1 h
      intro hx
      exact hq (hx q.2.val ⟨(sample_pos n).trans_le q.2.property.1,q.2.property.2⟩)
  have hm:MeasurableSet ((goodSample Ω j)ᶜ):=by
    rw [he];apply MeasurableSet.iUnion;intro n
    letI:CompactSpace (Icc (sample n) (sample j)):=isCompact_iff_compactSpace.mp (isCompact_Icc:IsCompact (Icc (sample n) (sample j)))
    exact (isClosedMap_fst_of_compactSpace _ (hB n)).measurableSet
  exact hm.of_compl

def firstSample (j:ℕ):Set ℝ:=goodSample Ω j\⋃i<j,goodSample Ω i

theorem first_sample_measurable (hΩ:IsOpen Ω)(j:ℕ):MeasurableSet (firstSample Ω j):=
  (good_sample_measurable Ω hΩ j).diff (MeasurableSet.iUnion fun i=>MeasurableSet.iUnion fun _=>good_sample_measurable Ω hΩ i)

theorem first_samples_disjoint:Pairwise (Disjoint on firstSample Ω):=by
  intro i j hij
  apply disjoint_left.2
  intro x hx hy
  rcases lt_or_gt_of_ne hij with h|h
  · exact hy.2 (mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨h,hx.1⟩⟩)
  · exact hx.2 (mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨h,hy.1⟩⟩)

/-- Every true initial regular vertical interval contains a genuine
first numbered sampling height. -/
theorem actual_initial_sample_exists {x r:ℝ}(hr:0<r)(hAll:∀t∈Ioc (0:ℝ) r,(x,t)∈Ω):
    ∃j,x∈firstSample Ω j:=by
  classical
  obtain ⟨j,hj⟩:=exists_nat_one_div_lt hr
  have hSm:sample j<r:=lt_of_le_of_lt (by unfold sample;apply div_le_div_of_nonneg_left zero_le_one (by positivity);linarith) hj
  have hEx:∃j,x∈goodSample Ω j:=⟨j,fun t ht=>hAll t ⟨ht.1,ht.2.trans hSm.le⟩⟩
  let k:=Nat.find hEx
  refine ⟨k,Nat.find_spec hEx,?_⟩
  intro h
  obtain ⟨i,h'⟩:=mem_iUnion.1 h
  obtain ⟨hi,he⟩:=mem_iUnion.1 h'
  exact Nat.find_min hEx (show i<Nat.find hEx from hi) he

def sampleDomain (j:ℕ):Set (ℝ×ℝ):=Prod.fst ⁻¹' firstSample Ω j∩verticalDomain Ω (sample j)
def initialDomain:Set (ℝ×ℝ):=⋃j,sampleDomain Ω j

theorem sample_domain_measurable (hΩ:IsOpen Ω)(j:ℕ):MeasurableSet (sampleDomain Ω j):=
  ((first_sample_measurable Ω hΩ j).preimage measurable_fst).inter
    ((vertical_domain_open Ω (sample j) hΩ).measurableSet)

theorem initial_domain_measurable (hΩ:IsOpen Ω):MeasurableSet (initialDomain Ω):=
  MeasurableSet.iUnion (sample_domain_measurable Ω hΩ)

/-- Every height of every true initial regular physical prefix is
contained in the single first-sample component. Thus all retained
pieces are included in this measurable domain, without a measurable
choice of the retained final contact. -/
theorem actual_prefix_in_initial_domain {x t:ℝ}(ht:0<t)(hAll:∀s∈Ioc (0:ℝ) t,(x,s)∈Ω):
    (x,t)∈initialDomain Ω:=by
  obtain ⟨j,hj⟩:=actual_initial_sample_exists Ω ht hAll
  refine mem_iUnion.2 ⟨j,hj,?_⟩
  intro u
  have hLow:0<sample j+(u:ℝ)*(t-sample j):=by
    have h:=mul_nonneg (sub_nonneg.2 u.property.2) (sample_pos j).le
    by_cases hu:(u:ℝ)=0
    · rw [hu];simp [sample_pos]
    · nlinarith [mul_pos (lt_of_le_of_ne u.property.1 (Ne.symm hu)) ht]
  have hTop:sample j+(u:ℝ)*(t-sample j)≤max (sample j) t:=by
    rcases le_total (sample j) t with hh|hh
    · rw [max_eq_right hh];nlinarith [mul_le_mul_of_nonneg_right u.property.2 (sub_nonneg.2 hh)]
    · rw [max_eq_left hh];nlinarith [mul_nonpos_of_nonneg_of_nonpos u.property.1 (sub_nonpos.2 hh)]
  rcases le_total (sample j) t with h|h
  · exact hAll _ ⟨hLow,by rwa [max_eq_right h] at hTop⟩
  · exact hj.1 _ ⟨hLow,by rwa [max_eq_left h] at hTop⟩
end GeneralMultibrot.PrimitiveVerticalInitialSamples

end

section
/- Archived original PrimitiveMeasurableLiftPatching SHA256 0b533df96529d09027d5469c09ff6f2a07cbf65ed49f5fcec2e4adbfb135ff17 -/

noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped unitInterval
open GeneralMultibrot.PrimitiveCountablePhysicalCoverCharts
open GeneralMultibrot.PrimitiveVerticalInitialSamples
open GeneralMultibrot.PrimitiveVerticalCoverLiftContinuity
namespace GeneralMultibrot.PrimitiveMeasurableLiftPatching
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

end GeneralMultibrot.PrimitiveMeasurableLiftPatching

end
