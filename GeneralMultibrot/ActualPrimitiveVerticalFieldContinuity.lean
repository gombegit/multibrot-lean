/- The genuine globally Borel lift field retains one covering sheet
along every actual open initial vertical component. Its selector
does not change with height or with boundary-contact times. -/
module
public import GeneralMultibrot.ActualPrimitiveMeasurableLiftChain
@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped unitInterval
open GeneralMultibrot.PrimitiveCountablePhysicalCoverCharts
open GeneralMultibrot.PrimitiveVerticalInitialSamples
open GeneralMultibrot.PrimitiveVerticalCoverLiftContinuity
open GeneralMultibrot.PrimitiveMeasurableLiftPatching
namespace GeneralMultibrot.ActualPrimitiveVerticalFieldContinuity
set_option maxHeartbeats 2300000
set_option Elab.async false
variable {X S:Type*}[TopologicalSpace X][TopologicalSpace S]
variable [MeasurableSpace X][BorelSpace X][MeasurableSpace S][BorelSpace S]
variable {P:S→X}{n:ℕ}(hP:IsCoveringMap P)
variable (Ω:Set (ℝ×ℝ))(f:C(Ω,X))(T:ℕ→Chart P n)
variable (hT:∀x:X,∃k,x∈(T k).U)

def fiberDomain (x:ℝ):Set ℝ:=(fun t:ℝ=>(x,t)) ⁻¹' initialDomain Ω
def verticalField (x:ℝ)(i:Fin n)(t:fiberDomain Ω x):S:=
  globalLift hP Ω f T hT i ⟨(x,t.val),t.property⟩

theorem initial_point_same_leaf (j:ℕ)(q q':verticalDomain Ω (sample j))(he:q.val.1=q'.val.1):
    initialPoint Ω f j q=initialPoint Ω f j q':=by
  change f (physicalPoint Ω (sample j) q 0)=f (physicalPoint Ω (sample j) q' 0)
  congr 1
  apply Subtype.ext
  simp [physicalPoint,affine,he]

include hT in
/-- One fixed actual chart/sample stratum contains the entire
selected fiberDomain of a single physical vertical coordinate. -/
theorem actual_same_vertical_patch (x:ℝ)(t₀:fiberDomain Ω x):
    ∃ j k,∀t:fiberDomain Ω x,∃q:stratum Ω f T j k,q.val.val=(x,t.val):=by
  let z₀:initialDomain Ω:=⟨(x,t₀.val),t₀.property⟩
  obtain ⟨⟨j,k,z⟩,hz⟩:=(whole_embed_bijective Ω f T hT).2 z₀
  have hZ:z.val.val=(x,t₀.val):=congrArg (fun v:initialDomain Ω=>v.val) hz
  have hSample:x∈firstSample Ω j:=by have h:=z.property.1;change z.val.val.1∈_ at h;rw [hZ] at h;exact h
  refine ⟨j,k,fun t=>?_⟩
  obtain ⟨j',hj,hV⟩:=mem_iUnion.1 t.property
  have he:j'=j:=by
    by_contra hn
    exact disjoint_left.1 (first_samples_disjoint Ω hn) hj hSample
  subst j'
  let q:verticalDomain Ω (sample j):=⟨(x,t.val),hV⟩
  have hSame:initialPoint Ω f j q=initialPoint Ω f j z.val:=
    initial_point_same_leaf Ω f j q z.val (congrArg Prod.fst hZ).symm
  have hC:initialPoint Ω f j q∈chartRegion T k:=hSame ▸ z.property.2
  exact ⟨⟨q,hSample,hC⟩,rfl⟩

/-- Genuine continuous physical path on each true selected initial
vertical interval. This allows the same Borel lifts to be used for
proper segment classes and retained bridge homotopies. -/
theorem actual_vertical_field_continuous (hΩ:IsOpen Ω)(x:ℝ)(i:Fin n):
    Continuous (verticalField hP Ω f T hT x i):=by
  by_cases hE : IsEmpty (fiberDomain Ω x)
  · letI:=hE
    exact continuous_of_discreteTopology
  let t₀ : fiberDomain Ω x := Classical.choice (not_isEmpty_iff.mp hE)
  obtain ⟨j,k,hPatches⟩:=actual_same_vertical_patch Ω f T hT x t₀
  choose q hq using hPatches
  have hqc:Continuous q:=by
    have hCo:Continuous (fun t:fiberDomain Ω x=>(q t).val.val):=by
      have he:(fun t:fiberDomain Ω x=>(q t).val.val)=(fun t:fiberDomain Ω x=>(x,t.val)):=funext hq
      rw [he];exact continuous_const.prodMk continuous_subtype_val
    exact continuous_induced_rng.2 (continuous_induced_rng.2 hCo)
  have hEq:(verticalField hP Ω f T hT x i)=patchLift hP Ω f T j k i ∘ q:=by
    funext t
    have he:(⟨(x,t.val),t.property⟩:initialDomain Ω)=patchEmbed Ω f T j k (q t):=Subtype.ext ((hq t).symm)
    unfold verticalField
    rw [he,global_lift_patch]
    rfl
  rw [hEq]
  exact (patch_lift_continuous hP Ω f T hΩ j k i).comp hqc

end GeneralMultibrot.ActualPrimitiveVerticalFieldContinuity
