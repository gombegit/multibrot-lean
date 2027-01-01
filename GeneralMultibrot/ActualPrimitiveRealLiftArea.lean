/- Separate generic geometric area proof, independent of the chosen actual measured lift field. -/
module
public import GeneralMultibrot.GaloisMeasure
public import GeneralMultibrot.ActualPrimitivePseudoRealMetric
@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory Complex
open scoped ENNReal
open GeneralMultibrot.GaloisMeasure GeneralMultibrot.ActualPrimitivePseudoRealMetric
namespace GeneralMultibrot.ActualPrimitiveRealLiftArea
set_option maxHeartbeats 2300000
set_option Elab.async false
variable {S:Type*}[TopologicalSpace S][PolishSpace S][MeasurableSpace S][BorelSpace S]
variable {G:S→ℂ}(hG:Continuous G)
variable {AS:Measure S}(hA:∀B,MeasurableSet B→AS B=∫⁻ z,((B∩G ⁻¹' {z}).encard:ℝ≥0∞))

include hA hG in
/-- On an actual projection-injective Borel patch, sheet-count area
equals true physical area of its image. -/
theorem area_of_injective_patch {B:Set S}(hB:MeasurableSet B)(hi:InjOn G B):
    AS B=volume (G '' B):=by
  have hIm:MeasurableSet (G '' B):=hB.image_of_continuousOn_injOn hG.continuousOn hi
  rw [hA B hB]
  have hEq:(fun z:ℂ=>((B∩G ⁻¹' {z}).encard:ℝ≥0∞))=(G '' B).indicator 1:=by
    funext y
    by_cases hy:y∈G '' B
    · obtain ⟨z,hz,rfl⟩:=hy
      have hS:B∩G ⁻¹' {G z}={z}:=by
        ext u
        constructor
        · intro hu
          exact hi hu.1 hz hu.2
        · rintro rfl
          exact ⟨hz,rfl⟩
      rw [hS,indicator_of_mem (mem_image_of_mem _ hz)]
      simp
    · have hS:B∩G ⁻¹' {y}=∅:=eq_empty_of_forall_notMem fun z hz=>hy ⟨z,hz.1,hz.2⟩
      rw [hS,indicator_of_notMem hy]
      simp
  rw [hEq]
  change (∫⁻ z:ℂ,(G '' B).indicator (fun _=>(1:ℝ≥0∞)) z)=_
  rw [lintegral_indicator_const hIm,one_mul]

include hG hA in
/-- The accurate area formula on an arbitrary Borel parameter slice
of an actual injective lifted field. Its projected real-differentiable map
need not be globally injective and may have many distinct sheets. -/
theorem actual_real_lift_area (hLocal:∀z:S,∃V∈𝓝 z,InjOn G V)
    {E:Set ℂ}(hE:MeasurableSet E){g:ℂ→ℂ}
    (hg:∀z∈E,DifferentiableAt ℝ g z)
    (L:E→S)(hL:Measurable L)(hInj:Function.Injective L)(hEq:∀z:E,G (L z)=g z.val):
    ∫⁻ z in E,realJacobianDensity g z=AS (range L):=by
  letI:StandardBorelSpace E:=hE.standardBorel
  obtain ⟨B,hB,hDis,hAll,hBi⟩:=exists_pieces hLocal
  let T:ℕ→Set E:=fun i=>L ⁻¹' B i
  have hT(i:ℕ):MeasurableSet (T i):=(hB i).preimage hL
  have hTdis:Pairwise (Disjoint on T):=fun i j hn=>(hDis hn).preimage L
  have hTAll:(⋃i,T i)=univ:=by
    change (⋃i,L ⁻¹' B i)=univ
    rw [←preimage_iUnion,hAll,preimage_univ]
  let A:ℕ→Set ℂ:=fun i=>Subtype.val '' T i
  let C:ℕ→Set S:=fun i=>L '' T i
  have hAm(i:ℕ):MeasurableSet (A i):=(MeasurableEmbedding.subtype_coe hE).measurableSet_image.2 (hT i)
  have hCm(i:ℕ):MeasurableSet (C i):=(hT i).image_of_measurable_injOn hL hInj.injOn
  have hAdis:Pairwise (Disjoint on A):=fun i j hn=>disjoint_image_of_injective Subtype.val_injective (hTdis hn)
  have hCdis:Pairwise (Disjoint on C):=fun i j hn=>disjoint_image_of_injective hInj (hTdis hn)
  have hAall:(⋃i,A i)=E:=by
    change (⋃i,Subtype.val '' T i)=E
    rw [←image_iUnion,hTAll,image_univ,Subtype.range_coe]
  have hCall:(⋃i,C i)=range L:=by
    change (⋃i,L '' T i)=range L
    rw [←image_iUnion,hTAll,image_univ]
  have hAeq(i:ℕ):∫⁻ z in A i,realJacobianDensity g z=AS (C i):=by
    have hCsub:C i⊆B i:=by
      rintro _ ⟨z,hz,rfl⟩
      exact hz
    have hCinj:InjOn G (C i):=(hBi i).mono hCsub
    have hGinj:InjOn g (A i):=by
      rintro _ ⟨z,hz,rfl⟩ _ ⟨v,hv,rfl⟩ he
      apply congrArg Subtype.val
      apply hInj
      apply hCinj (mem_image_of_mem _ hz) (mem_image_of_mem _ hv)
      exact (hEq z).trans (he.trans (hEq v).symm)
    have hIm:G '' C i=g '' A i:=by
      change G '' (L '' T i)=g '' (Subtype.val '' T i)
      rw [image_image,image_image]
      exact image_congr (fun z hz=>hEq z)
    rw [area_of_injective_patch hG hA (hCm i) hCinj,hIm]
    exact actual_real_jacobian_area (hAm i)
      (fun _ hz=>hg _ (by obtain ⟨v,hv,rfl⟩:=hz;exact v.property)) hGinj
  calc
    _ = ∑' i,∫⁻ z in A i,realJacobianDensity g z:=by
      conv_lhs=> rw [←hAall,lintegral_iUnion hAm hAdis]
    _ = ∑' i,AS (C i):=tsum_congr hAeq
    _ = AS (range L):=by rw [←hCall,measure_iUnion hCdis hCm]

end GeneralMultibrot.ActualPrimitiveRealLiftArea
