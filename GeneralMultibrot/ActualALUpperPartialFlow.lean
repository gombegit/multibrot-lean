/- Recovery reconstruction: chartwise true upper physical area for
an injective Borel field whose physical projection is holomorphic
only along the actual joint lifted domain. The original full-box
derivative assumption is replaced by the exact local differentiability
actually needed in the existing area proof. -/
module
public import GeneralMultibrot.ActualPrimitiveLiftFlowMechanics
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Classical ENNReal
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.ActualPrimitiveLiftArea
open GeneralMultibrot.ActualPrimitiveFiniteLiftFlow
namespace GeneralMultibrot.ActualALUpperPartialFlow
set_option maxHeartbeats 3500000
variable {S:Type}[TopologicalSpace S][PolishSpace S][MeasurableSpace S][BorelSpace S]
variable {G:S→ℂ}(hG:Continuous G)(hLocal:∀z:S,∃O∈𝓝 z,InjOn G O)
variable {AS:Measure S}(hA:∀B,MeasurableSet B→AS B=∫⁻ z,((B∩G ⁻¹' {z}).encard:ℝ≥0∞))
variable {m:ℕ}(X:Fin m→ℝ)(f:Fin m→ℂ→ℂ)
variable {U:Set ((Fin m×ℝ)×ℝ)}(hU:MeasurableSet U)
variable (hBox:∀z∈U,coord (m:=m) z∈Bx (X z.1.1))
variable (L:U→S)(hL:Measurable L)(hInj:Injective L)
variable (hPr:∀z:U,G (L z)=f z.val.1.1 (coord z.val))
variable (hDiff:∀z∈U,DifferentiableAt ℂ (f z.1.1) (coord z))
include hU hBox hL hInj hPr hDiff hG hLocal hA in
theorem actual_partial_selected_flow_area (B:Set S)(hB:MeasurableSet B)(z₀:S):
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
      (fun z hz=>by
        have hh:=hDiff (reconstruct j z) hz.1
        change DifferentiableAt ℂ (f j) (coord (reconstruct j z)) at hh
        simpa only [coord_reconstruct] using hh)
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

include hU hBox hL hInj hPr hDiff hG hLocal hA in
/-- The actual proof supplies the exact Flow field required by the
retained-walk Cover: true position, projection derivative, and
area-energy with κ=1. -/
def actualPartialFlow (z₀:S):GeneralMultibrot.PrimitiveQuantitative.Flow (lm X) AS 1 where
  pos:=pos L z₀
  speed:=speed U f
  pos_meas:=pos_measurable hU L hL z₀
  speed_meas:=speed_measurable f hU
  area_le B hB:=by
    rw [one_mul]
    exact actual_partial_selected_flow_area hG hLocal hA X f hU hBox L hL hInj hPr hDiff B hB z₀


end GeneralMultibrot.ActualALUpperPartialFlow
