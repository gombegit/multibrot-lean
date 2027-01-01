/- The corrected-map omitted-end metric tests are selected before any
positive physical source contour. A finite family of target periodic
supports is arbitrary here; the later actual selected class theorem
supplies exactly those supports. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoEndDensity
public import GeneralMultibrot.ActualPrimitivePseudoMetricControl
public import GeneralMultibrot.ActualPrimitivePseudoUniformCoreCutoff
public import GeneralMultibrot.ActualPrimitivePseudoLowSeeds
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function MeasureTheory Metric
open scoped ENNReal Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualEndMetric
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open GeneralMultibrot.ActualPrimitivePseudoOriginalCoreComponents GeneralMultibrot.ActualPrimitivePseudoUniformCoreCutoff
open GeneralMultibrot.ActualPrimitivePseudoOriginalEndModels GeneralMultibrot.ActualPrimitivePseudoEndDensity
open GeneralMultibrot.ActualPrimitivePseudoLowSeeds GeneralMultibrot.ActualPrimitiveCycleIndex
namespace GeneralMultibrot.ActualPrimitivePseudoUniformMetricTests
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:ℕ→PseudoMarked d p c φ}
local notation "n"=>τ*p
local notation "G"=>(criticalIter d c∘φ)^[n]

theorem actual_pseudo_uniform_refined_metric_tests (R:RefiningPseudoMarks M)(hd:2≤d)
    [Fintype ((M 0).level n)]{X:Set ℂ}{P:ZMod p→ℂ→ℂ}{h:ZMod p→ℝ}(hh:∀i,0<h i)
    {Λ:ℝ}(hΛ:0<Λ)
    (E:∀Y:(M 0).level n,PseudoEndModel X (pseudoOriginalCore Y)
      (P ((M 0).over Y)) G (h ((M 0).over Y)) Λ (((M 0).actualTower hd).deg d n Y))
    (Lk:ZMod p→ℝ)(hLk:∀i,0<Lk i)
    {ι:Type}[Fintype ι](phaseOf:ι→ZMod p)(C:ι→Set ℝ)(ε L:ι→ℝ)
    (hTest:∀j,0<ε j∧ε j≤1/8∧0≤L j∧8*ε j*(L j+1)≤1)
    (hPer:∀j,∀x:ℝ,∀v:ℤ,infDist (x+(1/h (phaseOf j))*(v:ℝ)) (C j)≤1↔infDist x (C j)≤1)
    (hEnergy:∀j,(∫⁻z,(density (1/h (phaseOf j)) {x|infDist x (C j)≤1} z)^2)≤ENNReal.ofReal (L j)):
    ∃O:(M 0).level n→Set ℂ,(∀Y,IsOpen (O Y)∧pseudoOriginalCore Y⊆O Y)∧
      (∀Y j,∀z∈O Y∩X,∃u∈S (E Y).h,(E Y).P u=z∧
        (E Y).T u∈S (min (ε j*h ((M 0).over Y)) (Lk ((M 0).over Y))))∧
      ∃m₀,∀m≥m₀,∀W:(M m).level n,∃Y:(M 0).level n,
        (M 0).over Y=(M m).over W∧closure W.val⊆O Y∧
        ((M m).actualTower hd).deg d n W=((M 0).actualTower hd).deg d n Y∧
        ∀j,phaseOf j=(M m).over W→
          ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧
          (∫⁻z,ρ z^2 ∂((ENNReal.ofReal Λ)⁻¹ • (volume:Measure ℂ)))≤ENNReal.ofReal
            (((M m).actualTower hd).deg d n W*(L j+1))∧
          QRTargetLiftMetricControl (E Y).P (E Y).R (h ((M 0).over Y)) (ε j) (C j) ρ:=by
  classical
  let test(Y:(M 0).level n)(j:ι):ℝ:=min (ε j*h ((M 0).over Y)) (Lk ((M 0).over Y))
  have hPos(Y:(M 0).level n)(j:ι):0<test Y j:=lt_min (mul_pos (hTest j).1 (hh _)) (hLk _)
  choose O hOo hKO hSeeds using fun Y=>actual_source_all_low_tests (E Y).source.af (E Y).source.onto (E Y).Tm (E Y).low (test Y) (hPos Y)
  refine ⟨O,fun Y=>⟨hOo Y,hKO Y⟩,hSeeds,?_⟩
  obtain ⟨m₀,hC⟩:=actual_pseudo_uniform_refined_end_with_degree R hd O hOo hKO
  refine ⟨m₀,fun m hm W=>?_⟩
  obtain ⟨Y,hY,hW,hDeg⟩:=hC m hm W
  refine ⟨Y,hY,hW,hDeg,?_⟩
  intro j hj
  have hEq:phaseOf j=(M 0).over Y:=hj.trans hY.symm
  have hP:=hPer j
  have hEner:=hEnergy j
  rw[hEq] at hP hEner
  obtain ⟨ρ,hρ,hA,hLen⟩:=actual_pseudo_end_density (E Y) (hh _) hΛ hP
    (hTest j).2.2.1 (hTest j).1.le (hTest j).2.1 (hTest j).2.2.2 hEner
  rw[hDeg]
  exact ⟨ρ,hρ,hA,hLen⟩
end GeneralMultibrot.ActualPrimitivePseudoUniformMetricTests
