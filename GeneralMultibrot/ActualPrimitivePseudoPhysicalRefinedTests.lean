/- The corrected finite refined tests specialized to the literal
physical option-indexed cycle charts. All source ends are unchanged;
the only reindexing is the actual finite cyclic phase map. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoUniformMetricTests
public import GeneralMultibrot.ActualPrimitivePseudoNarrowLowSystem
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function MeasureTheory Metric
open scoped ENNReal Classical
open GeneralMultibrot
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualEndMetric GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open GeneralMultibrot.ActualPrimitivePseudoOriginalCoreComponents
open GeneralMultibrot.ActualPrimitivePseudoOriginalEndModels GeneralMultibrot.ActualPrimitivePseudoEndDensity
open GeneralMultibrot.ActualPrimitivePseudoUniformMetricTests GeneralMultibrot.ActualPrimitiveCycleIndex
namespace GeneralMultibrot.ActualPrimitivePseudoPhysicalRefinedTests
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem actual_pseudo_uniform_refined_physical_tests
    {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:ℕ→PseudoMarked d p c φ}
    (R:RefiningPseudoMarks M)(hd:2≤d)[Fintype ((M 0).level (τ*p))]
    {U:Set ℂ}{K:Fin p→Set ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)
    {Λ:ℝ}(hΛ:0<Λ)
    (E:∀Y:(M 0).level (τ*p),
      PseudoEndModel (((criticalIter d c∘φ)^[τ*p]) ⁻¹' physicalDomain U K) (pseudoOriginalCore Y)
        (P (some (phase ((M 0).over Y)))) ((criticalIter d c∘φ)^[τ*p])
        (h (some (phase ((M 0).over Y)))) Λ (((M 0).actualTower hd).deg d (τ*p) Y))
    {ι:Type}[Fintype ι](phaseOf:ι→ZMod p)(C:ι→Set ℝ)(ε B:ι→ℝ)
    (hTest:∀j,0<ε j∧ε j≤1/8∧0≤B j∧8*ε j*(B j+1)≤1)
    (hPer:∀j,∀x:ℝ,∀v:ℤ,infDist (x+(1/h (some (phase (phaseOf j))))*(v:ℝ)) (C j)≤1↔infDist x (C j)≤1)
    (hEnergy:∀j,(∫⁻z,(density (1/h (some (phase (phaseOf j)))) {x|infDist x (C j)≤1} z)^2)≤ENNReal.ofReal (B j)):
    ∃O:(M 0).level (τ*p)→Set ℂ,(∀Y,IsOpen (O Y)∧pseudoOriginalCore Y⊆O Y)∧
      (∀Y j,∀z∈O Y∩(((criticalIter d c∘φ)^[τ*p]) ⁻¹' physicalDomain U K),
        ∃u∈S (E Y).h,(E Y).P u=z∧
          (E Y).T u∈S (min (ε j*h (some (phase ((M 0).over Y)))) (L.k (some (phase ((M 0).over Y))))))∧
      ∃m₀,∀m≥m₀,∀W:(M m).level (τ*p),∃Y:(M 0).level (τ*p),
        (M 0).over Y=(M m).over W∧closure W.val⊆O Y∧
        ((M m).actualTower hd).deg d (τ*p) W=((M 0).actualTower hd).deg d (τ*p) Y∧
        ∀j,phaseOf j=(M m).over W→
          ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧
          (∫⁻z,ρ z^2 ∂((ENNReal.ofReal Λ)⁻¹ • (volume:Measure ℂ)))≤ENNReal.ofReal
            (((M m).actualTower hd).deg d (τ*p) W*(B j+1))∧
          QRTargetLiftMetricControl (E Y).P (E Y).R (h (some (phase ((M 0).over Y)))) (ε j) (C j) ρ:=by
  exact actual_pseudo_uniform_refined_metric_tests (τ:=τ) R hd
    (X:=((criticalIter d c∘φ)^[τ*p]) ⁻¹' physicalDomain U K)
    (P:=fun i:ZMod p=>P (some (phase i))) (h:=fun i:ZMod p=>h (some (phase i)))
    (fun i:ZMod p=>H.pos (some (phase i))) hΛ E
    (fun i=>L.k (some (phase i))) (fun i=>L.pos _) phaseOf C ε B hTest hPer hEnergy

end GeneralMultibrot.ActualPrimitivePseudoPhysicalRefinedTests
