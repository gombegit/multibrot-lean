/- Actual finite test choices and positive contour cutoff for corrected physical source, with normalized degree-dependent physical area. The actual all selected-end supports supply the generic real tests. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoAllEndTests
public import GeneralMultibrot.ActualPrimitivePseudoPhysicalRefinedTests
public import GeneralMultibrot.ActualPrimitivePseudoUniformFineNumerics
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitivePseudoOriginalEndModels
open GeneralMultibrot.ActualPrimitivePseudoPhysicalRefinedTests GeneralMultibrot.ActualPrimitivePseudoOriginalCoreComponents GeneralMultibrot.ActualPrimitivePseudoUniformMetricTests
open GeneralMultibrot.ActualPrimitivePseudoAllEndTests GeneralMultibrot.CanonicalPeriodicGapArea GeneralMultibrot.PrimitiveActualEndMetric
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open GeneralMultibrot.ActualPrimitiveCycleIndex GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.ActualPrimitivePseudoNarrowLowSystem
namespace GeneralMultibrot.ActualPrimitivePseudoUniformFineSetupAfter
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:ℕ→PseudoMarked d p c φ}
variable (R:RefiningPseudoMarks M)(hd:2≤d)[Fintype ((M 0).level (τ*p))]
variable {U:Set ℂ}{K:Fin p→Set ℂ}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
local notation "Y₀"=>physicalDomain U K
local notation "n"=>τ*p
local notation "F₀"=>(criticalIter d c∘φ)^[n]
variable (C:PhysicalHoles U K)(H:Sys (physicalDomain U K) (physicalF U K) P h)
    (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable {κ Λ w Wout Cerr:ℝ}(hΛ:0<Λ)(A:Arcs p κ w Wout Cerr)(b:A.Arc→Arc P h)
variable (hneq:∀α β,α≠β→¬(b α).Eqv (b β))
    (hWt:∀α,A.X α=(b α).wid-2)(hB:∀α,(b α).e=some (phase (A.asrc α)))
    (hLw:∀i,A.lw i=1/h (some (phase i)))
variable (DModel:∀Y:(M 0).level (τ*p),
    PseudoEndModel (((criticalIter d c∘φ)^[τ*p]) ⁻¹' physicalDomain U K) (pseudoOriginalCore Y)
      (P (some (phase ((M 0).over Y)))) ((criticalIter d c∘φ)^[τ*p]) (h (some (phase ((M 0).over Y))))
      Λ (((M 0).actualTower hd).deg d (τ*p) Y))
variable (y:Fin p→ℝ)(hy:∀i,0<y i)(prior:ℕ)

include R C Ex hneq hWt hB hLw hy hΛ in
/-- The actual tests and original-source seeds work simultaneously
on one true fine contour, with positive common selected-class
cutoff margin. This packages the exact constants and physical
neighborhood conditions needed by the actual Base geometry. -/
theorem actual_pseudo_uniform_final_fine_setup_after:
    ∃L Lsmall:LowSystem H,
    (∀i:Fin p,L.k (some i)<y i)∧
    ∃l r:∀j:EndTest A,j.val.2→ℝ,∃ε:EndTest A→ℝ,∃δ>0,
      (∀i,δ<h i/2∧δ≤L.k i)∧(∀j,δ≤ε j*h (e A j))∧
      (∀j u,Icc (l j u) (r j u)⊆(b u.val).J)∧
      (∀j u,∀z∈S (h (b u.val).e),z.re∈Icc (l j u) (r j u)→h (b u.val).e-δ<z.im→
        (b u.val).T z∈S (L.k (b u.val).f))∧
      (∀i j z v,z∈S (h i)→v∈S (Lsmall.k j)→P i z=P j v→z.im<δ∨h i-δ<z.im)∧
      ∃η:ℝ,0<η∧η+η<1∧(∀α,2*(η+η)*((b α).wid+1)≤1)∧
      ∃O:(M 0).level n→Set ℂ,(∀Y,IsOpen (O Y)∧pseudoOriginalCore Y⊆O Y)∧
      (∀Y j,∀z∈O Y∩(F₀ ⁻¹' Y₀),∃u∈S (DModel Y).h,(DModel Y).P u=z∧
        (DModel Y).T u∈S (min (ε j*h (some (phase ((M 0).over Y)))) (L.k (some (phase ((M 0).over Y))))))∧
      ∃m:ℕ,0<m∧prior≤m∧(∀i:Fin p,y i/(m+1:ℝ)<min (L.k (some i)/2) (min (Lsmall.k (some i)) (η*h (some i))))∧
      ∀W:(M m).level n,∃Y:(M 0).level n,(M 0).over Y=(M m).over W∧closure W.val⊆O Y∧
        ((M m).actualTower hd).deg d n W=((M 0).actualTower hd).deg d n Y∧
        ∀j:EndTest A,j.val.1=(M m).over W→
          ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧
          (∫⁻z,ρ z^2 ∂((ENNReal.ofReal Λ)⁻¹ • (volume:Measure ℂ)))≤ENNReal.ofReal (((M m).actualTower hd).deg d n W*(budget A j+1))∧
          QRTargetLiftMetricControl (DModel Y).P (DModel Y).R (h (some (phase ((M 0).over Y)))) (ε j)
            ((·/(h (some (phase ((M 0).over Y))))) '' Cm (fun u=> -r j u) (fun u=> -l j u)) ρ:=by
  classical
  let η₀:Option (Fin p)→ℝ:=fun e=>e.elim 1 y
  have hη₀:∀e,0<η₀ e:=by rintro (_|i);exact one_pos;exact hy i
  obtain ⟨L,hL⟩:=actual_low_system_below C H Ex η₀ hη₀
  obtain ⟨l,r,ε,hTest,hLR,hEner,δ,hδ,hδH,hδE,hFar,Lsmall,hSmall,hMid⟩:=
    actual_all_selected_end_tests A C H L Ex b hneq hWt hB hLw
  have hWid(α:A.Arc):0<(b α).wid+1:=by
    linarith only [A.X_nonneg α,hWt α]
  obtain ⟨η,hη,hη1,hηCost⟩:=GeneralMultibrot.ActualPrimitivePseudoUniformFineSetup.actual_pseudo_uniform_eta (fun α:A.Arc=>(b α).wid) hWid
  let Ctest:EndTest A→Set ℝ:=fun j=>(·/(h (e A j))) '' Cm (fun u=> -r j u) (fun u=> -l j u)
  have hpTest(j:EndTest A):∀x:ℝ,∀v:ℤ,infDist (x+(1/h (some (phase j.val.1)))*(v:ℝ)) (Ctest j)≤1↔infDist x (Ctest j)≤1:=
    (hEner j).1
  have hETest(j:EndTest A):(∫⁻z,(density (1/h (some (phase j.val.1))) {x|infDist x (Ctest j)≤1} z)^2)≤ENNReal.ofReal (budget A j):=
    (hEner j).2
  obtain ⟨O,hO,hSeeds,m₀,hRef⟩:=actual_pseudo_uniform_refined_physical_tests (τ:=τ) R hd H L hΛ DModel
    (fun j:EndTest A=>j.val.1) Ctest ε (budget A) hTest hpTest hETest
  let t:Fin p→ℝ:=fun i=>min (L.k (some i)/2) (min (Lsmall.k (some i)) (η*h (some i)))
  have ht:∀i,0<t i:=fun i=>lt_min (half_pos (L.pos _)) (lt_min (Lsmall.pos _) (mul_pos hη (H.pos _)))
  obtain ⟨m,hm,hmSmall⟩:=GeneralMultibrot.ActualPrimitivePseudoUniformFineSetup.actual_pseudo_uniform_contour_below y t hy ht (max (max m₀ 1) prior)
  refine ⟨L,Lsmall,fun i=>hL (some i),l,r,ε,δ,hδ,hδH,hδE,fun j u=>(hLR j u).2,hFar,hMid,
    η,hη,hη1,hηCost,O,hO,hSeeds,m,Nat.zero_lt_one.trans_le ((le_max_right m₀ 1).trans ((le_max_left _ _).trans hm)),(le_max_right _ _).trans hm,hmSmall,?_⟩
  intro W
  obtain ⟨Y,hY,hW,hDeg,hMetric⟩:=hRef m ((le_max_left m₀ 1).trans ((le_max_left _ _).trans hm)) W
  refine ⟨Y,hY,hW,hDeg,fun j hj=>?_⟩
  obtain ⟨ρ,hρ,hArea,hTest⟩:=hMetric j hj
  have hC:Ctest j=((·/(h (some (phase ((M 0).over Y))))) '' Cm (fun u=> -r j u) (fun u=> -l j u)):=by
    simp only[Ctest,e,hj,←hY]
  exact ⟨ρ,hρ,hArea,hC ▸ hTest⟩

end GeneralMultibrot.ActualPrimitivePseudoUniformFineSetupAfter
