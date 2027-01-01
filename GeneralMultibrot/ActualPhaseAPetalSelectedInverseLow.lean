/- At two consecutive actual marked levels with a central width
bound, construct the common physical ordinary child collars of the
parent half-funnel, the fixed-anchor gap, and child relative diameter
bounds. Constants depend only on degree, bounded relative period
and the given width bound, never on absolute period. -/
module
public import GeneralMultibrot.ActualPhysicalFilledOneBushAxesCycle
public import GeneralMultibrot.ActualPhysicalBushSelectedInverseLow
public import GeneralMultibrot.ActualPhaseAUniformSharedMetrics
public import GeneralMultibrot.ActualPhaseAFilledParentPair
public import GeneralMultibrot.ActualPhaseACapCriticalFiber
public import GeneralMultibrot.ActualPhaseAOneBushPhysicalData
public import GeneralMultibrot.ActualPhysicalFilledOneBushAxes
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerAnnulus GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualGRAllPhasePeripheralWidth GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.CanonicalHyperbolic
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.CanonicalCoreArea
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

theorem actual_PhaseA_petal_selected_inverse_low {d p q r:ℕ}(hd:2≤d)(hq:2≤q)(hr:2≤r)
    {c y y₂:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p)
    (hyN:ExactPeriodicPoint d c y₂ (p*q)){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lmid:LittleReturn d c (p*q))(Lnext:LittleReturn d c ((p*q)*r))
    (O:ReturnGeom Lold)(G:ReturnGeom Lmid)(Gnext:ReturnGeom Lnext)
    (St:CellSystem hd c 1 Lold X)
    (N:CellSystem hd c 1 Lmid (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (Nnext:CellSystem hd c 1 Lnext ((X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y))∪
      range (fun i:Fin (p*q)=>(criticalIter d c)^[i.val] y₂)))
    (hSub:littleFill Lmid⊆littleFill Lold)(hSubNext:littleFill Lnext⊆littleFill Lmid)(i:Fin p)
    (B':FilledEnd (flowerComplement Lmid 1) (actualFlower Lmid i))
    (A':FilledEnd (((criticalIter d c)^[p])⁻¹'(flowerComplement Lmid 1))
      (connectedComponentIn (((criticalIter d c)^[p])⁻¹'(actualFlower Lmid i)) ((criticalIter d c)^[i.val] N.y)))
    (R:MarkedReturn A' B' ((criticalIter d c)^[p]) d)(J:NestedInclusion A' B')
    (hKK:actualFlower Lmid i⊆connectedComponentIn (((criticalIter d c)^[p])⁻¹'(actualFlower Lmid i))
      ((criticalIter d c)^[i.val] N.y))
    {b:ℂ}{j:Fin q}
    (hb:b∈connectedComponentIn (((criticalIter d c)^[p])⁻¹'(actualFlower Lmid i)) ((criticalIter d c)^[i.val] N.y))
    (hFb:((criticalIter d c)^[p]) b∈actualFlower Lnext (childPhase i j))
    (D₁:DiskCoordinates A'.D (A'.H b))(D₂:DiskCoordinates B'.D (B'.H (((criticalIter d c)^[p]) b)))
    (hPow:∀z∈ball (0:ℂ) 1,D₂.ψ (R.G (D₁.φ z))=z^d)
    {θ:Fin q→ℂ→ℂ}{P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
    {p':ℂ→ℂ}{m H c₀ k:ℝ}
    (hEnd:∀j:Fin q,UniversalEnd (physicalDomain (ball (0:ℂ) 1) (fun j:Fin q=>D₂.ψ '' (B'.H '' actualFlower Lnext (childPhase i j))))
      (𝓝ˢ (D₂.ψ '' (B'.H '' actualFlower Lnext (childPhase i j)))) (θ j) (P (some j)) (h (some j)))
    (hp:Univ (physicalDomain (ball (0:ℂ) 1) (fun j:Fin q=>D₂.ψ '' (B'.H '' actualFlower Lnext (childPhase i j)))) p')
    (hpa:p' 0=D₂.ψ (B'.H (((criticalIter d c)^[i.val]) N.y)))
    (Dyn:BushMiddleDynamics d (fun j:Fin q=>D₂.ψ '' (B'.H '' actualFlower Lnext (childPhase i j))) P h p'
      (D₂.ψ∘J.G∘D₁.φ) (D₁.ψ (A'.H (((criticalIter d c)^[i.val]) N.y))) m H c₀ k)
    (M:∀j:Fin q,BasedPetalMark (physicalDomain (ball (0:ℂ) 1) (fun j:Fin q=>D₂.ψ '' (B'.H '' actualFlower Lnext (childPhase i j))))
      (D₂.ψ '' (B'.H '' (((criticalIter d c)^[j.val*p+i.val+1]) '' littleFill Lmid)))
      (D₂.ψ '' (B'.H '' actualFlower Lnext (childPhase i j))) p' (P (some j)) (h (some j))):
    ∀e:Fin q,∀{ι:Type*}{l:Filter ι}{u:ι→ℂ},
      (∀ᶠ t in l,u t∈S (h (some (childSuccessor hq e))))→
      (∀ε>0,∀ᶠ t in l,(u t).im<ε)→
      (∀O∈𝓝ˢ (D₂.ψ '' (B'.H '' actualFlower Lnext (childPhase i e))),
        ∀ᶠ t in l,p' (Dyn.G ((M (childSuccessor hq e)).L.T' (u t)))∈O)→
      ∀ε>0,∀ᶠ t in l,((M e).L.T (Dyn.G ((M (childSuccessor hq e)).L.T' (u t)))).im<ε:=by
  let T:=fun j:Fin q=>actualFlower Lnext (childPhase i j)
  let Q:=fun j:Fin q=>(criticalIter d c)^[j.val*p+i.val+1] '' littleFill Lmid
  obtain ⟨hTQ,hT,hQ,hQdis,hFQ,hFT,haFix,hComp⟩:=actual_phase_one_bush_physical_data hd hq hr hc hy hyN
    (show (0:ℝ)<1 by norm_num) Lold Lmid Lnext O G Gnext St N Nnext hSub hSubNext i
  exact actual_physical_filled_one_bush_selected_inverse_low hd hq A' B' hKK J R hb T Q
    (fun j=>(hTQ j).1) (fun j=>(hTQ j).2.1) hT hQ hQdis hFQ hFT j hFb
    (fun j=>(hTQ j).2.2.1) haFix (fun j=>(hTQ j).2.2.2) hComp D₁ D₂ hPow hEnd hp hpa Dyn M

end GeneralMultibrot.ActualNormalizedFilledEnd
