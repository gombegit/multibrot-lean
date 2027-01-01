/- At two consecutive actual marked levels with a central width
bound, construct the common physical ordinary child collars of the
parent half-funnel, the fixed-anchor gap, and child relative diameter
bounds. Constants depend only on degree, bounded relative period
and the given width bound, never on absolute period. -/
module
public import GeneralMultibrot.ActualPhysicalFilledOneBushAxesCycle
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

theorem actual_PhaseA_parent_child_axes_cycle {d q bnd:ℕ}(hd:2≤d)(hq:2≤q)(hqb:q≤bnd)
    {B H L:ℝ}(hB:0<B)(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃C k H' m c₀ δ r₀:ℝ,0<C∧0<k∧k<1∧0<H'∧0<m∧0<c₀∧c₀≤1/2∧0<δ∧0<r₀∧r₀<1∧∀{p r:ℕ}(hr:2≤r)
      {c y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){X:Set ℂ}
      (Lold:LittleReturn d c p)(Lmid:LittleReturn d c (p*q))
      (Lnext:LittleReturn d c ((p*q)*r))
      (O:ReturnGeom Lold)(G:ReturnGeom Lmid)(Gnext:ReturnGeom Lnext)
      (St:CellSystem hd c 1 Lold X)
      (N:CellSystem hd c 1 Lmid (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
      (hSub:littleFill Lmid⊆littleFill Lold)
      {y₂:ℂ}(hyN:ExactPeriodicPoint d c y₂ (p*q))
      (Nnext:CellSystem hd c 1 Lnext ((X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y))∪
        range (fun i:Fin (p*q)=>(criticalIter d c)^[i.val] y₂)))
      (hSubNext:littleFill Lnext⊆littleFill Lmid)
      {ι:Type}{F₁:ι→ Filter ℂ}{P₁:ι→ ℂ→ ℂ}{h₁:ι→ ℝ}
      (H₁:Sys (flowerComplement Lmid 1) F₁ P₁ h₁)
      (idx₁:Fin p→ ι)(hIdx₁:Injective idx₁)
      {φ₁ θ₁:Fin p→ ℂ→ ℂ}(E₁:∀i,ExteriorPair (actualFlower Lmid i) (φ₁ i) (θ₁ i))
      (A₁:∀i,UniversalEnd (flowerComplement Lmid 1) (𝓝ˢ (actualFlower Lmid i))
        (θ₁ i) (P₁ (idx₁ i)) (h₁ (idx₁ i)))
      (hC₁:(h₁ (idx₁ ⟨p-1,by have:=hy.1;omega⟩))⁻¹≤B)
      {ι₂:Type}{F₂:ι₂→ Filter ℂ}{P₂:ι₂→ ℂ→ ℂ}{h₂:ι₂→ ℝ}
      (H₂:Sys (flowerComplement Lnext 1) F₂ P₂ h₂)
      (idx₂:Fin (p*q)→ ι₂)(hIdx₂:Injective idx₂)
      {φ₂ θ₂:Fin (p*q)→ ℂ→ ℂ}(E₂:∀i,ExteriorPair (actualFlower Lnext i) (φ₂ i) (θ₂ i))
      (A₂:∀i,UniversalEnd (flowerComplement Lnext 1) (𝓝ˢ (actualFlower Lnext i))
        (θ₂ i) (P₂ (idx₂ i)) (h₂ (idx₂ i)))
      (hC₂:(h₂ (idx₂ ⟨p*q-1,by have:=hyN.1;omega⟩))⁻¹≤B)
      (hHeight:∀i:Fin p,h₁ (idx₁ i)≤H),
      ∀i:Fin p,
      let f:=criticalIter d c
      let F:=f^[p]
      let K':=actualFlower Lmid i
      let a:=f^[i.val] N.y
      let K:=connectedComponentIn (F⁻¹'K') a
      let Y:=flowerComplement Lmid 1
      let T:=fun j:Fin q=>actualFlower Lnext (childPhase i j)
      let Q:=fun j:Fin q=>f^[j.val*p+i.val+1] '' littleFill Lmid
      ∃ B':FilledEnd Y K',B'.φ=φ₁ i∧B'.θ=θ₁ i∧B'.P=P₁ (idx₁ i)∧B'.h=h₁ (idx₁ i)∧
        ∃ A':FilledEnd (F⁻¹'Y) K,∃R:MarkedReturn A' B' F d,∃J:NestedInclusion A' B',K'⊆K∧
        ∃(b:ℂ)(j:Fin q), b∈K∧b∈K'∧F b∈T j∧
        ∃D₁:DiskCoordinates A'.D (A'.H b),∃D₂:DiskCoordinates B'.D (B'.H (F b)),
          (∀z∈ball (0:ℂ) 1,D₂.ψ (R.G (D₁.φ z))=z^d)∧
          let Z:=fun j=>D₂.ψ '' (B'.H '' T j)
          let Qn:=fun j=>D₂.ψ '' (B'.H '' Q j)
          let X':=physicalDomain (ball (0:ℂ) 1) Z
          ∃(φ' θ':Fin q→ℂ→ℂ)(P:Option (Fin q)→ℂ→ℂ)(h:Option (Fin q)→ℝ),
            Sys X' (physicalF (ball (0:ℂ) 1) Z) P h∧
            (∀t>0,∃O∈outerF (ball (0:ℂ) 1),O∩X'⊆P none '' S (min t (h none)))∧
            (∀j,Z j⊆closedBall (0:ℂ) r₀∧δ≤Metric.diam (Z j))∧
            (∀j,ExteriorPair (Z j) (φ' j) (θ' j)∧
              UniversalEnd X' (𝓝ˢ (Z j)) (θ' j) (P (some j)) (h (some j)))∧
            ∃p' pₛ:ℂ→ℂ,Univ X' p'∧p' 0=D₂.ψ (B'.H a)∧
            Univ (physicalDomain (ball (0:ℂ) 1) (fun j=>D₁.ψ '' (A'.H '' T j))) pₛ∧pₛ 0=D₁.ψ (A'.H a)∧
            ∃D:BushMiddleDynamics d Z P h p' (D₂.ψ∘J.G∘D₁.φ) (D₁.ψ (A'.H a)) m H' c₀ k,
            ∃M:(∀j,BasedPetalMark X' (Qn j) (Z j) p' (P (some j)) (h (some j))),
              (∀j,∃w∈S (h (some j)),w.im=h (some j)/2∧dd 0 ((M j).L.T' w)<C)∧
              ActualPetalCycleWitness (d:=d) (G:=D.G) hq M:=by
  obtain ⟨δ,R₀,hδ,hR₀,hMetrics⟩:=actual_PhaseA_uniform_shared_metrics hd hq hqb hB hL0 hL
  obtain ⟨C,k,H',m,c₀,δ',r₀,hC,hk,hk1,hH',hm,hc₀,hc₀1,hδ',hr₀,hr₀1,hAxes⟩:=actual_physical_filled_one_bush_axes_cycle hd hq (H:=H)
    hB (show 0<1/(4*B) by positivity) hL0 hδ hR₀ hL
  refine ⟨C,k,H',m,c₀,δ',r₀,hC,hk,hk1,hH',hm,hc₀,hc₀1,hδ',hr₀,hr₀1,?_⟩
  intro p r hr c y hc hy X Lold Lmid Lnext O G Gnext St N hSub y₂ hyN Nnext hSubNext
    ι F₁ P₁ h₁ H₁ idx₁ hIdx₁ φ₁ θ₁ E₁ A₁ hC₁
    ι₂ F₂ P₂ h₂ H₂ idx₂ hIdx₂ φ₂ θ₂ E₂ A₂ hC₂ hHeight i f F K' a K Y T Q
  obtain ⟨D,hD,hDis,hMetric⟩:=hMetrics hr hc hy Lold Lmid Lnext O G Gnext St N hSub hyN
    Nnext hSubNext H₁ idx₁ hIdx₁ E₁ A₁ hC₁ H₂ idx₂ hIdx₂ E₂ A₂ hC₂
  obtain ⟨hW,hLow,hDia,hIn,hDisR,haOff⟩:=hMetric i
  obtain ⟨hTQ,hT,hQ,hQdis,hFQ,hFT,haFix,hComp⟩:=actual_phase_one_bush_physical_data hd hq hr hc hy hyN
    (show (0:ℝ)<1 by norm_num) Lold Lmid Lnext O G Gnext St N Nnext hSub hSubNext i
  have hGeo:=actual_state_next_flowers hd hq hc hy (show (0:ℝ)<1 by norm_num) Lold Lmid O G St N hSub i
  have hFull:=actual_state_next_flower_full hd hq hc hy Lold Lmid O G St N hSub i
  obtain ⟨B',hφ,hθ,hP,hh,A',⟨R⟩,⟨J⟩,hKK⟩:=actual_phase_A_filled_parent_pair hd hq hc hy Lold Lmid O G St N hSub
    i (E₁ i) (A₁ i)
  obtain ⟨j,b,hb,hbK',hFb,hUnique⟩:=actual_phase_cap_unique_critical_child hd hq hr Lmid Lnext G Gnext
    (fun j=>(hD j).1) (fun j=>by rw[(hD j).2];exact subset_union_left) hDis i
    hGeo.2.2.1 haFix (fun j=>(hTQ j).1.trans (hTQ j).2.1) hGeo.2.1 hGeo.2.2.2.2.2.1
  have hYK:Y⊆K'ᶜ:=fun z hz hzK=>hz.2 (mem_iUnion.2 ⟨i,hzK⟩)
  refine ⟨B',hφ,hθ,hP,hh,A',R,J,hKK,b,j,hb,hbK',hFb,?_⟩
  exact hAxes A' B' hKK J R hb hUnique H₁ (idx₁ i) hP.symm hh.symm
    hGeo.1 hGeo.2.1 hFull.1 hFull.2 hYK (hh.symm ▸ hLow) (hh.symm ▸ hW)
    (hh.symm ▸ hHeight i) T Q (fun j=>(hTQ j).1) (fun j=>(hTQ j).2.1)
    hT hQ hQdis hFQ hFT j hFb hDia (fun j=>E₂ (childPhase i j))
    (fun j=>by rw[hP];exact (hD i).2 ▸ hIn j) hDisR
    (fun j=>(hTQ j).2.2.1) haFix haOff hComp

end GeneralMultibrot.ActualNormalizedFilledEnd
