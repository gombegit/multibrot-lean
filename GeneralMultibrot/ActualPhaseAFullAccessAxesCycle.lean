/- At two consecutive actual marked levels with a central width
bound, construct the common physical ordinary child collars of the
parent half-funnel, the fixed-anchor gap, and child relative diameter
bounds. Constants depend only on degree, bounded relative period
and the given width bound, never on absolute period. -/
module
public import GeneralMultibrot.ActualPhaseAParentChildAxesCycle
public import GeneralMultibrot.ActualPhaseAParentChildAxes
public import GeneralMultibrot.ActualNormalizedParentOuterAxes
public import GeneralMultibrot.ActualPhaseAOuterAngleFamily
public import GeneralMultibrot.ActualOuterAxisRingTransfer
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
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.CanonicalHyperbolic
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.CanonicalCoreArea
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

theorem actual_PhaseA_full_inner_outer_axes_cycle {d q bnd:ℕ}(hd:2≤d)(hq:2≤q)(hqb:q≤bnd)
    {B H L:ℝ}(hB:0<B)(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃C Cₒ Cᵣ k H' m c₀ δ r₀:ℝ,0<C∧0<Cₒ∧0<Cᵣ∧0<k∧k<1∧0<H'∧0<m∧0<c₀∧c₀≤1/2∧0<δ∧0<r₀∧r₀<1∧∀{p r:ℕ}(hr:2≤r)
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
            ActualPetalCycleWitness (d:=d) (G:=D.G) hq M∧
            (-Real.log r₀/(2*Real.pi)≤h none∧h none≤8*Real.pi*(1+δ/2)^2/(δ/2)^2)∧
            ∃Θ:Fin q→ℝ,(∀j,Θ j∈landingAngles d hd c a)∧
              Injective (fun j=>phaseAngle (Θ j))∧
              (∀t∈landingAngles d hd c a,∃j,phaseAngle t=phaseAngle (Θ j))∧
              ∃next:Fin q→Fin q,(∀j,phaseAngle ((d:ℝ)^p*Θ j)=phaseAngle (Θ (next j)))∧
              ∃Q₀:RingCoordinates (ball (0:ℂ) 1) (D₂.ψ '' (B'.H '' K')),Q₀.h=B'.h∧
                ∃L₀:Fin q→ActualLiftedEnd p' (P none) (h none),∃l:Fin q→ℂ→ℂ,∃Λ:ℂ→ℂ,
                  DifferentiableOn ℂ Λ (S Q₀.h)∧MapsTo Λ (S Q₀.h) (S (h none))∧
                  (∀z∈S Q₀.h,P none (Λ z)=Q₀.P z)∧(∀z∈S Q₀.h,Λ (z+1)=Λ z-1)∧
                  (∀j,OuterAccessLift p' Q₀.P Q₀.h (D₂.ψ∘B'.H∘landedPhysicalRay hd c a (Θ j)) (l j))∧
                  (∀j,∀z∈S Q₀.h,(L₀ j).T' (Λ z)=l j z)∧
                  (∀j,∃w∈S (h none),w.im=h none/2∧dd 0 ((L₀ j).T' w)<Cₒ)∧
                  ∀j,∃z∈S Q₀.h,z.im=Q₀.h/2∧dd 0 (l j z)<Cᵣ:=by
  obtain ⟨C,k,H',m,c₀,δ,r₀,hC,hk,hk1,hH',hm,hc₀,hc₀1,hδ,hr,hr1,hStage⟩:=
    actual_PhaseA_parent_child_axes_cycle hd hq hqb (H:=H) hB hL0 hL
  obtain ⟨Cₒ,hCₒ,hOuter⟩:=actual_normalized_parent_outer_axes hd hq hδ hr hr1 hc₀ hc₀1 hk hk1
  obtain ⟨Cᵣ,hCᵣ,hTransfer⟩:=actual_outer_axis_to_ring_middle
    (show 0< -Real.log r₀/(2*Real.pi) by exact div_pos (neg_pos.2 (Real.log_neg hr hr1)) (by positivity))
    (show 0<8*Real.pi*(1+δ/2)^2/(δ/2)^2 by positivity)
    (show 0<1/B by positivity) hCₒ.le
  refine ⟨C,Cₒ,Cᵣ,k,H',m,c₀,δ,r₀,hC,hCₒ,hCᵣ,hk,hk1,hH',hm,hc₀,hc₀1,hδ,hr,hr1,?_⟩
  intro p r hr' c y hc hy X Lold Lmid Lnext O G Gnext St N hSub y₂ hyN Nnext hSubNext
    ι F₁ P₁ h₁ H₁ idx₁ hIdx₁ φ₁ θ₁ E₁ A₁ hC₁
    ι₂ F₂ P₂ h₂ H₂ idx₂ hIdx₂ φ₂ θ₂ E₂ A₂ hC₂ hHeight i f F K' a K Y T Q
  obtain ⟨B',hφ,hθ,hP,hh,A',R,J,hKK,b,j,hb,hbK',hFb,D₁,D₂,hPow,φ',θ',P,h,Sys,hOnto,hSize,hEnds,
    p',pₛ,hp',hp'0,hpₛ,hpₛ0,Dyn,MM,hMM,hCycle⟩:=hStage hr' hc hy Lold Lmid Lnext O G Gnext St N hSub
    hyN Nnext hSubNext H₁ idx₁ hIdx₁ E₁ A₁ hC₁ H₂ idx₂ hIdx₂ E₂ A₂ hC₂ hHeight i
  obtain ⟨Θ,hΘ,hInj,hCov,next,hNext⟩:=actual_phase_A_outer_angle_family hd hq hc hy Lold Lmid O G St N hSub i
  have hGeo:=actual_state_next_flowers hd hq hc hy (show (0:ℝ)<1 by norm_num) Lold Lmid O G St N hSub i
  have hFull:=actual_state_next_flower_full hd hq hc hy Lold Lmid O G St N hSub i
  have hGeo₂:=actual_state_next_flowers hd hr' hc hyN (show (0:ℝ)<1 by norm_num) Lmid Lnext G Gnext N Nnext hSubNext
  have hTC:∀j,IsCompact (T j):=fun j=>(hGeo₂ (childPhase i j)).1
  have hTK:∀j:Fin q,T j⊆K':=fun j z hz=>mem_iUnion.2 ⟨j,(hGeo₂ (childPhase i j)).2.2.2.1 hz⟩
  have hp:0<p:=hy.1
  have hpq:0<p*q:=Nat.mul_pos hp (by omega)
  have hKg:K'⊆filledJuliaSet d c:=by
    have hLglob:littleFill Lmid⊆filledJuliaSet d c:=fun z hz=>
      littleCycle_subset_filled hpq Lmid (mem_littleCycle.2 ⟨0,hpq,z,hz,by simp⟩)
    have hMap:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=by
      intro z hz
      change z∈f⁻¹'filledJuliaSet d c
      exact (preimage_filledJuliaSet hd c).symm ▸ hz
    intro z hz
    obtain ⟨j,w,hw,rfl⟩:=mem_iUnion.1 hz
    exact (hMap.iterate _) (hLglob hw)
  obtain ⟨hAP,_⟩:=actual_next_state_anchor hd hq hy Lold Lmid St N
  have haF:F a=a:=(exact_periodic_shift hAP i.val).periodic.2
  have h0Z:(0:ℂ)∈D₂.ψ '' (B'.H '' T j):=⟨B'.H (F b),mem_image_of_mem _ hFb,D₂.ψ0⟩
  have hpU:UnboundedCuspTheory.Univ (physicalDomain (ball (0:ℂ) 1) (fun j=>D₂.ψ '' (B'.H '' T j))) p':=
    ⟨hp'.diff,hp'.maps,hp'.deriv_ne,hp'.lift⟩
  obtain ⟨hOuterWidth,Q₀,hQ₀,L₀,l,Λ,hΛd,hΛm,hΛe,hΛp,hl,hL,hNear⟩:=
    hOuter hc.1 A' B' hKK hGeo.2.1 hFull.2 hKg J R hGeo.2.2.1 haF hbK'
      (hTK j hFb) D₁ D₂ hPow T hTK hTC Θ next hΘ hNext Sys hOnto hSize j h0Z hpU hp'0 Dyn
  have hW: (h₁ (idx₁ i))⁻¹≤B:=(actual_PhaseA_all_widths_le_last hd hq hc hy Lold Lmid O G St N hSub A₁ i).trans hC₁
  have hMul:1≤B*h₁ (idx₁ i):=(div_le_iff₀ (H₁.pos (idx₁ i))).1 (by rwa[one_div])
  have hRLo:1/B≤Q₀.h:=by
    rw[hQ₀,hh]
    exact (div_le_iff₀ hB).2 (by simpa[mul_comm] using hMul)
  have hRingNear:∀j,∃z∈S Q₀.h,z.im=Q₀.h/2∧dd 0 (l j z)<Cᵣ:=by
    intro j
    obtain ⟨w,hw,hwIm,hwC⟩:=hNear j
    obtain ⟨z,hz,hzIm,hzC⟩:=hTransfer hOuterWidth.1 hOuterWidth.2 hRLo (L₀ j) hΛd hΛm hΛp hw hwIm hwC.le
    exact ⟨z,hz,hzIm,(hL j z hz) ▸ hzC⟩
  exact ⟨B',hφ,hθ,hP,hh,A',R,J,hKK,b,j,hb,hbK',hFb,D₁,D₂,hPow,φ',θ',P,h,Sys,hOnto,hSize,hEnds,
    p',pₛ,hp',hp'0,hpₛ,hpₛ0,Dyn,MM,hMM,hCycle,hOuterWidth,Θ,hΘ,hInj,hCov,next,hNext,Q₀,hQ₀,L₀,l,Λ,hΛd,hΛm,hΛe,hΛp,hl,hL,hNear,hRingNear⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
