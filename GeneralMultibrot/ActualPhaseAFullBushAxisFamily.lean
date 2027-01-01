/- At two consecutive actual marked levels with a central width
bound, construct the common physical ordinary child collars of the
parent half-funnel, the fixed-anchor gap, and child relative diameter
bounds. Constants depend only on degree, bounded relative period
and the given width bound, never on absolute period. -/
module
public import GeneralMultibrot.ActualFullBushAxisData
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

theorem actual_PhaseA_full_bush_axis_family {d q bnd:ℕ}(hd:2≤d)(hq:2≤q)(hqb:q≤bnd)
    {B H L:ℝ}(hB:0<B)(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃C Cr k H' m c₀ δ r₀ mOuter HOuter:ℝ,
      0<C∧0<Cr∧0<k∧k<1∧0<H'∧0<m∧0<c₀∧c₀≤1/2∧0<δ∧0<r₀∧r₀<1∧0<mOuter∧0<HOuter∧∀{p r:ℕ}(hr:2≤r)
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
      let K:=actualFlower Lmid i
      let a:=f^[i.val] N.y
      let T:=fun j:Fin q=>actualFlower Lnext (childPhase i j)
      let Q:=fun j:Fin q=>f^[j.val*p+i.val+1] '' littleFill Lmid
      ∃V:ActualFullBushAxisData hd hq c a (flowerComplement Lmid 1) K F T Q m H' c₀ k δ r₀ C Cr mOuter HOuter,
        V.B.φ=φ₁ i∧V.B.θ=θ₁ i∧V.B.P=P₁ (idx₁ i)∧V.B.h=h₁ (idx₁ i)∧
        1/B≤V.ring.h∧V.ring.h≤H:=by
  obtain ⟨C,Co,Cr,k,H',m,c₀,δ,r₀,hC,hCo,hCr,hk,hk1,hH',hm,hc₀,hc₀1,hδ,hr₀,hr₀1,hData⟩:=
    actual_PhaseA_full_inner_outer_axes_cycle hd hq hqb (H:=H) hB hL0 hL
  let mOuter:ℝ:= -Real.log r₀/(2*Real.pi)
  let HOuter:ℝ:=8*Real.pi*(1+δ/2)^2/(δ/2)^2
  have hmOuter:0<mOuter:=div_pos (neg_pos.2 (Real.log_neg hr₀ hr₀1)) (by positivity)
  have hHOuter:0<HOuter:=by dsimp[HOuter];positivity
  refine ⟨C,Cr,k,H',m,c₀,δ,r₀,mOuter,HOuter,hC,hCr,hk,hk1,hH',hm,hc₀,hc₀1,hδ,hr₀,hr₀1,hmOuter,hHOuter,?_⟩
  intro p r hr c y hc hy X Lold Lmid Lnext O G Gnext St N hSub y₂ hyN Nnext hSubNext
    ι F₁ P₁ h₁ H₁ idx₁ hIdx₁ φ₁ θ₁ E₁ A₁ hC₁
    ι₂ F₂ P₂ h₂ H₂ idx₂ hIdx₂ φ₂ θ₂ E₂ A₂ hC₂ hHeight i f F K a T Q
  obtain ⟨B',hφ,hθ,hP,hh,A',R,J,hKK,b,j,hb,hbK',hFb,D₁,D₂,hPow,φ',θ',P,h,Sys,hOnto,hSize,hEnds,
    p',pₛ,hp',hp'0,hpₛ,hpₛ0,Dyn,MM,hMM,hCycle,hOuterWidth,Θ,hΘ,hInj,hCov,next,hNext,Q₀,hQ₀,
    L₀,l,Λ,hΛd,hΛm,hΛe,hΛp,hl,hL,hNear,hRingNear⟩:=
    hData hr hc hy Lold Lmid Lnext O G Gnext St N hSub hyN Nnext hSubNext
      H₁ idx₁ hIdx₁ E₁ A₁ hC₁ H₂ idx₂ hIdx₂ E₂ A₂ hC₂ hHeight i
  let Q':=actual_ring_reindex (congrArg (fun K'=>D₂.ψ '' K') B'.HC) Q₀
  let V:ActualFullBushAxisData hd hq c a (flowerComplement Lmid 1) K F T Q m H' c₀ k δ r₀ C Cr mOuter HOuter:=
    { B:=B', A:=A', R:=R, J:=J, hKK:=hKK, b:=b, j:=j, hb:=hb, hbK:=hbK', hFb:=hFb,
      D₁:=D₁, D₂:=D₂, hPow:=hPow, θ:=θ', P:=P, h:=h, Sys:=Sys, hSize:=hSize, E:=fun j=>(hEnds j).2,
      p:=p', hp:=hp', hp0:=hp'0, Dyn:=Dyn, M:=MM,
      near:=fun j=>by obtain ⟨x,hx,hxi,hNx⟩:=hMM j;exact ⟨x,hx,hxi,hNx.le⟩,
      cycle:=hCycle,hOuter:=hOuterWidth,Θ:=Θ,hΘ:=hΘ,hCov:=hCov,ring:=Q',hRing:=hQ₀,
      outerL:=L₀,l:=l,Λ:=Λ,hΛd:=hΛd,hΛm:=hΛm,hΛp:=hΛp,hAcs:=hl,
      hEq:=fun j z hz=>(hL j z hz).symm,
      hNear:=fun j=>by obtain ⟨x,hx,hxi,hNx⟩:=hRingNear j;exact ⟨x,hx,hxi,hNx.le⟩ }
  have hW:(h₁ (idx₁ i))⁻¹≤B:=(actual_PhaseA_all_widths_le_last hd hq hc hy Lold Lmid O G St N hSub A₁ i).trans hC₁
  have hMul:1≤B*h₁ (idx₁ i):=(div_le_iff₀ (H₁.pos (idx₁ i))).1 (by rwa[one_div])
  have hRLo:1/B≤h₁ (idx₁ i):=(div_le_iff₀ hB).2 (by simpa[mul_comm] using hMul)
  exact ⟨V,hφ,hθ,hP,hh,by rw[V.hRing];change 1/B≤B'.h;rw[hh];exact hRLo,
    by rw[V.hRing];change B'.h≤H;rw[hh];exact hHeight i⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
