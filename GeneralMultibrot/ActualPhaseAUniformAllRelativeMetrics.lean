/- At two consecutive actual marked levels with a central width
bound, construct the common physical ordinary child collars of the
parent half-funnel, the fixed-anchor gap, and child relative diameter
bounds. Constants depend only on degree, bounded relative period
and the given width bound, never on absolute period. -/
module
public import GeneralMultibrot.ActualPhaseAUniformSharedMetrics
public import GeneralMultibrot.ActualPhaseAUniformRoundCore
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
open GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

theorem actual_PhaseA_uniform_all_relative_shared_metrics {d bnd:ℕ}(hd:2≤d)(hbnd:2≤bnd)
    {B L:ℝ}(hB:0<B)(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃δ R₀:ℝ,0<δ∧1<R₀∧∀{q:ℕ},2≤q→q≤bnd→∀{p r:ℕ}(hr:2≤r)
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
      (hC₂:(h₂ (idx₂ ⟨p*q-1,by have:=hyN.1;omega⟩))⁻¹≤B),
      ∃D:Fin p→Set ℂ,
        (∀i,TauCeti.IsJordanDomain (D i)∧D i=actualFlower Lmid i∪P₁ (idx₁ i) '' S (1/(4*B)))∧
        Pairwise (Disjoint on D)∧∀i:Fin p,
      let K:=actualFlower Lmid i
      let T:=fun j:Fin q=>actualFlower Lnext (childPhase i j)
      let θ:=fun j:Fin q=>θ₂ (childPhase i j)
      let a:=(criticalIter d c)^[i.val] N.y
      (h₁ (idx₁ i))⁻¹≤B∧1/(4*B)<h₁ (idx₁ i)/2∧
      (∀j,δ*Metric.diam K≤Metric.diam (T j))∧
      (∀j,roundInside (T j) (θ j) R₀⊆D i)∧
      Pairwise (Disjoint on fun j=>roundInside (T j) (θ j) R₀)∧
      (∀j,a∉roundInside (T j) (θ j) R₀) :=by
  classical
  let I:Type:={q:Fin (bnd+1)//2≤q.val}
  let i₀:I:=⟨⟨2,by omega⟩,le_rfl⟩
  letI:Nonempty I:=⟨i₀⟩
  have hF:=fun i:I=>actual_PhaseA_uniform_shared_metrics hd i.property
    (show i.val.val≤bnd from Nat.le_of_lt_succ i.val.isLt) hB hL0 hL
  choose δ R hδ hR hLaw using hF
  let δ₀:=Finset.univ.inf' Finset.univ_nonempty δ
  let R₀:=Finset.univ.inf' Finset.univ_nonempty R
  have hδ₀:0<δ₀:=(Finset.lt_inf'_iff _).2 (fun i _=>hδ i)
  have hR₀:1<R₀:=(Finset.lt_inf'_iff _).2 (fun i _=>hR i)
  refine ⟨δ₀,R₀,hδ₀,hR₀,?_⟩
  intro q hq hqb p r hr c y hc hy X Lold Lmid Lnext O G Gnext St N hSub y₂ hyN Nnext hSubNext
    ι F₁ P₁ h₁ H₁ idx₁ hIdx₁ φ₁ θ₁ E₁ A₁ hC₁
    ι₂ F₂ P₂ h₂ H₂ idx₂ hIdx₂ φ₂ θ₂ E₂ A₂ hC₂
  let i:I:=⟨⟨q,by omega⟩,hq⟩
  have hδi:δ₀≤δ i:=Finset.inf'_le _ (Finset.mem_univ i)
  have hRi:R₀≤R i:=Finset.inf'_le _ (Finset.mem_univ i)
  obtain ⟨D,hD,hDis,hData⟩:=hLaw i hr hc hy Lold Lmid Lnext O G Gnext St N hSub hyN Nnext hSubNext
    H₁ idx₁ hIdx₁ E₁ A₁ hC₁ H₂ idx₂ hIdx₂ E₂ A₂ hC₂
  refine ⟨D,hD,hDis,?_⟩
  intro j K T θ a
  obtain ⟨hInv,hLow,hDia,hIn,hPair,hOff⟩:=hData j
  have hMono(e:Fin q):roundInside (T e) (θ e) R₀⊆roundInside (T e) (θ e) (R i):=by
    rintro z (hz|⟨hz,hzR⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨hz,hzR.trans_le hRi⟩
  exact ⟨hInv,hLow,fun e=>(mul_le_mul_of_nonneg_right hδi Metric.diam_nonneg).trans (hDia e),
    fun e=>(hMono e).trans (hIn e),fun e e' hne=>(hPair hne).mono (hMono e) (hMono e'),
    fun e he=>hOff e (hMono e he)⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
