/- Actual whole value-band host from three consecutive real marked
states and the already chosen parent normalization and marks.
Transport of the chosen BasedPetalMark preserves its literal lifted
end L, not a replacement axis. -/
module
public import GeneralMultibrot.ActualValueCommonMarkedBand
public import GeneralMultibrot.ActualPhaseAValuePhysicalPetals
public import GeneralMultibrot.ActualPhaseAHostSection
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3300000

theorem actual_based_petal_mark_same_line_transport {Y Q Q' K K':Set ℂ}
    {p P:ℂ→ℂ}{h:ℝ}(hQ:Q=Q')(hK:K=K')(M:BasedPetalMark Y Q K p P h):
    ∃M':BasedPetalMark Y Q' K' p P h,M'.L=M.L:=by
  subst Q';subst K';exact ⟨M,rfl⟩

theorem actual_PhaseA_value_band_concrete_host {d p q r:ℕ}(hd:2≤d)(hq:2≤q)(hr:2≤r)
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
    (hSubNext:littleFill Lnext⊆littleFill Lmid):
    let f:=criticalIter d c
    let i₀:Fin p:=⟨0,hy.1⟩
    let j₀:Fin q:=⟨0,by omega⟩
    let Ω:=cell d hd c X 1 (St.sample i₀)
    let K:=actualFlower Lmid i₀
    let Q:=fun j:Fin q=>f^[j.val*p+i₀.val+1] '' littleFill Lmid
    let T:=fun j:Fin q=>actualFlower Lnext (childPhase i₀ j)
    ∀(B:FilledEnd (flowerComplement Lmid 1) K){b:ℂ}(D:DiskCoordinates B.D b)
      {p':ℂ→ℂ},
      let Z:=fun j:Fin q=>D.ψ '' (B.H '' T j)
      let Qn:=fun j:Fin q=>D.ψ '' (B.H '' Q j)
      let Y:=physicalDomain (ball (0:ℂ) 1) Z
      ∀(hpa:p' 0=D.ψ (B.H N.y)),
      ∃g:ℂ→ℂ,DifferentiableOn ℂ g Ω∧InjOn g Ω∧MapsTo g Ω (ball 0 1)∧
        (∀z∈Ω,B.Q (D.φ (g z))=z)∧(∀z∈K,g z=D.ψ (B.H z))∧g N.y=p' 0∧
        (∀j,g ''Q j=Qn j)∧(∀j,g ''T j=Z j)∧
      ∃W:Set ℂ,IsOpen W∧IsSimplyConnected W∧IsBounded W∧Q j₀⊆W∧
        physicalRayBand hd c 1 N.A N.B⊆W∧W⊆Ω∧(∀k≠j₀,Disjoint W (T k))∧
        IsBounded (g ''W)∧g '' (W\T j₀)⊆Y:=by
  intro f i₀ j₀ Ω K Q T B b D p' Z Qn Y hpa
  obtain ⟨g,hgd,hgi,hgm,hge,hOut,U,hUo,hKU,hUΩ,hUV,hU⟩:=
    actual_phase_A_host_section hd hq hc hy Lold Lmid O G St N hSub i₀ B D
  obtain ⟨hKΩ,hQ,hT,hTD⟩:=actual_PhaseA_value_physical_petals hd hq hr hc hy Lold Lmid Lnext O G Gnext St N hSub hyN Nnext hSubNext
  have hGK:∀z∈K,g z=D.ψ (B.H z):=fun z hz=>hU z (hKU hz)
  obtain ⟨hQeq,hTeq⟩:=actual_host_section_child_images (Ω:=Ω) (Q:=Q) (T:=T) B D (fun j=>(hQ j).1)
    (fun j=>(hT j).1) hGK
  have hGa:g N.y=p' 0:=(hGK _ ((hQ j₀).1 (hQ j₀).2.2.2.2.2.1)).trans hpa.symm
  obtain ⟨W,hWo,hWs,hWb,hQW,hBand,hWΩ,hDis⟩:=
    actual_PhaseA_full_value_band_reservoir hd hq hr hc hy Lold Lmid Lnext O G Gnext St N hSub hyN Nnext hSubNext
  have hTΩ:∀j,T j⊆Ω:=fun j=>(hT j).1.trans ((hQ j).1.trans hKΩ)
  obtain ⟨_,_,hgb,_,_,_,hY⟩:=actual_physical_band_image_reservoir (R:=physicalRayBand hd c 1 N.A N.B) (Q:=Q) (T:=T) j₀ hWo hWs hWΩ hQW hBand hTΩ hDis hgd hgi hgm
  have hZe:(fun j=>g ''T j)=Z:=funext hTeq
  have hY':g '' (W\T j₀)⊆Y:=by
    change _⊆physicalDomain (ball (0:ℂ) 1) Z
    rw[←hZe];exact hY
  exact ⟨g,hgd,hgi,hgm,hge,hGK,hGa,hQeq,hTeq,W,hWo,hWs,hWb,hQW,hBand,hWΩ,hDis,hgb,hY'⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
