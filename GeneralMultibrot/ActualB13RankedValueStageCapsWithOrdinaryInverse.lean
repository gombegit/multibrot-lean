/- Reconstructed exact actual value-residue StageCaps integration. Fresh Lean verification required. -/
/- All actual phase paths of one raw angular channel, with a single
forced degree-bounded parent deck change. Instantiated from three
consecutive genuine states and existing normalized parent marks. -/
module
public import GeneralMultibrot.ActualValueBandConcreteHost
public import GeneralMultibrot.ActualPhaseASelectedRawChannel
public import GeneralMultibrot.ActualPhaseAValueAccessAngles
public import GeneralMultibrot.ActualPhysicalInverseIterates
public import GeneralMultibrot.ActualB13ValueCommonMarkedBandRetained
public import GeneralMultibrot.ActualB13RankedBandCapChain
public import GeneralMultibrot.ActualB13AuxiliaryNoncutBridge
public import GeneralMultibrot.ActualPhaseARoundReturnPower
public import GeneralMultibrot.ActualRawPhaseSheetChain
public import GeneralMultibrot.ActualRawBandForwardPhysical
public import GeneralMultibrot.ActualB13RankedValueStageCaps
public import GeneralMultibrot.ActualB13RawBandOrdinaryInverseWitness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAGlobalStarWidths GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualMarkedLittleReturn
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDLRealAttachment
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 7500000

theorem actual_PhaseA_ranked_value_caps_with_ordinary_inverse {d p q r:ℕ}(hd:2≤d)(hq:2≤q)(hr:2≤r)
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
    (B:FilledEnd (flowerComplement Lmid 1) (actualFlower Lmid ⟨0,hy.1⟩))
    {b:ℂ}(D₀:DiskCoordinates B.D b){p' P θ:ℂ→ℂ}{h:ℝ}
    (hp':Univ (physicalDomain (ball (0:ℂ) 1)
      (fun j:Fin q=>D₀.ψ '' (B.H '' actualFlower Lnext (childPhase (⟨0,hy.1⟩:Fin p) j)))) p')
    (hpa:p' 0=D₀.ψ (B.H N.y))
    (E:UniversalEnd (physicalDomain (ball (0:ℂ) 1)
      (fun j:Fin q=>D₀.ψ '' (B.H '' actualFlower Lnext (childPhase (⟨0,hy.1⟩:Fin p) j))))
      (𝓝ˢ (D₀.ψ '' (B.H '' actualFlower Lnext (childPhase (⟨0,hy.1⟩:Fin p) (⟨0,by omega⟩:Fin q))))) θ P h)
    (M:BasedPetalMark (physicalDomain (ball (0:ℂ) 1)
      (fun j:Fin q=>D₀.ψ '' (B.H '' actualFlower Lnext (childPhase (⟨0,hy.1⟩:Fin p) j))))
      (D₀.ψ '' (B.H '' (criticalIter d c '' littleFill Lmid)))
      (D₀.ψ '' (B.H '' actualFlower Lnext (childPhase (⟨0,hy.1⟩:Fin p) (⟨0,by omega⟩:Fin q)))) p' P h)
    {I:ℂ→ℂ}(hId:DifferentiableOn ℂ I (ball 0 1))(hIm:MapsTo I (ball 0 1) (ball 0 1))(hI0:I 0=0)
    (hBack:∀z∈ball (0:ℂ) 1,(criticalIter d c)^[p] (B.Q (D₀.φ (p' (I z))))=B.Q (D₀.φ (p' z))) 
    {RawW:Set ℂ}(Rrank:RawRankCensus hd c (p*q) N.y N.A N.B 1
      (criticalIter d c '' littleFill Lmid) RawW)
    (hCyc:∀i,Rrank.w i=Rrank.v (rankSuccessor hd i))
    {m C:ℝ}(hm:0 < m)(hmh:m≤h){w₀:ℂ}(hw₀:w₀∈S h)
    (hwi:w₀.im=h/2)(hNear:dd 0 (M.L.T' w₀)≤C):
    let f:=criticalIter d c
    let Ω:=cell d hd c X 1 (St.sample ⟨0,hy.1⟩)
    let R:=B.Q∘D₀.φ∘p'
    let C₀:=Icc N.A N.B×ˢIoo (0:ℝ) 1
    ∃g:ℂ→ℂ,DifferentiableOn ℂ g Ω∧InjOn g Ω∧g N.y=p' 0∧
      (∀z∈actualFlower Lmid ⟨0,hy.1⟩,g z=D₀.ψ (B.H z))∧
      ∃zret:ℝ×ℝ→ℂ,ContinuousOn zret C₀∧MapsTo zret C₀ (ball 0 1)∧
      (∀z∈C₀,R (zret z)=physicalStrip hd c (z.2,z.1))∧
      (∀z∈C₀,p' (zret z)=g (physicalStrip hd c (z.2,z.1)))∧
      Tendsto (fun t:ℝ=>zret (N.A,t)) (𝓝[>]0) (𝓝 0)∧
      Nonempty (StageRankedCapData Rrank M.L R (Nat.iterate I q) zret m C)∧
      Nonempty (ActualRankOrdinaryInverseWitness M.L (Nat.iterate I q) d):=by
  intro f Ω R C₀
  let F:=f^[p]
  let i₀:Fin p:=⟨0,hy.1⟩
  let j₀:Fin q:=⟨0,by omega⟩
  let K:=actualFlower Lmid i₀
  let Q:=fun j:Fin q=>f^[j.val*p+i₀.val+1] '' littleFill Lmid
  let T:=fun j:Fin q=>actualFlower Lnext (childPhase i₀ j)
  let Z:=fun j:Fin q=>D₀.ψ '' (B.H '' T j)
  let Qn:=fun j:Fin q=>D₀.ψ '' (B.H '' Q j)
  let Y:=physicalDomain (ball (0:ℂ) 1) Z
  have hpq:0 < p*q:=Nat.mul_pos hy.1 (by omega)
  obtain ⟨hAP,hBP⟩:=actual_PhaseA_value_gap_both_fixed hd hq hc hy Lold Lmid St N
  obtain ⟨g,hgd,hgi,hgm,hge,hGK,hga,hQeq,hTeq,W,hWo,hWs,hWb,hQW,hBand,hWΩ,hDis,hgb,hY⟩:=
    actual_PhaseA_value_band_concrete_host hd hq hr hc hy Lold Lmid Lnext O G Gnext St N hSub hyN Nnext hSubNext B D₀ hpa
  have E':UniversalEnd Y (𝓝ˢ (g ''T j₀)) θ P h:=by rw[hTeq j₀];exact E
  have hQ0:Q j₀=f ''littleFill Lmid:=by simp[Q,j₀,i₀]
  have hQM:g '' (f ''littleFill Lmid)=D₀.ψ '' (B.H '' (f ''littleFill Lmid)):=by
    have H:=hQeq j₀
    change g ''Q j₀=D₀.ψ '' (B.H ''Q j₀) at H
    rw[hQ0] at H
    exact H
  obtain ⟨M',hM'⟩:=actual_based_petal_mark_same_line_transport (Y:=Y) hQM.symm (hTeq j₀).symm M
  obtain ⟨hKΩ,hQ,hT,hTD⟩:=actual_PhaseA_value_physical_petals hd hq hr hc hy Lold Lmid Lnext O G Gnext St N hSub hyN Nnext hSubNext
  have hyQ : N.y ∈ f '' littleFill Lmid := by
    rw [←hQ0]
    exact (hQ j₀).2.2.2.2.2.1
  have hQG:f ''littleFill Lmid⊆filledJuliaSet d c:=by
    rintro z ⟨t,ht,rfl⟩
    have H:t∈filledJuliaSet d c:=littleCycle_subset_filled hpq Lmid (mem_littleCycle.2 ⟨0,hpq,t,ht,by simp⟩)
    change f t∈filledJuliaSet d c
    rwa[←preimage_filledJuliaSet hd c] at H
  have hQ0G:Q j₀⊆filledJuliaSet d c:=hQ0.symm ▸ hQG
  have hYX:Y⊆ball (0:ℂ) 1:=sdiff_subset
  have hpC:GeneralMultibrot.CanonicalHyperbolic.Univ Y p':=⟨hp'.diff,hp'.maps,hp'.deriv_ne,hp'.lift⟩
  obtain ⟨hRd,hRreg⟩:=actual_filled_projection_regular B D₀ hpC hYX
  have hIter:=actual_physical_inverse_iterate (F:=F) (R:=R) hId hIm hI0 hBack q
  have hBackFull:∀z∈ball (0:ℂ) 1,f^[p*q] (R ((Nat.iterate I q) z))=R z:=by
    intro z hz
    rw[iterate_mul];exact hIter.2.2.2 _ hz
  have hGe:∀z∈W,(B.Q∘D₀.φ) (g z)=z:=fun z hz=>hge _ (hWΩ hz)
  obtain ⟨A,RA,V,hVc,hVm,hVP,J,hJd,hJm,hJe,hJp,hJphys,hRef,hLow,
    ε,hε,hεh,μ,hμc,hμm,hμs,hμp,U,hUd,hUm,hUP,hUp,hLim,Binner,Zinner,hZd,hZm,hZP,hZp,Tinner,jinner,hFactor⟩:=
    actual_value_common_marked_band_retained hd hpq hc Lmid G N hWo hWs hWb
      (hQ0 ▸ (hQ j₀).2.1) (hQ0 ▸ (hQ j₀).2.2.1)
      (hQ0 ▸ (hQ j₀).2.2.2.1) (hQ0 ▸ (hQ j₀).2.2.2.2.1) hQG (hQ0 ▸ hQW)
      (hT j₀).2.1 (hT j₀).2.2.1 (hT j₀).2.2.2.1 (hT j₀).2.2.2.2
      (hQ0 ▸ (hT j₀).1) (hQ0 ▸ (hQ j₀).2.2.2.2.2) hBand
      (hgd.mono hWΩ) (hgi.mono hWΩ) hgb hY hp' E' hga M'
  have hJP:∀z∈S A.h,R (M'.L.T' (J z))=A.P z:=by
    intro z hz
    change (B.Q∘D₀.φ) (p' (M'.L.T' (J z)))=A.P z
    rw[hJphys _ hz,hGe _ (A.chart.af.maps hz).1]
  have hNear':dd 0 (M'.L.T' w₀)≤C:=by rwa[hM']
  let r₀:Fin d:=⟨0,by omega⟩
  have hVr:Rrank.v r₀∈f '' littleFill Lmid:=
    (show Rrank.v r₀∈{z|z∈f '' littleFill Lmid∧f^[p*q] z=N.y} from Rrank.vFiber ▸ mem_range_self r₀).1
  have hOrd:=actual_raw_band_ordinary_inverse_witness hd hc.1 (hQ0 ▸ (hQ j₀).2.1) hQG A RA
    N.gap.2.2.1 N.gapWidth (Rrank.left r₀) (Rrank.right r₀) (Rrank.bounds r₀).1 (Rrank.bounds r₀).2.2
    hAP N.gap.1 N.gap.2.1 hyQ
    (Rrank.vLand r₀) hVr hVc hVm hVP M'.L hJd hJm hJp hJP hRd hRreg
    hIter.1 hIter.2.1 hIter.2.2.1 hBackFull hRef hε hεh hUd hUm hUP hUp hμm hμp hLim
  obtain ⟨Left⟩:=actual_simultaneous_ranked_left_caps hd hc.1 Rrank (hQ0 ▸ (hQ j₀).2.1) hQG A RA
    N.gap.2.2.1 N.gapWidth hAP N.gap.1 N.gap.2.1 hyQ
    hVc hVm hVP M'.L hJd hJm hJp hJP hRd hRreg hIter.1 hIter.2.1 hIter.2.2.1 hBackFull
    hRef hε hεh hUd hUm hUP hUp hμm hμp hLim hm hmh hw₀ hwi hNear'
  let Pmid:MarkedReturnData d (p*q) c:=⟨Lmid,G.Ueq,G.Vconn,G.Vbounded,G.Vfull,G.skip,G.zero⟩
  have hNC:∀i:Fin d,Rrank.v i≠N.y→IsPreconnected ((f '' littleFill Lmid)\{Rrank.v i}):=by
    intro i hi
    have hv:Rrank.v i∈(f '' littleFill Lmid)∧f^[p*q] (Rrank.v i)=N.y:=by
      exact show Rrank.v i∈{z|z∈f ''littleFill Lmid∧f^[p*q] z=N.y} from Rrank.vFiber ▸ mem_range_self i
    exact actual_arbitrary_phase_fixed_access_preimage_noncut (j:=1) hd hpq hc Pmid
      (by simpa only[iterate_one] using hyQ)
      (by simpa only[iterate_one] using hv.1) N.returnFix hv.2 N.gap.1 hAP
  have hKF:MapsTo (f^[p*q]) (T j₀) (T j₀):=by
    exact image_subset_iff.1 ((actual_base_return_flower_onto hd (by omega:0 < r) Lnext Gnext (childPhase i₀ j₀)).le)
  obtain ⟨Caps⟩:=actual_ranked_band_cap_chain hd hc.1 Rrank hCyc
    (hQ0 ▸ (hQ j₀).2.1) hQG hWo (hQ0 ▸ hQW) (hT j₀).2.1 (hQ0 ▸ (hT j₀).1) hKF
    (hQ0 ▸ (hQ j₀).2.2.2.2.2) hNC A RA Binner N.gap.2.2.1 N.gapWidth N.gap.1 N.gap.2.1
    hVc hVm hVP M'.L hJd hJm hJp hJP hRd hZd hZm hZP Tinner hFactor hRef hm hmh hw₀ hwi hNear' Left
  let zret:ℝ×ℝ→ℂ:=fun z=>M'.L.T' (J (V z))
  have hzc:ContinuousOn zret C₀:=M'.L.diff'.continuousOn.comp (hJd.continuousOn.comp hVc hVm)
    (hJm.comp hVm)
  have hzm:MapsTo zret C₀ (ball 0 1):=M'.L.maps'.comp (hJm.comp hVm)
  have hzP:∀z∈C₀,R (zret z)=physicalStrip hd c (z.2,z.1):=fun z hz=>(hJP _ (hVm hz)).trans (hVP _ hz)
  have hzNorm:∀z∈C₀,p' (zret z)=g (physicalStrip hd c (z.2,z.1)):=by
    intro z hz;exact (hJphys _ (hVm hz)).trans (congrArg g (hVP _ hz))
  refine ⟨g,hgd,hgi,hga,hGK,zret,hzc,hzm,hzP,hzNorm,hRef,?_⟩
  rw[←hM']
  exact ⟨⟨⟨Left,Caps⟩⟩,hOrd⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
