/- Recovery reconstruction: actual omitted finite-class metric
on the relative sewn source, with true positive contour endpoints,
same original source compact and marked cover, and literal
completed physical gap. The output is a unit analytic length
test, not an assumed abstract Base.end_metric. -/
module
public import GeneralMultibrot.ActualALRelativeGapEndpoints
public import GeneralMultibrot.ActualALSewnCompletedOmittedGap
public import GeneralMultibrot.ActualALLiteralFlowLength
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal unitInterval BigOperators
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRArbitraryBaseTower GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnRelativePaletteGeometry GeneralMultibrot.ActualALSewnRelativeThin
open GeneralMultibrot.ActualALRelativeAllTestTrim GeneralMultibrot.ActualALSewnRelativeTrim
open GeneralMultibrot.ActualALRelativeCoreMetrics GeneralMultibrot.ActualALFullTargetTrimRadial
open GeneralMultibrot.ActualALRelativeLowerEnvironment GeneralMultibrot.ActualALRelativeGapEndpoints
open GeneralMultibrot.ActualALProperThinComponents GeneralMultibrot.ActualALSewnPhysicalDiskLabels
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualPrimitiveProjectedNontrivial GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.ActualALEscapeAllEndTests GeneralMultibrot.ActualALPositiveTrimGapTails
open GeneralMultibrot.ActualALSewnCompletedOmittedGap GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.ActualPrimitiveTrimmedMarking GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitiveLiteralProjection
open GeneralMultibrot.ActualPrimitiveEndCompactness
namespace GeneralMultibrot.ActualALRelativeOmittedMetric
set_option autoImplicit false
set_option maxHeartbeats 4800000
variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
variable {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
variable {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N level:ℕ}(A:PhysicalLagContext G V A₀ N)
variable {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A level T')
variable (s:ℕ)(U:RelativeFineTimeData A M (s*(towerPeriod 1 T'.relative (level+1))))
variable [NeZero (towerPeriod 1 T'.relative (level+1))]
variable (B:PaletteGeometry A M s U)(w₀:target U.R)
variable (L:LowSystem (M.marked.B.S).S)
variable {w Wout:ℝ}(Ar:Arcs (towerPeriod 1 T'.relative (level+1)) 1 w Wout 53)
variable (arc:Ar.Arc→Arc (M.marked.B.S).P (M.marked.B.S).h)
variable (Z:AllTestTrim A M s U B w₀ L Ar arc)
local notation "p₀"=>towerPeriod 1 T'.relative (level+1)
local notation "Aₙ"=>A.time.A (s*p₀)
local notation "M₀"=>Z.thin.thin.M
local notation "H"=>M.marked.B.S.S
local notation "a"=>cuts A M s U B w₀ L Ar arc Z
local notation "Xₜ"=>sourceThin A M s U B w₀ L Ar arc Z
local notation "Vₜ"=>sourceOuter A M s U B w₀ L Ar arc Z
local notation "Kₜ"=>sourceHoles A M s U B w₀ L Ar arc Z
local notation "q₀"=>lowerQ A M s U B w₀ L Ar arc Z

theorem actual_thin_source_sub_original:Xₜ⊆(physicalDomain (A.time.A (s*p₀)).D (sourcePalette A M s U)):=by
  intro z hz
  refine ⟨hz.1.1,?_⟩
  intro h
  obtain ⟨j,hj⟩:=mem_iUnion.1 h
  exact hz.2 (mem_iUnion.2 ⟨j,subset_closure (Z.thin.coreInside j hj)⟩)

variable (hB:∀α,(arc α).e=some (phase (Ar.asrc α)))
include hB in
theorem actual_relative_omitted_metric(j:Fin U.P.m)(F:Finset Ar.Arc)
    (hF:∀α∈F,Ar.asrc α=ov B.D w₀ M₀ (Z.thin.F j)):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2)≤ENNReal.ofReal
      (deg B.D w₀ M₀ (Z.thin.F j)*(Ar.lw (ov B.D w₀ M₀ (Z.thin.F j))-(∑α∈F,Ar.X α)+2*F.card+2))∧
      ∀{g:ℝ→ℂ}{u v:ℝ}{k:Option (Fin U.P.m)}
        (S₀:RawGap (U:=Vₜ) (K:=Kₜ) g u v (some j) k),
        (∀α∈F,¬∃R₀:MarkedPath (Y:=(physicalDomain (A.time.A 0).D (targetPalette A M))) (arc α),R₀.path=q₀∘gapPath S₀.γ S₀.inner)→
        ∀{f Df:ℝ→ℂ},(∀t:J,f t=S₀.γ (toClosed t))→
          (∀t∈Ioo (0:ℝ) 1,HasDerivAt f (Df t) t)→ContinuousOn Df (Ioo 0 1)→
          1≤∫⁻t in Ioo (0:ℝ) 1,ρ (f t)*‖Df t‖ₑ:=by
  let i:=ov B.D w₀ M₀ (Z.thin.F j)
  let tag:Tag Ar:=⟨i,⟨F,hF⟩⟩
  have hi:phase i=U.P.index j:=by dsimp[i];rw[Z.thin.phaseLabel];exact (ZMod.finEquiv p₀).symm_apply_apply _
  obtain ⟨ρ,hρ,hArea,hMetric⟩:=actual_relative_core_metric A M s U B w₀ L Ar arc Z j tag hi
  have hCost:ActualALEscapeAllEndTests.B Ar tag+1=
      Ar.lw i-(∑α∈F,Ar.X α)+2*F.card+2:=by simp only[tag,ActualALEscapeAllEndTests.B];ring
  refine ⟨ρ,hρ,hCost ▸ hArea,?_⟩
  intro g u v k S₀ hNo f Df hf hDiff hCont
  let eb:=some (U.P.index j)
  let fb:=k.map (mark A M s U)
  have hE:∀α:tag.2.val,(arc α.val).e=eb:=by
    intro α;rw[hB,hF _ α.property,hi]
  have hδE:Z.δ≤(Z.test tag).ε*(M.marked.B.S).h eb:=by
    have he:=Z.δtest tag
    simpa only[eb,ActualALEscapeAllEndTests.K,tag,hi] using he
  have hSeed:∀z∈Z.thin.O j∩(physicalDomain (A.time.A (s*p₀)).D (sourcePalette A M s U)),∃u∈S (U.S.h (some j)),U.S.P (some j) u=z∧
      (U.L j).T u∈S (min ((Z.test tag).ε*(M.marked.B.S).h eb) (L.k eb)):=by
    intro z hz
    obtain ⟨u,hu,he,hT⟩:=Z.thin.allSeed j z hz
    exact ⟨u,hu,he,S_mono (le_min hδE (Z.δlow eb).2) hT⟩
  have hRegular:=actual_completed_gap_regular A M s U B w₀ L Ar arc Z S₀.γ S₀.inner
  have hW:∀t:unitInterval,S₀.γ t∈(A.time.A (s*p₀)).D:=fun t=>(hRegular t).1
  have h0:S₀.γ 0∈Z.thin.O j:=Z.thin.fullBuffer j S₀.start
  have hX:∀t:J,S₀.γ (toClosed t)∈(physicalDomain (A.time.A (s*p₀)).D (sourcePalette A M s U)):=fun t=>
    actual_thin_source_sub_original A M s U B w₀ L Ar arc Z
      (S₀.inner _ (toClosed_ne0 t) (toClosed_ne1 t))
  let β:J→trimmed H L a:=physicalTrimMap A M s U B w₀ L Ar arc Z∘gapPath S₀.γ S₀.inner
  have hβ:Continuous β:=(actual_physical_trim_map_cover A M s U B w₀ L Ar arc Z).1.continuous.comp S₀.proper.continuous
  have hProj:∀t:J,U.R.G (S₀.γ (toClosed t))=(β t:ℂ):=fun _=>rfl
  have hEnd0:AtPositiveEnd (P:=(M.marked.B.S).P) a (U.R.G (S₀.γ 0)) eb:=
    actual_gap_projected_positive_mark A M s U B w₀ L Ar arc Z S₀.γ S₀.inner 0 (some j) S₀.start
  have hEnd1:AtPositiveEnd (P:=(M.marked.B.S).P) a (U.R.G (S₀.γ 1)) fb:=
    actual_gap_projected_positive_mark A M s U B w₀ L Ar arc Z S₀.γ S₀.inner 1 k S₀.finish
  have hEq:pulledPath H L a (E:=Z.trim.radial) β=q₀∘gapPath S₀.γ S₀.inner:=by
    funext t;apply Subtype.ext;rfl
  have hNon:¬PTriv (pulledPath H L a (E:=Z.trim.radial) β):=by
    rw[hEq];exact actual_retained_gap_projection_nontrivial A M s U B w₀ L Ar arc Z S₀
  have hNo':∀α:tag.2.val,¬∃R₀:MarkedPath (Y:=(physicalDomain (A.time.A 0).D (targetPalette A M))) (arc α.val),R₀.path=pulledPath H L a (E:=Z.trim.radial) β:=by
    intro α;rw[hEq];exact hNo _ α.property
  have hHa:=fun j=>And.intro (Z.fullPositive j).le (Z.fullHalf j)
  exact actual_sewn_completed_omitted_gap_length H L Z.small a hHa Z.fullSmall Z.fullPositive
    Z.trim.radialInverse (M.marked.B.S).exhaust B.targetHoles.openDomain
    (fun C hC hSub=>actual_compact_avoids_ends hC hSub)
    (U.S.S.af (some j)) (actual_original_source_open A M s U) (A.time.A (s*p₀)).Dopen U.R.diff
    eb fb (U.L j).Td (U.L j).Tm (U.L j).RT (U.L j).phys
    (fun α:tag.2.val=>arc α.val) (Z.test tag).l (Z.test tag).r hE (fun α=>((Z.test tag).int α).2)
    Z.δpos (Z.δlow eb).2 hδE (Z.test tag).pos (Z.far tag) Z.avoid
    hMetric (Z.thin.oo j) hSeed S₀.γ hW h0 hX β hβ hProj hEnd0 hEnd1 hNon hNo' hf hDiff hCont
end GeneralMultibrot.ActualALRelativeOmittedMetric
