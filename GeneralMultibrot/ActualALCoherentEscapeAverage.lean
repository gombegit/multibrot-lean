/- Recovered same-D actual all-depth escaping initial lift and large/small period mass adapters; not kernel revalidated. -/
module
public import GeneralMultibrot.ActualALRelativeEscapeAverage
public import GeneralMultibrot.ActualALCoherentEscapeInitialData
public import GeneralMultibrot.ActualALCoherentTimeInclusions
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical unitInterval ENNReal Finset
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
open GeneralMultibrot.ActualALSewnThinFiberBound
open GeneralMultibrot.ActualALSewnPhysicalDiskFamily
open GeneralMultibrot.ActualALProperThinComponents GeneralMultibrot.ActualALSewnPhysicalDiskLabels
open GeneralMultibrot.ActualALSewnPhysicalDiskFamily GeneralMultibrot.ActualALPositiveTrimGapTails
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.ActualALRelativeLowerCount GeneralMultibrot.ActualALSewnFrameMeasure
open GeneralMultibrot.ActualALSewnThinFrameSurface GeneralMultibrot.ActualALSewnUpperFullTails
open GeneralMultibrot.ActualALSewnUpperOuterSafety GeneralMultibrot.ActualALSewnUpperMarkedEnds
open GeneralMultibrot.ActualALSewnUpperArch GeneralMultibrot.ActualALSewnUpperRim
open GeneralMultibrot.ActualALSewnUpperFrameLabels GeneralMultibrot.ActualALUpperProperSegments
open GeneralMultibrot.PrimitiveActualGaloisFactor GeneralMultibrot.PrimitiveActualGaloisAction
open GeneralMultibrot.ActualALSewnUpperSegmentFields GeneralMultibrot.ActualALSewnActualTinyPoint
open GeneralMultibrot.ActualALRelativeFrameEnvironment GeneralMultibrot.ActualALRelativeMeasuredFrame
open GeneralMultibrot.ActualALRelativeEscapeContactProvider GeneralMultibrot.ActualALRelativeLowerMeasured
open GeneralMultibrot.ActualALUpperDownProjection GeneralMultibrot.ActualALSewnLiteralUpperRep
open GeneralMultibrot.ActualALSewnUpperLiteralEnds GeneralMultibrot.ActualALSewnUpperFrameDownGeometry
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk GeneralMultibrot.ActualPrimitivePhysicalGapPaths
open GeneralMultibrot.ActualALRetainedReadouts GeneralMultibrot.ActualALSewnFrameAtlas
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.ActualALPartialLeafSmooth
open GeneralMultibrot.ActualALSewnPhysicalDiskFamily MeasureTheory
open GeneralMultibrot.ActualALRelativeUpperGap GeneralMultibrot.ActualALSewnLocalPas
open GeneralMultibrot.ActualALSewnRetainedPassages GeneralMultibrot.ActualALSewnUpperOuterRetraction
open GeneralMultibrot.ActualALRawContactRead GeneralMultibrot.ActualALSewnLiteralBorel
open GeneralMultibrot.ActualALRetainedBorelRegistry GeneralMultibrot.ActualALIndexedPartialLift
open GeneralMultibrot.ActualPrimitiveTrivialGapCompression GeneralMultibrot.ActualPrimitiveFreeCompletedGap
open GeneralMultibrot.ActualPrimitiveRawContactPartition GeneralMultibrot.ActualFiniteContactWalk
open GeneralMultibrot.ActualFiniteIslandWalk GeneralMultibrot.ActualALCompactContactRegistry
open GeneralMultibrot.ActualALSewnOuterArch GeneralMultibrot.RouteOrder
open GeneralMultibrot.ActualALRelativeUpperWalkLeaves
open GeneralMultibrot.ActualALRelativeSkippedPassages
open GeneralMultibrot.ActualALRelativeRetainedPassages
open GeneralMultibrot.ActualALRelativeRouteSystem GeneralMultibrot.ActualALSewnClosedFromProper
open GeneralMultibrot.PrimitiveProperFromClosedHomotopy GeneralMultibrot.ActualALSewnTinyRingTails
open GeneralMultibrot.ActualALSewnActualTinyPoint
open GeneralMultibrot.ActualALRelativeRoutePas GeneralMultibrot.PrimitiveActualRimCoordinate
open GeneralMultibrot.PrimitiveRouteQuotient GeneralMultibrot.ActualALRelativeLowerBorel
open GeneralMultibrot.RoutePunct GeneralMultibrot.PrimitiveCoverIslandRank
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.ActualALRelativeRouteBorel GeneralMultibrot.ActualALRelativeDeckCount
open GeneralMultibrot.ActualALUpperSegmentAction GeneralMultibrot.PrimitiveRouteCrossingBridge
namespace GeneralMultibrot.ActualALCoherentEscapeAverage
open GeneralMultibrot.ActualALRelativeLowerMarks GeneralMultibrot.ActualALSewnLowerClassCount
open GeneralMultibrot.ActualALSewnLargeTailMarks GeneralMultibrot.ActualALSewnUpperCollarGeometry
open GeneralMultibrot.ActualALEnlargedCollarClamp GeneralMultibrot.ActualPrimitivePhysicalCollarClamp
open GeneralMultibrot.ActualALSewnUpperFrameAtlas GeneralMultibrot.ActualPrimitiveThinSystem
open GeneralMultibrot.ActualPrimitiveEndCompactness GeneralMultibrot.PrimitiveCanonicalProperClass
set_option autoImplicit false
set_option maxHeartbeats 4600000
variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
variable {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
variable {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N level:ℕ}(A:PhysicalLagContext G V A₀ N)
variable {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A level T')

open GeneralMultibrot.ActualALCoherentEscapeInitialData GeneralMultibrot.ActualALRelativeEscapeAverage
open GeneralMultibrot.ActualALCompleteFixedDiagram GeneralMultibrot.PrimitiveActualCompleteArcsDistinct
open GeneralMultibrot.ActualALEscapeTerminalSmallPrefix GeneralMultibrot.ActualALEscapingWalkBudget
open GeneralMultibrot.ActualALIncompletePrefix GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.PrimitiveWalkLossFull GeneralMultibrot.ActualALPhysicalMarkedEndSystem
variable (s:ℕ)
local notation "p₀"=>towerPeriod 1 T'.relative (level+1)
variable [NeZero (towerPeriod 1 T'.relative (level+1))]
local notation "Aₙ"=>A.time.A (s*p₀)
local notation "A₀'"=>A.time.A 0
local notation "Inc"=>A.time.incAt 0 (s*p₀) (Nat.zero_le _)
local notation "C₀"=>fun k:Fin p₀=>actualFlower M.packet.Child.L (M.packet.r k)
local notation "H"=>M.marked.B.S.S
local notation "P₀"=>M.marked.B.S.P
local notation "h₀"=>M.marked.B.S.h
variable {m:ℕ}(a:Fin m→Arc (M.marked.B.S.P) (M.marked.B.S.h))
variable (D:MeasuredCanonicalFamily (M.marked.B.S.S) a)
variable (hcard:Fintype.card {i:Fin m//0<D.X i}+3≤3*(towerPeriod 1 T'.relative (level+1)))
variable (hm:m≤14*(towerPeriod 1 T'.relative (level+1)))
variable (hneq:∀i j,i≠j→¬(a i).Rel (M.marked.B.S.S).pos (a j))
variable (hcomplete:∀b:Arc (M.marked.B.S.P) (M.marked.B.S.h),2<b.wid→∃i,b.Rel (M.marked.B.S.S).pos (a i)∧0<D.X i)
variable (hInc:∀e,∑i,incid a i e*D.X i≤1/(M.marked.B.S.h) e)
variable (hErr:∑e,(1/(M.marked.B.S.h) e-∑i,incid a i e*D.X i)≤53*(towerPeriod 1 T'.relative (level+1)))
variable (hLo:∀i x,x∈Ioo 0 (D.X i)→∀O∈physicalF (A.time.A 0).D (fun k=>(A.time.A 0).H '' (fun k:Fin (towerPeriod 1 T'.relative (level+1))=>actualFlower M.packet.Child.L (M.packet.r k)) k) (a i).e,
    (D.q i)⁻¹'O∈𝓝[Bx (D.X i)] (x:ℂ))
variable (hHi:∀i x,x∈Ioo 0 (D.X i)→∀O∈physicalF (A.time.A 0).D (fun k=>(A.time.A 0).H ''(fun k:Fin (towerPeriod 1 T'.relative (level+1))=>actualFlower M.packet.Child.L (M.packet.r k)) k) (a i).f,
    (D.q i)⁻¹'O∈𝓝[Bx (D.X i)] ((x:ℂ)+Complex.I))
local notation "e₀"=>fun i:Fin m=>CanonicalIdeal.Arc.e (a i)
local notation "f₀"=>fun i:Fin m=>CanonicalIdeal.Arc.f (a i)
local notation "Initial"=>HorizontalInitialData Aₙ A₀' Inc C₀ e₀ f₀ (X:=D.X) (q:=D.q)
local notation "Bad"=>fun Q:Initial=>horizontalBad Aₙ A₀' Inc C₀ e₀ f₀ Q

include hLo in
/-- The same chosen diagram gives actual horizontal seed data at
EVERY depth, with exact terminal escape (including height one). -/
theorem actual_coherent_initial_data:Nonempty Initial:=by
  apply actual_horizontal_initial_data Aₙ A₀' Inc C₀ M.marked.coarseSub e₀ f₀ D.rect.hol
  intro i k hk x hx O hO
  exact hLo i x hx O (by rw[hk];exact hO)

variable (Q:(HorizontalInitialData (A.time.A (s*(towerPeriod 1 T'.relative (level+1)))) (A.time.A 0) (A.time.incAt 0 (s*(towerPeriod 1 T'.relative (level+1))) (Nat.zero_le _)) (fun k:Fin (towerPeriod 1 T'.relative (level+1))=>actualFlower M.packet.Child.L (M.packet.r k)) (fun i:Fin m=>CanonicalIdeal.Arc.e (a i)) (fun i:Fin m=>CanonicalIdeal.Arc.f (a i)) (X:=D.X) (q:=D.q)))
variable {K ε C:ℝ}(hK:0<K)
variable (hScale:∀i:Fin (towerPeriod 1 T'.relative (level+1)),1/(M.marked.B.S.h) (some i)≤2*K)
variable (hW:1/(M.marked.B.S.h) none≤K)

include hcard hneq hcomplete hInc hErr hHi hK hScale hW in
theorem actual_coherent_escape_large
    (hBudget:∀(p:ℕ)[NeZero p],∀K Wout:ℝ,0<K→Wout≤K→4*C/ε≤p→4*C/ε≤K→
      ∀B:Base p s (d^s) 1 (2*K) Wout 53,∀V:Cover B (fun D v e=>actualTraceClassBound D s v e),
        (∀ell,B.sTgt (B.seg ell (B.slen ell-1))=none)→B.μ.real univ≤ε*(p:ℝ)*K)
    (hp:4*C/ε≤p₀)(hKL:4*C/ε≤K):
    (lm D.X).real (Bad Q)≤ε*(p₀:ℝ)*K:=by
  obtain ⟨U⟩:=actual_AL_relative_lag_fine_time A M (s*p₀)
  let O:=(A.time.A 0).D
  let F:=fun i:Fin p₀=>(A.time.A 0).H ''C₀ i
  have hF:PhysicalHoles O F:={
    two:=M.pPos
    openU:=(A.time.A 0).Dopen
    compact:=fun i=>(M.marked.coarse.compact i).image (A.time.A 0).H.continuous
    sub:=fun i=>((image_mono (M.marked.coarseSub i)).trans (A.time.A 0).HC.le).trans (A.time.A 0).CD
    disj:=fun i j hne=>Set.disjoint_image_of_injective (A.time.A 0).H.injective (M.marked.coarse.disjoint hne) }
  obtain ⟨L⟩:=actual_low_system hF H M.marked.B.S.exhaust
  obtain ⟨Ar,arc,idx,forward,hRep,hRev,hWt,hB0,hB1,hLw,hComplete,hDistinct,hMass⟩:=
    actual_complete_arcs_with_distinctness H a D (by positivity:0<2*K) (by norm_num: (1:ℝ)≤1)
      (by norm_num:(1:ℝ)≤1.05) (fun i=>by simpa using hScale i) hcard hneq hcomplete hInc hErr
  have hHi':∀i k,f₀ i=some k→∀x∈Ioo 0 (D.X i),∀W∈𝓝ˢ ((A.time.A 0).H ''C₀ k),(D.q i)⁻¹'W∈𝓝[Bx (D.X i)] ((x:ℂ)+Complex.I):=
    fun i k hk x hx W hW=>hHi i x hx W (by change (a i).f = some k at hk; rw[hk];exact hW)
  have hMax:=actual_horizontal_bad_escapes Aₙ A₀' Inc C₀ M.marked.coarseSub M.marked.coarse.compact
    (fun i=>(M.marked.coarse.nontrivial i).nonempty) e₀ f₀ hHi' Q
  have hStart:=actual_horizontal_bad_start Aₙ A₀' Inc C₀ e₀ f₀ Q
  have hQ:∀α:Ar.Arc,Rec (arc α):=fun α=>Classical.choice (exists_rec H GeneralMultibrot.CanonicalQuadIntegral.quadMap (arc α))
  exact actual_relative_large_escape A M s U L Ar arc hDistinct (fun α=>(hWt α).2) hB0 hB1 hLw hQ
    Q.Lift D.rect.inj D.rect.disj (actual_horizontal_bad_meas Aₙ A₀' Inc C₀ e₀ f₀ Q) hMax (nearPhase e₀) hStart
    rfl hK hW hBudget hp hKL

include hHi in
theorem actual_coherent_escape_small:
    (lm D.X).real (Bad Q)≤m*(A.time.A (s*p₀)).h⁻¹:=by
  have hHi':∀i k,f₀ i=some k→∀x∈Ioo 0 (D.X i),∀W∈𝓝ˢ ((A.time.A 0).H ''C₀ k),(D.q i)⁻¹'W∈𝓝[Bx (D.X i)] ((x:ℂ)+Complex.I):=
    fun i k hk x hx W hW=>hHi i x hx W (by change (a i).f = some k at hk; rw[hk];exact hW)
  have hMax:=actual_horizontal_bad_escapes Aₙ A₀' Inc C₀ M.marked.coarseSub M.marked.coarse.compact
    (fun i=>(M.marked.coarse.nontrivial i).nonempty) e₀ f₀ hHi' Q
  have hStart:=actual_horizontal_bad_start Aₙ A₀' Inc C₀ e₀ f₀ Q
  have hGeom:=G.K_geometry (s*p₀)
  have hSub:∀i,C₀ i⊆G.K (s*p₀):=(fun i=>(M.marked.coarseSub i).trans (G.nested_caps (Nat.zero_le (s*p₀))))
  have hL:∀ell∈Bad Q,Tendsto (fun t:ℝ=>(Q.Lift ell.1).endpoint (linePt ell.2 t)) (𝓝[>] 0) (𝓝ˢ (A.time.A (s*p₀)).C):=by
    intro ell he O hO
    apply (hStart ell he O ?_).mono (fun _ h=>h.2)
    apply mem_nhdsSet_iff_forall.2
    intro z hz
    exact mem_nhdsSet_iff_forall.1 hO z ((A.time.A (s*p₀)).HC ▸ image_mono (hSub (nearPhase e₀ ell.1)) hz)
  exact actual_escaping_family_small_prefix Aₙ hGeom.2.1 hGeom.2.2.1 hGeom.2.2.2 Q.Lift
    (actual_horizontal_bad_meas Aₙ A₀' Inc C₀ e₀ f₀ Q) (fun ell he=>he.2.1) D.rect.inj hMax hL

end GeneralMultibrot.ActualALCoherentEscapeAverage
