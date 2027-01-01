/- Actual complete same-record selected family, fixed-p escape adapter dependency forthcoming. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualALGlobalSameRecordSelection
public import GeneralMultibrot.ActualALActualCommonGoodFamily
public import GeneralMultibrot.ActualALCoherentEscapeFixedPeriod
public import GeneralMultibrot.ActualALCoherentEscapeAverage
public import GeneralMultibrot.ActualALRelativeCompleteFixedDiagram
public import GeneralMultibrot.ActualALGlobalOuterRoute
public import GeneralMultibrot.ActualALActualTwoDepthSelection
public import GeneralMultibrot.ActualALFixedLagCornerCut
public import GeneralMultibrot.ActualALAllLabelOuterMetric
public import GeneralMultibrot.ActualALGlobalGoodMassSelection
public import GeneralMultibrot.ActualALActualTimeTestLoss
public import GeneralMultibrot.ActualALGlobalClassCapacity
public import GeneralMultibrot.ActualALLagS5FixedLabelExclusion
public import GeneralMultibrot.ActualALNoncircularConstants
public import GeneralMultibrot.ActualALStarSelectionScalar
public import GeneralMultibrot.ActualALActualTimeDepthTest
public import GeneralMultibrot.ActualALOriginalStarTimeVisit
public import GeneralMultibrot.ActualALGlobalCanonicalStarDictionary
public import GeneralMultibrot.ActualALRelativePartialPhysicalS4Atlas
public import GeneralMultibrot.ActualALActualFirstOtherMetricRoute
public import GeneralMultibrot.ActualALOrientedPrimaryAuxiliaryTests
public import GeneralMultibrot.ActualALFirstOtherStarGap
public import GeneralMultibrot.ActualALGlobalOuterSeparatorMetric
public import GeneralMultibrot.ActualALZeroTimeDistinctPrimary
public import GeneralMultibrot.ActualALOldStarHostCapacity
public import GeneralMultibrot.ActualALInnerFixedStarHost
public import GeneralMultibrot.ActualALRelativePalettePrimary
public import GeneralMultibrot.ActualDLH4PhysicalRingTransports
public import GeneralMultibrot.ActualALModelSeparatorVisit
public import GeneralMultibrot.ActualALFixedRegistryLiteralMetricRoute
public import GeneralMultibrot.ActualALMeasuredH1GapDispatch
public import GeneralMultibrot.ActualALMeasuredOrientedLiteralIdentity
public import GeneralMultibrot.ActualALFixedCanonicalStarRegistry
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex unitInterval MeasureTheory
open scoped ENNReal BigOperators
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.ActualALWideSheetMiddleLines GeneralMultibrot.ActualALWideSheetEndCensus
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualALClassType GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualALWideSheetAtlas GeneralMultibrot.ActualALPhysicalCornerMass
open GeneralMultibrot.ActualALCoherentEscapeInitialData
open GeneralMultibrot.ActualALLiteralDepthMetricTests
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualALModelSeparatorVisit
open GeneralMultibrot.ActualALModelInverseStarGeometry GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualSeparatorPullback GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualCutCellSetup
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarPathClassification
open GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualALInnerFixedStarHost GeneralMultibrot.ActualALSheetMetricAggregate
open GeneralMultibrot.ActualPhaseAStarVisits GeneralMultibrot.ActualPhaseAOrbitCellIncidence
open GeneralMultibrot.ActualOuterCellSeparators GeneralMultibrot.ActualALFirstOtherStarGap
open GeneralMultibrot.ActualALPrimaryAuxiliaryTestAssembly GeneralMultibrot.ActualALStarWeightCapacity
open GeneralMultibrot.ActualALMeasuredStarSelection GeneralMultibrot.ActualALFullMeasuredLiftFlow
open GeneralMultibrot.ActualALIncidentAuxiliaryMetric
open GeneralMultibrot.ActualPhaseAStarDiskSetup GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualALStarSelectionScalar GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.FoliatedRectangleFlow.Flow
open GeneralMultibrot.ActualALFixedLagCornerCut GeneralMultibrot.ActualALBoundedLagLightBudget
open GeneralMultibrot.CanonicalActualALHorizontalMass GeneralMultibrot.ActualALSelectionLossConstants
open GeneralMultibrot.ActualALCoherentEscapeAverage GeneralMultibrot.PrimitiveWalkLossFull
open GeneralMultibrot.RouteOrder
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
open GeneralMultibrot.RepellingLandingMotion (RepellingInfinite)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 4100000
local notation "Ipar" => Ioo (0:ℝ) 1

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (P:RelativePhysicalMarkGeometry A M)(Z:CoarseMarkAtlas A M P)(B:ActualCoarseAtlas A M P Z)
    (U:RelativeFineTimeData A M 1)(C₁:ArbitraryTimeFineMarkAtlas A M P 1 U)
    (hp:3≤towerPeriod 1 T'.relative (i+1))

local notation "p₀" => towerPeriod 1 T'.relative (i+1)
local notation "P₀" => M.marked.B.S.P
local notation "h₀" => M.marked.B.S.h
local notation "B₀" => A.time.A 0
local notation "K_b" => relativeCoarsePhysical A M
variable [NeZero (towerPeriod 1 T'.relative (i+1))]
variable {δ:ℝ}(Par:Parameters d b δ)
local notation "l" => Par.S*p₀
local notation "B_l" => A.time.A l

/-- All quantitative and literal path data for the actual
same-record selected family on the caller's SAME chosen
physical lag tower and normalized marked model. The selected
canonical diagram is unique to this invocation (not replaced
between escape, H1, S4, outer, S5 and H4). -/
structure ActualALRecordSelection (K:ℝ) where
  m:ℕ
  a:Fin m→Arc P₀ h₀
  D:MeasuredCanonicalFamily M.marked.B.S.S a
  Mrect:∀k,FullMarkedFlower M.marked.B.S.S (a k)
  rectEq:∀k,D.R k=(Mrect k).M.R
  count:m≤14*p₀
  nonrepeat:∀k j,k≠j→¬(a k).Rel M.marked.B.S.S.pos (a j)
  complete:∀a':Arc P₀ h₀,2<a'.wid→∃k,a'.Rel M.marked.B.S.S.pos (a k)
  lower:∀j x,x∈Ioo 0 (D.X j)→∀O∈physicalF (A.time.A 0).D (fun k=>(A.time.A 0).H ''K_b k) (a j).e,
    (D.q j)⁻¹'O∈𝓝[Bx (D.X j)] (x:ℂ)
  upper:∀j x,x∈Ioo 0 (D.X j)→∀O∈physicalF (A.time.A 0).D (fun k=>(A.time.A 0).H ''K_b k) (a j).f,
    (D.q j)⁻¹'O∈𝓝[Bx (D.X j)] ((x:ℂ)+Complex.I)
  initial:HorizontalInitialData B_l B₀ (A.time.incAt 0 l (Nat.zero_le _)) K_b
      (fun k=>(a k).e) (fun k=>(a k).f) (X:=D.X) (q:=D.q)
  returns:∀t:Fin (l+1),AllTimePieceReturn A M l t.val
  H1:MeasuredActualH1Family A M P Z B U C₁ hp D initial.Lift returns
  Good:Set (Fin m×ℝ)
  Leaf:∀ell:Good,CompleteTimeGoodLeaf A M P Z B D initial.Lift returns ell.val
  Wset:Finset (Fin m)
  GC:GlobalCanonicalStarDictionary A M P Z B U C₁ hp D initial returns H1 Wset
  x:↥(M.Z i).X
  newest:x∈modelInnerCenters A M
  selected:ActualTwoDepthSelection A M P Z B U C₁ hp D Mrect initial returns H1 Good Leaf Wset GC x δ K

/-- Actual complete family selection: choose each finite physical
and analytic object on the same lagged cap. The only quantitative
input beyond the true physical width comparison is the earlier
UNIFORM scalar walk theorem evaluated on the actual sewn Cover.
There is no postulated good family, class atlas, corner bound,
per-star deficit or selected H4 path. SOURCE ONLY pending actual
dependencies, not a claim of fresh kernel closure. -/
theorem actual_AL_complete_record_selection
    (hED:∀c,E.chart c=parameterPhi d hd c)(hc:c∈RepellingInfinite d)
    (hb:∀k,T.q k≤b)(hVb:Bornology.IsBounded V)
    (hδ:0<δ)(hδ':δ<1/8)(hLag:i+1=Par.lag)
    {K:ℝ}(hK:0<K)(hKC:4*Par.C/Par.ε≤K)(hLarge:424*(d:ℝ)≤K)
    (hInner:∀j:Fin p₀,K/(d:ℝ)≤1/h₀ (some j))
    (hOuter:1/h₀ none≤K)
    (hScale:∀j:Fin p₀,1/h₀ (some j)≤2*K)
    (hLight:additiveLight Par≤Par.ε*K)
    (hCorner₀:additiveCorner Par≤Par.ε*K)
    (hCorner₁:additiveCorner Par≤Par.«λ»*wideFraction d*K)
    (hBig:6/δ≤wideFraction d*K/(2*(b:ℝ)^2))
    (hBudget:∀s≤Par.S,∀(p:ℕ)[NeZero p],∀K Wout:ℝ,
      Par.lag≤p→0<K→Wout≤K→4*Par.C/Par.ε≤K→
      ∀B:Base p s (d^s) 1 (2*K) Wout 53,
      ∀C:Cover B (fun D v e=>actualTraceClassBound D s v e),
        (∀ell,B.sTgt (B.seg ell (B.slen ell-1))=none)→B.μ.real univ≤Par.ε*(p:ℝ)*K):
    Nonempty (ActualALRecordSelection A M P Z B U C₁ hp Par K):=by
  classical
  obtain ⟨m,a,D,hm,hcard,hNe,hComplete,hInc,hErr,Mrect,hR,hLo,hHi⟩:=
    actual_AL_relative_complete_fixed_diagram A M
  have hComplete':∀a':Arc P₀ h₀,2<a'.wid→∃k,a'.Rel M.marked.B.S.S.pos (a k):=fun a' ha=>
    let ⟨k,h,_⟩:=hComplete a' ha;⟨k,h⟩
  obtain ⟨Q₂⟩:Nonempty (HorizontalInitialData B_l B₀ (A.time.incAt 0 l (Nat.zero_le _)) K_b
      (fun k=>(a k).e) (fun k=>(a k).f) (X:=D.X) (q:=D.q)):=by
    apply actual_horizontal_initial_data B_l B₀ _ K_b M.marked.coarseSub (fun k=>(a k).e) (fun k=>(a k).f) D.rect.hol
    intro i k hk x hx O hO
    exact hLo i x hx O (by rw [hk];exact hO)
  let R:∀t:Fin (l+1),AllTimePieceReturn A M l t.val:=fun t=>
    Classical.choice (actual_AL_all_time_piece_return A M (Nat.lt_succ_iff.1 t.isLt) (B.B (l-t.val)))
  have hPower(n:ℕ):n≤2^n:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [pow_succ]
      have hpow : 0 < 2 ^ n := by positivity
      omega
  have hpLag:Par.lag≤p₀:=by
    rw[←hLag]
    exact (hPower _).trans (actual_bounded_lag_period b T'.relative T'.bound (i+1)).1
  have hpC:4*Par.C/Par.ε≤(p₀:ℝ):=Par.lagEscape.trans (by exact_mod_cast hpLag)
  have hEsc: (lm D.X).real (horizontalBad B_l B₀ (A.time.incAt 0 l (Nat.zero_le _)) K_b
      (fun k=>(a k).e) (fun k=>(a k).f) Q₂)≤Par.ε*(p₀:ℝ)*K:=
    actual_coherent_escape_large_fixed_p A M Par.S a D hcard hNe hComplete hInc hErr hHi Q₂ hK hScale hOuter
      (fun Wout hWout B' C' hB=>hBudget Par.S le_rfl p₀ K Wout hpLag hK hWout hKC B' C' hB)
  have hHeight(k:Fin p₀):h₀ (some k)≤1:=by
    have hD:0<(d:ℝ):=by positivity
    have h1:1≤K/(d:ℝ):=(le_div_iff₀ hD).2 (by linarith)
    simpa using (le_div_iff₀ (M.marked.B.S.S.pos _)).1 (h1.trans (hInner k))
  obtain ⟨Good,hHor,hGood,hLeaf,hLost⟩:=actual_AL_common_good_family A M P Z B D Q₂ R hK Par hLag rfl hHeight hEsc hLight
  let Leaf:∀ell:Good,CompleteTimeGoodLeaf A M P Z B D Q₂.Lift R ell.val:=fun ell=>Classical.choice (hLeaf ell)
  obtain ⟨H1⟩:=actual_AL_measured_H1_family A M P Z B U C₁ hp D Q₂.Lift R hED hc hb hVb hComplete'
  let Wset:=Finset.univ.filter (fun k=>5<(Mrect k).M.R.W∧(a k).e≠none∧(a k).f≠none)
  have hw:∀k:Wset,5<(Mrect k.val).M.R.W:=fun k=>(Finset.mem_filter.1 k.property).2.1
  have hWi:∀k:Fin m,5<(Mrect k).M.R.W→(a k).e≠none→(a k).f≠none→k∈Wset:=
    fun k hw he hf=>Finset.mem_filter.2 ⟨Finset.mem_univ _,hw,he,hf⟩
  have hHoriz:∀k:Wset,(a k.val).e≠none∧(a k.val).f≠none:=fun k=>(Finset.mem_filter.1 k.property).2.2
  obtain ⟨GC⟩:=actual_AL_global_canonical_star_dictionary A M P Z B U C₁ hp D Q₂ R H1 Wset
  obtain ⟨x,hx,⟨S⟩⟩:=actual_AL_select_same_record_family A M P Z B U C₁ hp D Mrect Q₂ R H1 Good Leaf Wset GC
    hc hVb hR hLo hw hWi hHoriz hHor hGood hComplete' hNe hm hK hδ hδ' Par hLag rfl hLarge hInner hOuter hScale hInc hErr
    hLost hCorner₀ hCorner₁ hBig
  exact ⟨⟨m,a,D,Mrect,hR,hm,hNe,hComplete',hLo,hHi,Q₂,R,H1,Good,Leaf,Wset,GC,x,hx,S⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection
