/- Actual all-time light masks on the same coherent original D. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualALCompleteFixedDiagram
public import GeneralMultibrot.ActualALAllTimeLightMass
public import GeneralMultibrot.ActualALCoherentLeafCompletion
public import GeneralMultibrot.ActualALFixedLagCornerCut
public import GeneralMultibrot.ActualPrimitiveTrimmedEndGeometryChain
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
open GeneralMultibrot.ActualALCompleteFixedDiagram GeneralMultibrot.ActualPrimitiveIdealWidthUpper
open GeneralMultibrot.ActualALFixedLagCornerCut GeneralMultibrot.ActualALBoundedLagLightBudget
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
    {l m:ℕ}{a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h}
    (D:MeasuredCanonicalFamily M.marked.B.S.S a)
    (Mrect:∀k,FullMarkedFlower M.marked.B.S.S (a k))
local notation "p₀" => towerPeriod 1 T'.relative (i+1)
local notation "P₀" => M.marked.B.S.P
local notation "h₀" => M.marked.B.S.h
local notation "B₀" => A.time.A 0
local notation "B_l" => A.time.A l
local notation "K_b" => relativeCoarsePhysical A M

variable [NeZero (towerPeriod 1 T'.relative (i+1))]
variable (Q₂:HorizontalInitialData (A.time.A l) (A.time.A 0) (A.time.incAt 0 l (Nat.zero_le _))
      (relativeCoarsePhysical A M) (fun k=>(a k).e) (fun k=>(a k).f) (X:=D.X) (q:=D.q))
variable (R:∀w:Fin (l+1),AllTimePieceReturn A M l w.val)
local notation "Light" => fun t:Fin (l+1)=>ActualTimeLightBad (b:=b) A M (R t) (B.B (l-t.val))
      (optionMarkNum Z.num) (optionMarkList (B.r (l-t.val))) D Q₂.Lift

/-- Each actual earlier coarse surface has a new complete
marked width diagram for its LIGHT estimate only. This is
not a replacement for the original measured labels, which
remain D and Q₂ throughout. The positive trimmed weights
provide a ≤3p ideal interval census and true 53p deficit. -/
theorem actual_AL_coherent_all_time_light_budget
    (hHeight:∀e:Fin p₀,h₀ (some e)≤1)(t:Fin (l+1)):
    lm D.X (Light t)≤(p₀:ℝ≥0∞)*(b:ℝ≥0∞)*(d^t.val:ℕ)*allTimeLightConstant p₀ b:=by
  classical
  let A':=A.time.A (l-t.val)
  let K':Fin p₀→Set ℂ:=fun i=>A'.H ''K_b i
  let H':=B.B (l-t.val)
  have hK:∀i,K_b i⊆G.K (l-t.val):=fun j=>(M.marked.coarseSub j).trans (G.nested_caps (Nat.zero_le _))
  let L:PhysicalHoles A'.D K':=
    ⟨M.pPos,A'.Dopen,fun i=>(M.marked.coarse.compact i).image A'.H.continuous,
      fun i=>((image_mono (hK i)).trans A'.HC.le).trans A'.CD,
      fun i j hne=>Set.disjoint_image_of_injective A'.H.injective (M.marked.coarse.disjoint hne)⟩
  have hConn(i:Fin p₀):IsPreconnected (K' i):=(M.marked.coarse.conn i).image _ A'.H.continuous.continuousOn
  have hFull(i:Fin p₀):IsPreconnected (K' i)ᶜ:=by
    rw [←Set.image_compl_eq A'.H.bijective]
    exact (M.marked.coarse.full i).image _ A'.H.continuous.continuousOn
  have hNon(i:Fin p₀):(K' i).Nontrivial:=(M.marked.coarse.nontrivial i).image A'.H.injective
  obtain ⟨m',a',D',hm',hCard,hNe,hComplete,hInc,hErr,_⟩:=
    actual_complete_fixed_diagram L H' A'.Dbounded A'.Dsimply hConn hFull hNon
  let J:=Finset.univ.filter fun j:Fin m'=>0<D'.X j
  have hJ:J.card≤3*p₀:=by
    have he:J.card=Fintype.card {i:Fin m'//0<D'.X i}:=(Fintype.card_subtype (fun i:Fin m' => 0<D'.X i)).symm
    omega
  have hTrim(j:Fin m'):D'.X j≤(a' j).ell:=by
    rw [D'.width_eq, ←(D'.R j).wid]
    exact max_le (div_nonneg ENNReal.toReal_nonneg (H'.S.pos _).le)
      (actual_canonical_weight_le_ideal H'.S (a' j) (D'.R j))
  have hDef(e:Fin p₀):1/H'.h (some e)-∑k∈J,incid a' k (some e)*(a' k).ell≤53*p₀:=by
    have hZero:∀j∉J,D'.X j=0:=by
      intro j hj
      exact le_antisymm (le_of_not_gt (fun hp=>hj (Finset.mem_filter.2 ⟨Finset.mem_univ _,hp⟩))) (D'.rect.nonneg j)
    have he:∑k:Fin m',incid a' k (some e)*D'.X k=∑k∈J,incid a' k (some e)*D'.X k:=by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      rw [hZero j hj,mul_zero]
    have hSum:(∑k∈J,incid a' k (some e)*D'.X k)≤∑k∈J,incid a' k (some e)*(a' k).ell:=
      Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hTrim j) (incid_nonneg _ _ _)
    have hE:1/H'.h (some e)-∑k:Fin m',incid a' k (some e)*D'.X k≤53*p₀:=
      (Finset.single_le_sum (f:=fun a=>1/H'.h a-∑k:Fin m',incid a' k a*D'.X k)
        (fun a _=>sub_nonneg.mpr (hInc a)) (Finset.mem_univ (some e))).trans hErr
    rw [he] at hE
    linarith
  have hb:0<b:=by have h:2≤b:=(T'.bound (i+1)).1.trans (T'.bound (i+1)).2;omega
  exact actual_AL_all_time_light_mass A M (R t) H' (optionMarkNum Z.num) (optionMarkList (B.r (l-t.val)))
    D Q₂.Lift hb (option_marks_strict (B.lt _)) (option_marks_turn (B.per _))
    (fun e=>(B.height _ e).trans (hHeight e)) a' J hNe hJ hDef

/-- Actual all-time mask on fixed normalized lag. Later
analytic tests may use any subset of the retained labels,
but the all-time class bad family is exactly that of Q₂. -/
theorem actual_AL_coherent_all_time_light_real {δ:ℝ}(Par:Parameters d b δ)
    (hLag:i+1=Par.lag)(hDepth:l=Par.S*p₀)(hHeight:∀e:Fin p₀,h₀ (some e)≤1):
    (lm D.X).real (⋃t:Fin (l+1),Light t)≤additiveLight Par:=by
  have hp:p₀≤b^Par.lag:=by rw[←hLag];exact (actual_bounded_lag_period b T'.relative T'.bound (i+1)).2
  exact actual_all_time_light_real_budget d b Par.S Par.lag (by omega) hp hDepth.le Light
    (actual_AL_coherent_all_time_light_budget A M P Z B D Q₂ R hHeight)

end GeneralMultibrot.ActualALMeasuredSelection
