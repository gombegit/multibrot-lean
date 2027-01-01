/- Actual common complete horizontal Good from true escape/light/cusp. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualALCoherentAllTimeLightBudget
public import GeneralMultibrot.ActualALCoherentLeafCompletion
public import GeneralMultibrot.CanonicalActualCuspFreeLeaves
public import GeneralMultibrot.ActualALCompleteFixedDiagram
public import GeneralMultibrot.ActualALAllTimeLightMass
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
open GeneralMultibrot.ActualALIncompletePrefix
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


local notation "Escape" => horizontalBad B_l B₀ (A.time.incAt 0 l (Nat.zero_le _)) K_b
  (fun k=>CanonicalIdeal.Arc.e (a k)) (fun k=>CanonicalIdeal.Arc.f (a k)) Q₂
local notation "LightAll" => ⋃t:Fin (l+1),Light t
local notation "Gmeasure" => lm D.X
local notation "Y₀" => physicalDomain (GeneralMultibrot.ActualFilledEndData.FilledEnd.D B₀) (fun k=>GeneralMultibrot.ActualFilledEndData.FilledEnd.H B₀ ''K_b k)

/-- Almost every retained horizontal original label has a TRUE
complete source path in the deepest filled domain, and a
complete target path on the literal D.q vertical. Both actual
endpoints and all interior times avoid the true finite
projected cusp set. The outer end is NOT treated as a compact
inner hole: completion uses only the horizontal labels here. -/
theorem actual_AL_ae_complete_horizontal_time_leaf:
    ∀ᵐ ell ∂Gmeasure,
      ell∈horizontalLeaves a D→ell∉Escape→ell∉LightAll→
        Nonempty (CompleteTimeGoodLeaf A M P Z B D Q₂.Lift R ell):=by
  classical
  have hTarget:=D.actual_ae_leaf_landing ((A.time.A 0).Dbounded.subset sdiff_subset)
  have hSource:∀ᵐ ell ∂Gmeasure,
      (∀u∈Ipar,linePt ell.2 u∈(Q₂.Lift ell.1).Good)→
      ∃p r:ℂ,Tendsto (fun t:ℝ=>(Q₂.Lift ell.1).endpoint (linePt ell.2 t)) (𝓝[>] 0) (𝓝 p)∧
        Tendsto (fun t:ℝ=>(Q₂.Lift ell.1).endpoint (linePt ell.2 t)) (𝓝[<] 1) (𝓝 r):=by
    rw[lm,ae_finsetSum_measure_iff]
    intro i _
    rw[(measurableEmbedding_prodMk_left i).ae_map_iff]
    exact (Q₂.Lift i).actual_ae_complete_source_limits (A.time.A l).Dbounded (D.rect.inj i)
  let Cusp:=deepTimeCuspProjection A M P l
  have hCusp:Cusp.Finite:=deepTimeCuspProjection_finite A M P l
  let N₀:Set (Fin m×ℝ):=⋃p:Cusp,D.actualInteriorPointLeaves p
  let N₁:Set (Fin m×ℝ):=⋃p:(Cusp\Y₀:Set ℂ),D.actualEndpointPointLeaves p
  letI:Finite Cusp:=hCusp
  letI:Finite (Cusp\Y₀:Set ℂ):=hCusp.subset diff_subset
  have hN₀:Gmeasure N₀=0:=measure_iUnion_null fun p=>D.actual_interior_point_null p
  have hN₁:Gmeasure N₁=0:=measure_iUnion_null fun p=>D.actual_endpoint_point_null p.2.2
  have hE₀:∀ᵐ ell ∂Gmeasure,ell∉N₀:=by rw [ae_iff];simpa using hN₀
  have hE₁:∀ᵐ ell ∂Gmeasure,ell∉N₁:=by rw [ae_iff];simpa using hN₁
  filter_upwards [hTarget,hSource,hE₀,hE₁] with ell hTL hSL hN0 hN1
  intro hh hBad hLight
  have hHor:horizontal (fun k=>(a k).e) (fun k=>(a k).f) ell.1:=by
    have he:(a ell.1).e≠none:=hh.1.1
    have hf:(a ell.1).f≠none:=hh.1.2
    unfold horizontal
    exact ⟨Option.isSome_iff_ne_none.2 he,Option.isSome_iff_ne_none.2 hf⟩
  let k₀:=nearPhase (fun k=>(a k).e) ell.1
  let k₁:=farPhase (fun k=>(a k).f) ell.1
  have he:(a ell.1).e=some k₀:=actual_near_phase _ _ _ hHor
  have hf:(a ell.1).f=some k₁:=actual_far_phase _ _ _ hHor
  have hSel:ell.2∈(Q₂.Lift ell.1).terminalSelector ((A.time.A l).H ''K_b k₁):=by
    by_contra hn
    exact hBad ⟨hHor,hh.2,hn⟩
  obtain ⟨p,r,hp,hr⟩:=hSL hSel.1
  obtain ⟨hLv,q,s,hq,hs⟩:=hTL
  let u:ℝ→ℂ:=fun t=>D.q ell.1 (linePt ell.2 t)
  have hEnd0:Tendsto u (𝓝[>] (0:ℝ)) (𝓝ˢ ((A.time.A 0).H ''K_b k₀)):=by
    intro O hO
    have hh:=D.start ell.1 ell.2 hLv O (by rw[he];exact hO)
    exact hh
  have hEnd1:Tendsto u (𝓝[<] (1:ℝ)) (𝓝ˢ ((A.time.A 0).H ''K_b k₁)):=by
    intro O hO
    have hh:=D.finish ell.1 ell.2 hLv O (by rw[hf];exact hO)
    exact hh
  have hqK:q∈(A.time.A 0).H ''K_b k₀:=actual_compact_end_limit_mem ((M.marked.coarse.compact k₀).image (A.time.A 0).H.continuous) hq hEnd0
  have hsK:s∈(A.time.A 0).H ''K_b k₁:=actual_compact_end_limit_mem ((M.marked.coarse.compact k₁).image (A.time.A 0).H.continuous) hs hEnd1
  have huc:ContinuousOn u Ipar:=(D.rect.hol ell.1).continuousOn.comp
    (linePt_continuous ell.2).continuousOn (fun y hy=>CanonicalIdeal.bx_pt hLv hy)
  let β:=Path.ofContinuousOnIoo one_pos huc hq hs
  have hβ:∀t∈Ioo (0:I) 1,β t=D.q ell.1 (linePt ell.2 (t:ℝ)):=by
    intro t ht
    simpa[β,u,AffineMap.lineMap_apply_ring] using
      Path.ofContinuousOnIoo_apply_of_mem_Ioo (show (0:ℝ)<1 from one_pos) huc hq hs ht
  have hqOff:q∉Y₀:=fun hh=>hh.2 (mem_iUnion.2 ⟨k₀,hqK⟩)
  have hsOff:s∉Y₀:=fun hh=>hh.2 (mem_iUnion.2 ⟨k₁,hsK⟩)
  have hβNo:∀t:I,β t∉Cusp:=by
    intro t ht
    by_cases h0:t=0
    · subst t
      have hqC:q∈Cusp:=β.source ▸ ht
      exact hN1 (mem_iUnion.2 ⟨⟨q,hqC,hqOff⟩,hLv,q,s,β,Or.inl rfl,by simpa[linePt] using hβ⟩)
    by_cases h1:t=1
    · subst t
      have hsC:s∈Cusp:=β.target ▸ ht
      exact hN1 (mem_iUnion.2 ⟨⟨s,hsC,hsOff⟩,hLv,q,s,β,Or.inr rfl,by simpa[linePt] using hβ⟩)
    have htI:t∈Ioo (0:I) 1:=⟨lt_of_le_of_ne t.2.1 (Ne.symm h0),lt_of_le_of_ne t.2.2 h1⟩
    exact hN0 (mem_iUnion.2 ⟨⟨β t,ht⟩,hLv,(t:ℝ),htI,by simpa[linePt] using (hβ t htI).symm⟩)
  have hRoof:r∈(A.time.A l).H ''K_b k₁:=((Q₂.Lift ell.1).actual_terminalSelector_iff
    ((M.marked.coarse.compact k₁).image (A.time.A l).H.continuous).isClosed
    ((M.marked.coarse.nontrivial k₁).nonempty.image _) hSel.1 hr).1 hSel
  have hrD:r∈(A.time.A l).D:=(((image_mono ((M.marked.coarseSub k₁).trans (G.nested_caps (Nat.zero_le _)))).trans (A.time.A l).HC.le).trans (A.time.A l).CD) hRoof
  have hStart:Tendsto (fun t:ℝ=>(Q₂.Lift ell.1).endpoint (linePt ell.2 t)) (𝓝[>] (0:ℝ)) (𝓝ˢ ((A.time.A l).H ''K_b k₀)):=
    fun O hO=>(Q₂.start ell.1 hHor ell.2 hLv O hO).mono (fun _ h=>h.2)
  obtain ⟨γ,hγ,hpK,hrK,hγLit,hProj⟩:=actual_AL_complete_marked_leaf B_l B₀ (A.time.incAt 0 l (Nat.zero_le _))
    (Q₂.Lift ell.1) (M.marked.coarseSub k₀) (M.marked.coarseSub k₁) (M.marked.coarse.compact k₀)
    hp hr hStart hrD hSel.1 β.toContinuousMap (by change β 0∈_; rw [β.source]; exact hqK) (by change β 1∈_; rw [β.target]; exact hsK) hβ
  exact ⟨⟨hLv,γ.toContinuousMap,hγ,hSel.1,hγLit,β.toContinuousMap,(fun t=>(hProj t).symm),hβNo,
    fun t h=>hLight (mem_iUnion.2 ⟨t,h⟩)⟩⟩

/-- Same actual complete Good family with null exceptions removed.
The measure deficit is paid by the ACTUAL horizontal escaping
and all-time light masks. No arbitrary measurable replacement
or independent selection of physical paths is used. -/
theorem actual_AL_common_good_family {K δ:ℝ}(hK:0<K)(Par:Parameters d b δ)
    (hLag:i+1=Par.lag)(hDepth:l=Par.S*p₀)(hHeight:∀e:Fin p₀,h₀ (some e)≤1)
    (hEsc:(lm D.X).real Escape≤Par.ε*(p₀:ℝ)*K)
    (hLight:additiveLight Par≤Par.ε*K):
    ∃Good:Set (Fin m×ℝ),
      (∀ell∈Good,horizontal (fun k=>(a k).e) (fun k=>(a k).f) ell.1)∧
      Good⊆Lv D.X∧
      (∀ell:Good,Nonempty (CompleteTimeGoodLeaf A M P Z B D Q₂.Lift R ell.val))∧
      (lm D.X).real (horizontalLeaves a D)-(lm D.X).real Good≤2*Par.ε*(p₀:ℝ)*K:=by
  classical
  let Null:={ell:Fin m×ℝ|¬(ell∈horizontalLeaves a D→ell∉Escape→ell∉LightAll→
        Nonempty (CompleteTimeGoodLeaf A M P Z B D Q₂.Lift R ell))}
  have hNull:Gmeasure Null=0:=ae_iff.1 (actual_AL_ae_complete_horizontal_time_leaf A M P Z B D Q₂ R)
  let Good:=horizontalLeaves a D\(Escape∪LightAll∪Null)
  have hBound:(lm D.X).real LightAll≤Par.ε*K:=
    (actual_AL_coherent_all_time_light_real A M P Z B D Q₂ R Par hLag hDepth hHeight).trans hLight
  have hp':1≤(p₀:ℝ):=by exact_mod_cast (show 1≤p₀ from (by decide:1≤2).trans M.pPos)
  have hL:(lm D.X).real LightAll≤Par.ε*(p₀:ℝ)*K:=by
    have h:=mul_le_mul_of_nonneg_right hp' (mul_nonneg Par.εpos.le hK.le)
    nlinarith only[hBound,h]
  have hCov:horizontalLeaves a D⊆Good∪(Escape∪LightAll∪Null):=by
    intro ell he
    by_cases hz:ell∈Escape∪LightAll∪Null
    · exact Or.inr hz
    · exact Or.inl ⟨he,hz⟩
  have hG:(lm D.X).real (horizontalLeaves a D)≤(lm D.X).real Good+(lm D.X).real (Escape∪LightAll∪Null):=
    Flow.actual_real_mass_cover (μ:=Gmeasure) hCov
  have hN:(lm D.X).real Null=0:=by rw[measureReal_def,hNull,ENNReal.toReal_zero]
  have hEL:(lm D.X).real (Escape∪LightAll)≤(lm D.X).real Escape+(lm D.X).real LightAll:=
    Flow.actual_real_mass_cover (μ:=Gmeasure) subset_rfl
  have hELN:(lm D.X).real (Escape∪LightAll∪Null)≤(lm D.X).real (Escape∪LightAll)+(lm D.X).real Null:=
    Flow.actual_real_mass_cover (μ:=Gmeasure) subset_rfl
  refine ⟨Good,?_,fun _ h=>h.1.2,?_,by linarith only[hG,hN,hEL,hELN,hEsc,hL]⟩
  · intro ell he
    exact ⟨Option.isSome_iff_ne_none.2 he.1.1.1,Option.isSome_iff_ne_none.2 he.1.1.2⟩
  · intro ell
    have hNo:ell.val∉Null:=fun h=>ell.property.2 (Or.inr h)
    exact of_not_not hNo ell.property.1 (fun h=>ell.property.2 (Or.inl (Or.inl h))) (fun h=>ell.property.2 (Or.inl (Or.inr h)))

end GeneralMultibrot.ActualALMeasuredSelection
