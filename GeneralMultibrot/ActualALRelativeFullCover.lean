/- Recovery source: the actual lower Base and the same measured upper frame construct the physical Cover used for the degree-independent walk-loss estimate. Revalidation pending. -/
module
public import GeneralMultibrot.ActualALRelativeFullBase
public import GeneralMultibrot.ActualALRelativeCrossing
public import GeneralMultibrot.ActualALRelativeUpperMetric
public import GeneralMultibrot.RouteTraceCount
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical ENNReal Finset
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
namespace GeneralMultibrot.ActualALRelativeFullCover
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
local notation "cuts₀"=>cuts A M s U B w₀ L Ar arc Z
local notation "Xₜ"=>sourceThin A M s U B w₀ L Ar arc Z
local notation "Vₜ"=>sourceOuter A M s U B w₀ L Ar arc Z
local notation "Kₜ"=>sourceHoles A M s U B w₀ L Ar arc Z
local notation "q₀"=>lowerQ A M s U B w₀ L Ar arc Z
local notation "Q"=>Z.trim.collars
local notation "v₀"=>targetPush A M s U B w₀ L Ar arc Z
local notation "J₀"=>sourceInclude A M s U B w₀ L Ar arc Z

attribute [local instance] GeneralMultibrot.ActualALRelativeFrameEnvironment.targetLPC
variable {n:ℕ}(u:Fin (n+1)≃Sheet w₀)
local notation "π"=>GeneralMultibrot.PrimitiveActualGaloisFactor.projection u
local notation "Yₜ"=>trimmed H L cuts₀
local notation "S₁"=>upper u Yₜ
local notation "Hs"=>Z.trim.bundle.S
local notation "Exs"=>Z.trim.bundle.Ex
local notation "F₀"=>Z.thin.F
variable (Ls:LowSystem Z.trim.bundle.S)
variable (Lt:TinySystem A M s U B w₀ L Ar arc Z)
local notation "E₁"=>upperEnds A M s U B w₀ L Ar arc Z u Lt
local notation "f₁"=>upperF A M s U B w₀ L Ar arc Z u
local notation "q₁"=>upperQ A M s U B w₀ L Ar arc Z u
local notation "hF"=>actual_upper_f_cover A M s U B w₀ L Ar arc Z u
local notation "Down"=>downIndex Q u F₀
local notation "hStart"=>fun (β:Rep E₁)=>actual_upper_full_low A M s U B w₀ L Ar arc Z u Ls Lt β.path β.proper (some β.src) β.start
local notation "hFinish"=>fun (β:Rep E₁)=>actual_upper_full_high A M s U B w₀ L Ar arc Z u Ls Lt β.path β.proper β.tgt β.finish

variable {m:ℕ}{X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}
variable {ι:ℂ→ℂ}
variable (Lift:∀i,MarkedInitialLift (X i) (q i) ι (A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).D)
variable {Bad:Set (Fin m×ℝ)}
variable (C₁:EscapeContactData A M s U B w₀ L Ar arc Z Ls Lift (Bad:=Bad))
local notation "S₀"=>C₁.S₀
local notation "fd"=>facDegree B.D w₀ u
local notation "Uleaf"=>S₀×Fin fd
local instance frameMeas:MeasurableSpace (Regular u):=borel _
local instance frameBorel:BorelSpace (Regular u):=⟨rfl⟩
variable (F:MeasuredFrame A M s U B w₀ L Ar arc Z Ls Lift C₁ u)
local notation "W₀"=>C₁.W.W
local notation "C"=>C₁.C

local instance islandFinite:Finite (Isl Q π):=actual_island_finite Q π (projection_cover B.D.cover u)
  (actual_frame_projection_finite B.D w₀ u)
local instance optionIslandMeasurable : MeasurableSpace (Option (Isl Q π)) := ⊤
local instance optionIslandSingleton : MeasurableSingletonClass (Option (Isl Q π)) :=
  ⟨fun _ => trivial⟩
local notation "AA"=>arch Q π (projection_cover B.D.cover u)
local notation "As"=>Z.trim.bundle.arch
local notation "endR"=>endAt As C
local notation "Prim"=>range (primaryIndex A M s U B w₀ L Ar arc Z)

local notation "W"=>upperW A M s U B w₀ L Ar arc Z u
local notation "AT"=>trimmedArch A M s U B w₀ L Ar arc Z u
local notation "Z₁"=>routeSystem Lt F
local notation "Rim₁"=>actualRim A M s U B w₀ L Ar arc Z u
local notation "Mon"=>GeneralMultibrot.ActualMonodromyQA.monodromyGroup B.D.cover w₀
local notation "Dk"=>deck B.D.cover u
local notation "Tdk"=>deckThin A M s U B w₀ L Ar arc Z u
local notation "Idk"=>deckIsl A M s U B w₀ L Ar arc Z u
local instance act:MulAction Mon (USeg E₁):=segAction A M s U B w₀ L Ar arc Z u Lt


open GeneralMultibrot.ActualALRelativeFullBase GeneralMultibrot.ActualALRelativeUpperMetric
open GeneralMultibrot.ActualALRelativeCrossing GeneralMultibrot.ActualALSewnLiteralBase
open GeneralMultibrot.PrimitiveWalkLossFull GeneralMultibrot.ActualMonodromyQA
open GeneralMultibrot.ActualALEscapingPartialFlow
open GeneralMultibrot.ActualALRetainedBorelRegistry
open GeneralMultibrot.ActualALIndexedPartialLift
open GeneralMultibrot.ActualALRelativeLowerMeasured
local notation "μ"=>Measure.comap (Subtype.val:S₀→Fin m×ℝ) (GeneralMultibrot.FoliatedRectangleFlow.lm X)
local instance actualFiniteMeasure:IsFiniteMeasure μ:=(actual_escaping_flow_measure (X:=X) C₁.measurable).1
variable (hneq:∀α β,α≠β→¬(arc α).Eqv (arc β))
variable (hB0:∀α,(arc α).e=some (phase (Ar.asrc α)))
variable (hB1:∀α,(arc α).f=some (phase (Ar.atgt α)))
local notation "Pr"=>proj Hs Ls H L q₀
  (And.right (actual_lower_q_cover A M s U B w₀ L Ar arc Z)) arc hneq B.targetHoles.openDomain
variable (F₀':LowerFlow A M s U B w₀ L Ar arc Z Ls Lift C₁)
variable (hCount:∀k:Fin U.P.m,∀α:Ar.Arc,
  Ar.asrc α=ov B.D w₀ (Z.thin.thin.M) ((Z.thin.F) k)→
  {v:Seg (Z.trim.bundle.S) Ls | src (Z.trim.bundle.S) Ls v=k∧(proj (Z.trim.bundle.S) Ls (M.marked.B.S.S) L (lowerQ A M s U B w₀ L Ar arc Z)
    (actual_lower_q_cover A M s U B w₀ L Ar arc Z).2 arc hneq B.targetHoles.openDomain) v=some α}.encard≤deg B.D w₀ (Z.thin.thin.M) ((Z.thin.F) k))
variable {Dmax:ℕ}(hD:d^s≤Dmax)
local notation "GG"=>lowerGeometry A M s U B w₀ L Ar arc Z Ls hneq hB0 hB1 Lift C₁ F₀' hCount
local notation "BB"=>lowerBase A M s U B w₀ L Ar arc Z Ls hneq hB0 hB1 Lift C₁ F₀' hCount hD
local notation "sd"=>lowerClass A M s U B w₀ L Ar arc Z u Ls Lt
local notation "dn"=>down Q u
local notation "hSrc"=>actual_lowerClass_src A M s U B w₀ L Ar arc Z u Ls Lt
local notation "hTgt"=>actual_lowerClass_tgt A M s U B w₀ L Ar arc Z u Ls Lt
local notation "hGrp"=>actual_base_local_group B.D w₀ M₀ Ar hD GG
local notation "hLong"=>actual_lower_base_long_meas A M s U B w₀ L Ar arc Z Ls hneq hB0 hB1 Lift C₁ F₀' hCount hD
local instance IslAction:MulAction Mon (Isl Q π):=islandAction Q u

theorem actual_lower_visit_down(ℓ:Uleaf)(k:ℕ)(hk:k≤(W₀ ℓ.1).n):
    (visit Lt F ℓ k).map dn=(BB).dvis ℓ.1 k:=by
  cases k with
  | zero=>
    change some (dn (uSrc E₁ (useg Lt F ℓ 0)))=some (F₀ (src Hs Ls (seg C₁.W ℓ.1 0)))
    rw[←hSrc,actual_useg_down Lt F ℓ 0 (W₀ ℓ.1).pos]
  | succ k=>
    change (uTgt E₁ (useg Lt F ℓ k)).map dn=(tgt Hs Ls (seg C₁.W ℓ.1 k)).map F₀
    rw[←hTgt,actual_useg_down Lt F ℓ k (by omega)]

theorem actual_lower_met_le(ℓ:Uleaf)(k:ℕ)(hk:k≤(W₀ ℓ.1).n):
    #(met ((BB).dvis ℓ.1) k)≤#(met (visit Lt F ℓ) k):=by
  refine Finset.card_le_card_of_surjOn dn ?_
  intro Y hY
  obtain ⟨n,hn,hV⟩:=mem_met.1 hY
  rw[←actual_lower_visit_down A M s U B w₀ L Ar arc Z u Ls Lt Lift C₁ F hneq hB0 hB1 F₀' hCount hD ℓ n (hn.trans hk)] at hV
  obtain ⟨I,hI,hY⟩:=Option.map_eq_some_iff.mp hV
  exact ⟨I,mem_met.2 ⟨n,hn,hI⟩,hY⟩

theorem actual_lower_long_hits(k:ℕ)(f:ℕ→ℝ)(ℓ:Uleaf)(hℓ:ℓ.1∈(BB).Long k f):(routeSystem Lt F).Hits ℓ k:=by
  obtain ⟨n,hn,hQ⟩:=hℓ.2
  exact ⟨n,hn,hQ.trans (actual_lower_met_le A M s U B w₀ L Ar arc Z u Ls Lt Lift C₁ F hneq hB0 hB1 F₀' hCount hD ℓ n hn)⟩

local notation "hHits"=>actual_lower_long_hits A M s U B w₀ L Ar arc Z u Ls Lt Lift C₁ F hneq hB0 hB1 F₀' hCount hD
local notation "μu"=>(Measure.prod μ (Measure.count:Measure (Fin fd)))
local notation "allV"=>fun k f=>(Prod.fst : Uleaf → S₀) ⁻¹' (PrimitiveWalkLossFull.Base.Long BB k f)
local notation "hV"=>fun k f=>MeasurableSet.preimage (hLong k f) measurable_fst

theorem actual_relative_label_bundle(k:ℕ)(f:ℕ→ℝ)(J:Option (Isl Q π))
    (h:Fin k→Option (Isl Q π))(c c':Fin k→Set Uleaf):
    MeasurableSet {ℓ:Uleaf|ℓ.1∈(BB).Long k f∧visit Lt F ℓ 0=J∧
      ∀j:Fin k,visit Lt F ℓ (hit (visit Lt F ℓ) (j+1))=h j∧
      (routeSystem Lt F).pcls Rim₁ (j+1) ℓ=c j∧(routeSystem Lt F).lcls Rim₁ (j+1) ℓ=c' j}:=by
  cases k with
  | zero=>
    simp only [IsEmpty.forall_iff, and_true]
    exact (hV 0 f).inter ((actual_upper_visit_meas Lt F 0) (measurableSet_singleton J))
  | succ k=>
    exact actual_upper_route_meas_labels Lt F (allV (k+1) f) (hV _ _) _ (by omega)
      (fun ℓ hℓ=>hHits (k+1) f ℓ hℓ) J h c c'

theorem actual_relative_terminal_bundle(k:ℕ)(f:ℕ→ℝ)(r:ℕ)(hr:1≤r)(hrk:r≤k):
    MeasurableSet {z:Uleaf×ℝ|z.1.1∈(BB).Long k f∧
      z.2∈(BB).piece z.1.1 (hit (visit Lt F z.1) r-1)}:=by
  have he:{z:Uleaf×ℝ|z.1.1∈(BB).Long k f∧z.2∈(BB).piece z.1.1 (hit (visit Lt F z.1) r-1)}=
    {z:Uleaf×ℝ|z.1.1∈(BB).Long k f∧hasHit Lt F r z.1∧z.2∈piece C₁.W z.1.1 (hit (visit Lt F z.1) r-1)}:=by
    ext z
    exact ⟨fun hz=>⟨hz.1,(hHits k f z.1 hz.1).mono hrk,hz.2⟩,fun hz=>⟨hz.1,hz.2.2⟩⟩
  rw[he]
  exact actual_upper_terminal_bundle_meas Lt F ((BB).Long k f) (hLong k f) r

theorem actual_relative_trace_bounds(k:ℕ)(f:ℕ→ℝ)(J:Isl Q π)(h:Fin k→Option (Isl Q π))
    (P:Finset Uleaf)(V:Finset (Isl Q π))(E:Finset (USeg E₁))(D:ℕ)
    (hD':∀I∈V,Nat.card ((BB).H ((BB).ov (dn I)))≤D)
    (hP:∀ℓ∈P,ℓ.1∈(BB).Long k f∧visit Lt F ℓ 0=some J∧
      (∀j:Fin k,visit Lt F ℓ (hit (visit Lt F ℓ) (j+1))=h j)∧
      met (visit Lt F ℓ) (hit (visit Lt F ℓ) k)⊆V∧
      ∀n<hit (visit Lt F ℓ) k,useg Lt F ℓ n∈E)
    (r:ℕ)(hr:1≤r)(hrk:r≤k):
    #(P.image ((routeSystem Lt F).pcls Rim₁ r))≤actualTraceClassBound D s #V #E∧
    #(P.image ((routeSystem Lt F).lcls Rim₁ r))≤actualTraceClassBound D s #V #E:=by
  apply trace_count_checked (routePas Lt F) (physicalPlaneCov A M s U B w₀ u) J h P V E D s
  · intro I
    exact circle_finite Q π (projection_cover B.D.cover u) (actual_frame_projection_finite B.D w₀ u) I
  · intro I hI
    have he:=hD' I hI
    change Nat.card ((BB).H (ov B.D w₀ M₀ (dn I))) ≤ D at he
    rw [down_over, lowerBase, hGrp] at he
    exact (actual_upper_ring_rank A M s U B w₀ L Ar arc Z u I).1.trans he
  · intro I hI
    have he:=hD' I hI
    change Nat.card ((BB).H (ov B.D w₀ M₀ (dn I))) ≤ D at he
    rw [down_over, lowerBase, hGrp] at he
    exact Gen.mono (actual_upper_ring_rank A M s U B w₀ L Ar arc Z u I).2
      ((Nat.mul_le_mul_right s he).trans (Nat.le_add_right _ _))
  · intro ℓ hℓ
    exact ⟨hHits k f ℓ (hP ℓ hℓ).1,fun I=>actual_start_not_open Lt F ℓ I,(hP ℓ hℓ).2⟩
  · exact hr
  · exact hrk

variable (hWt:∀α:Ar.Arc,Ar.X α=(arc α).wid-2)
variable (hCut:∀α:Ar.Arc,Z.cutUpper≤η Ar arc α*(M.marked.B.S).h (arc α).e∧
    Z.cutUpper≤η Ar arc α*(M.marked.B.S).h (arc α).f)
variable (Rec₀:∀α,Rec (arc α))
variable (hn:n+1=d^(s*(towerPeriod 1 T'.relative (level+1))))
include hWt hCut Rec₀ hn in
def actual_relative_cover:Cover BB (fun D v e=>actualTraceClassBound D s v e) where
  x₀:=u 0
  e:=fd
  e_eq:=actual_factor_card_product B.D w₀ u
  Isl:=Isl Q π
  isl:=isl Q u
  isl_eq:=fun i g g'=>by
    erw [hGrp i]
    exact isl_eq Q u i g g'
  isl_surj:=isl_surj Q u
  actIsl:=islandAction Q u
  smul_isl:=fun σ i g=>actual_smul_isl Q u i σ g
  down:=dn
  down_isl:=down_isl Q u
  USeg:=USeg E₁
  actUSeg:=segAction A M s U B w₀ L Ar arc Z u Lt
  rev:=reverseClass E₁
  smul_rev:=actual_smul_reverse A M s U B w₀ L Ar arc Z u Lt
  uSrc:=uSrc E₁
  uTgt:=uTgt E₁
  sdown:=sd
  uSrc_down:=fun v=>(hSrc v).symm
  uTgt_down:=fun v=>(hTgt v).symm
  lift_card_up:=fun I α=>by
    change {v:USeg E₁|uSrc E₁ v=I∧Pr (sd v)=some α}.encard≤Nat.card ((BB).H (ov B.D w₀ M₀ (dn I)))
    rw [down_over]
    erw [hGrp I.1]
    exact actual_relative_upper_class_budget A M s U B w₀ L Ar arc Z u Ls Lt hneq hB0 hB1 I α
  useg:=useg Lt F
  useg_down:=actual_useg_down Lt F
  uchain:=actual_upper_chain Lt F
  borelLeaf:=by
    exact C₁.measurable.standardBorel
  Sg:=Regular u
  mSg:=borel _
  csSg:=inferInstance
  actSg:=actualDeckAction B.D.cover u
  smul_meas:=fun σ=>(Dk σ).continuous.measurable
  AS:=F.AS
  Us:=ℂ
  mUs:=inferInstance
  AU:=volume
  G:=physicalProjection w₀ u
  G_meas:=(continuous_subtype_val.comp (projection_cover B.D.cover u).continuous).measurable
  G_smul:=fun σ z=>congrArg Subtype.val (deck_projection B.D.cover u σ z)
  G_trans:=by
    intro z z' he
    letI:∀x:target U.R,Finite ((proj U.R)⁻¹'{x}):=fun x=>(B.D.fiberFinite x).to_subtype
    exact actual_deck_transitive B.D.cover u (fun x=>(B.D.fiberCard x).trans hn.symm) z z' (Subtype.ext he)
  area_eq:=F.areaEq
  uflow:=F.flow
  udom:=F.dom
  piece_udom:=by
    intro ℓ n hn y hy
    change y∈piece C₁.W ℓ.1 n at hy
    change n < (W₀ ℓ.1).n at hn
    simp only [piece,dif_pos hn] at hy
    exact F.window ℓ (actual_retained_cut_window C₁ ℓ ⟨n,hn⟩ (Ioo_subset_Icc_self hy))
  uinj:=F.inj
  utest:=actual_relative_upper_selected_metric A M s U B w₀ L Ar arc Z hWt hCut Ls hneq Lift C₁ u F Rec₀
  grad:=F.grad
  grad_meas:=F.grad_meas
  grad_energy:=fun F' hF'=>by simpa using! F.grad_energy F' hF'
  coarea:=by
    intro L₁ L₂ hL₁ hL₂ σ
    have hc:=F.coarea L₁ L₂ hL₁ hL₂ (Dk σ) (fun z=>congrArg Subtype.val (deck_projection B.D.cover u σ z))
    have he:∀z,(Dk σ).symm z=Dk σ⁻¹ z:=by
      intro z
      apply (Dk σ).injective
      rw [Homeomorph.apply_symm_apply]
      exact (deck_one B.D.cover u z).symm.trans
        ((congrArg (fun τ : Mon => Dk τ z) (mul_inv_cancel σ).symm).trans
          (deck_mul B.D.cover u σ σ⁻¹ z))
    simpa only[he] using! hc
  Cls:=Set Uleaf
  pcls:=(routeSystem Lt F).pcls Rim₁
  lcls:=(routeSystem Lt F).lcls Rim₁
  coord:=(routeSystem Lt F).coord Rim₁
  coord_meas:=actual_coord_meas Lt F
  coord_inj:=by
    intro k f ℓ ℓ' hℓ hℓ' hk h0 hp he
    exact RouteOrder.Sys.coord_inj (Z:=Z₁) (B:=Rim₁) ((hHits k f ℓ hℓ).mono hk)
      ((hHits k f ℓ' hℓ').mono hk) hp he
  meas_label:=actual_relative_label_bundle A M s U B w₀ L Ar arc Z u Ls Lt Lift C₁ F hneq hB0 hB1 F₀' hCount hD
  meas_term:=actual_relative_terminal_bundle A M s U B w₀ L Ar arc Z u Ls Lt Lift C₁ F hneq hB0 hB1 F₀' hCount hD
  topo:=actual_relative_trace_bounds A M s U B w₀ L Ar arc Z u Ls Lt Lift C₁ F hneq hB0 hB1 F₀' hCount hD
  crossing:=by
    intro m f k σ g a₁ a₂ g' a₁' a₂' hk hkm hL hDistinct hC hC' h1 h2 h1' h2' hDis hMeet
    have hA(j:ℕ)(hj:1≤j)(hjk:j≤k):(routeSystem Lt F).pcls Rim₁ j a₁=(routeSystem Lt F).pcls Rim₁ j g∧
        (routeSystem Lt F).pcls Rim₁ j a₂=(routeSystem Lt F).pcls Rim₁ j g:=
      ⟨((hC a₁ (by simp) g (by simp)).2 j hj (hjk.trans hkm)).2.1,
        ((hC a₂ (by simp) g (by simp)).2 j hj (hjk.trans hkm)).2.1⟩
    have hB(j:ℕ)(hj:1≤j)(hjk:j≤k):(routeSystem Lt F).pcls Rim₁ j a₁'=(routeSystem Lt F).pcls Rim₁ j g'∧
        (routeSystem Lt F).pcls Rim₁ j a₂'=(routeSystem Lt F).pcls Rim₁ j g':=
      ⟨((hC' a₁' (by simp) g' (by simp)).2 j hj (hjk.trans hkm)).2.1,
        ((hC' a₂' (by simp) g' (by simp)).2 j hj (hjk.trans hkm)).2.1⟩
    have hA':(routeSystem Lt F).lcls Rim₁ k a₁=(routeSystem Lt F).lcls Rim₁ k g∧(routeSystem Lt F).lcls Rim₁ k a₂=(routeSystem Lt F).lcls Rim₁ k g:=
      ⟨((hC a₁ (by simp) g (by simp)).2 k hk hkm).2.2,
        ((hC a₂ (by simp) g (by simp)).2 k hk hkm).2.2⟩
    have hB':(routeSystem Lt F).lcls Rim₁ k a₁'=(routeSystem Lt F).lcls Rim₁ k g'∧(routeSystem Lt F).lcls Rim₁ k a₂'=(routeSystem Lt F).lcls Rim₁ k g':=
      ⟨((hC' a₁' (by simp) g' (by simp)).2 k hk hkm).2.2,
        ((hC' a₂' (by simp) g' (by simp)).2 k hk hkm).2.2⟩
    have hd:∀a∈({a₁,a₂}:Set Uleaf),∀b∈({a₁',a₂'}:Set Uleaf),∀y∈(routeSystem Lt F).dom a,∀y'∈(routeSystem Lt F).dom b,
        (routeSystem Lt F).γ a y≠Dk σ ((routeSystem Lt F).γ b y'):=by
      intro a ha b hb y hy y' hy' he
      exact hDis a ha b hb ⟨y,hy,y',hy',he⟩
    have hN : (Z₁).M g k < (W₀ g.1).n := actual_first_hit_before_escape Lt F g k hk ((hHits m f g (hL g (by simp))).mono hkm)
    have hN' : (Z₁).M g' k < (W₀ g'.1).n := actual_first_hit_before_escape Lt F g' k hk ((hHits m f g' (hL g' (by simp))).mono hkm)
    have hG:(routeSystem Lt F).M g k-1<(W₀ (g).1).n:=by omega
    have hG':(routeSystem Lt F).M g' k-1<(W₀ g'.1).n:=by omega
    have hm:∃y∈Ioo ((routeSystem Lt F).c g ((routeSystem Lt F).M g k-1)) ((routeSystem Lt F).d g ((routeSystem Lt F).M g k-1)),
      ∃y'∈Ioo ((routeSystem Lt F).c g' ((routeSystem Lt F).M g' k-1)) ((routeSystem Lt F).d g' ((routeSystem Lt F).M g' k-1)),(routeSystem Lt F).γ g y=Dk σ ((routeSystem Lt F).γ g' y'):=by
      obtain ⟨y,hy,y',hy',he⟩:=hMeet
      refine ⟨y,?_,y',?_,he⟩
      · change y∈piece C₁.W (g).1 ((routeSystem Lt F).M g k-1) at hy
        simp only [piece,dif_pos hG] at hy
        change y∈Ioo (left F g _) (right F g _)
        rwa[actual_left_eq F g _ hG,actual_right_eq F g _ hG]
      · change y'∈piece C₁.W g'.1 ((routeSystem Lt F).M g' k-1) at hy'
        simp only [piece,dif_pos hG'] at hy'
        change y'∈Ioo (left F g' _) (right F g' _)
        rwa[actual_left_eq F g' _ hG',actual_right_eq F g' _ hG']
    exact actual_relative_crossing Lt F σ hk hA hA' hB hB' h1 h2 h1' h2' hd hm
end GeneralMultibrot.ActualALRelativeFullCover
