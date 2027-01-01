/- Recovery reconstruction: checked actual route crossing gives
the same or reversed deck-translated literal upper proper class.
Physical closed Seq is converted by the actual positive ring push. -/
module
public import GeneralMultibrot.ActualALRelativeDeckCount
public import GeneralMultibrot.PrimitiveRouteCrossingBridge
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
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
open GeneralMultibrot.ActualMonodromyQA (monodromyGroup)
namespace GeneralMultibrot.ActualALRelativeCrossing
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
local notation "AA"=>arch Q π (projection_cover B.D.cover u)
local notation "As"=>Z.trim.bundle.arch
local notation "endR"=>endAt As C
local notation "Prim"=>range (primaryIndex A M s U B w₀ L Ar arc Z)

local notation "W"=>upperW A M s U B w₀ L Ar arc Z u
local notation "AT"=>trimmedArch A M s U B w₀ L Ar arc Z u
local notation "Z₁"=>routeSystem Lt F
local notation "Rim₁"=>actualRim A M s U B w₀ L Ar arc Z u
local notation "Mon"=>monodromyGroup B.D.cover w₀
local notation "Dk"=>deck B.D.cover u
local notation "Tdk"=>deckThin A M s U B w₀ L Ar arc Z u
local notation "Idk"=>deckIsl A M s U B w₀ L Ar arc Z u
local instance act:MulAction Mon (USeg E₁):=segAction A M s U B w₀ L Ar arc Z u Lt

variable {A M s U B w₀ L Ar arc Z u Ls Lift C₁}

theorem actual_retained_deck_seq_class(ℓ ℓ':Uleaf)(j:Fin (W₀ ℓ.1).n)(j':Fin (W₀ ℓ'.1).n)
    (σ:Mon)
    (h:Seq AT (retainedCut F ℓ j) (Dk σ∘retainedCut F ℓ' j')):
    useg Lt F ℓ j.val=σ•useg Lt F ℓ' j'.val:=by
  let R:=liftedGap Lt F ℓ j
  let R':=liftedGap Lt F ℓ' j'
  let α:=retainedCut F ℓ j
  let β:=retainedCut F ℓ' j'
  have hA(t:ActualALUpperProperSegments.J):α (toClosed t)∈S₁:=R.literal t ▸ (R.upperRep.path t).property
  have hB(t:ActualALUpperProperSegments.J):(Dk σ∘β) (toClosed t)∈S₁:=by
    have he:(Dk σ∘β) (toClosed t)=(Tdk σ (R'.upperRep.path t):Regular u):=by
      change Dk σ (β (toClosed t))=Dk σ (R'.upperRep.path t).val
      rw[R'.literal t]
    exact he.symm ▸ (Tdk σ (R'.upperRep.path t)).property
  have hP:=actual_proper_of_closed_seq A M s U B w₀ L Ar arc Z u α.continuous ((Dk σ).continuous.comp β.continuous) hA hB h
  have hA':(fun t:ActualALUpperProperSegments.J=>⟨α (toClosed t),hA t⟩:ActualALUpperProperSegments.J→S₁)=R.upperRep.path:=funext fun t=>Subtype.ext (R.literal t).symm
  have hB':(fun t:ActualALUpperProperSegments.J=>⟨(Dk σ∘β) (toClosed t),hB t⟩:ActualALUpperProperSegments.J→S₁)=Tdk σ∘R'.upperRep.path:=by
    funext t
    apply Subtype.ext
    change Dk σ (β (toClosed t))=Dk σ (R'.upperRep.path t).val
    rw[R'.literal t]
  rw[hA',hB'] at hP
  rw[useg,useg,gapIndex_eq C₁.W ℓ.1 _ j.isLt,gapIndex_eq C₁.W ℓ'.1 _ j'.isLt]
  exact Quotient.sound hP

theorem actual_retained_reverse_deck_seq_class(ℓ ℓ':Uleaf)(j:Fin (W₀ ℓ.1).n)(j':Fin (W₀ ℓ'.1).n)
    (hj':j'.val+1<(W₀ ℓ'.1).n)(σ:Mon)
    (h:Seq AT (retainedCut F ℓ j) ((Dk σ∘retainedCut F ℓ' j')∘unitInterval.symm)):
    useg Lt F ℓ j.val=reverseClass E₁ (σ•useg Lt F ℓ' j'.val):=by
  let R:=liftedGap Lt F ℓ j
  let R':=liftedGap Lt F ℓ' j'
  let α:=retainedCut F ℓ j
  let β:=retainedCut F ℓ' j'
  have hA(t:ActualALUpperProperSegments.J):α (toClosed t)∈S₁:=R.literal t ▸ (R.upperRep.path t).property
  have hV(t:ActualALUpperProperSegments.J):unitInterval.symm (toClosed t)=toClosed (rev t):=Subtype.ext rfl
  have hB(t:ActualALUpperProperSegments.J):((Dk σ∘β)∘unitInterval.symm) (toClosed t)∈S₁:=by
    have he:((Dk σ∘β)∘unitInterval.symm) (toClosed t)=(Tdk σ (R'.upperRep.path (rev t)):Regular u):=by
      change Dk σ (β (unitInterval.symm (toClosed t)))=Dk σ (R'.upperRep.path (rev t)).val
      rw[hV,R'.literal]
    exact he.symm ▸ (Tdk σ (R'.upperRep.path (rev t))).property
  have hP:=actual_proper_of_closed_seq A M s U B w₀ L Ar arc Z u α.continuous
    (((Dk σ).continuous.comp β.continuous).comp unitInterval.continuous_symm) hA hB h
  have hA':(fun t:ActualALUpperProperSegments.J=>⟨α (toClosed t),hA t⟩:ActualALUpperProperSegments.J→S₁)=R.upperRep.path:=funext fun t=>Subtype.ext (R.literal t).symm
  have hB':(fun t:ActualALUpperProperSegments.J=>⟨((Dk σ∘β)∘unitInterval.symm) (toClosed t),hB t⟩:ActualALUpperProperSegments.J→S₁)=(Tdk σ∘R'.upperRep.path)∘revH:=by
    funext t
    apply Subtype.ext
    change Dk σ (β (unitInterval.symm (toClosed t)))=Dk σ (R'.upperRep.path (rev t)).val
    rw[hV,R'.literal]
  rw[hA',hB'] at hP
  rw[useg,useg,gapIndex_eq C₁.W ℓ.1 _ j.isLt,gapIndex_eq C₁.W ℓ'.1 _ j'.isLt]
  apply Quotient.sound
  let V:=deckRep E₁ (Tdk σ) (Idk σ) (actual_deck_near A M s U B w₀ L Ar arc Z u Lt σ) R'.upperRep
  change PHom R.upperRep.path (reverseRep E₁ V).path
  have hEnd:R'.upperRep.tgt=some (uSrc E₁ (useg Lt F ℓ' (j'.val+1))) :=by
    have he:=actual_upper_chain Lt F ℓ' j'.val hj'
    rw[useg,gapIndex_eq C₁.W ℓ'.1 _ j'.isLt] at he
    exact he
  have hv:V.tgt.isSome=true:=by change (R'.upperRep.tgt.map (Idk σ)).isSome=true;rw[hEnd];rfl
  rw[reverse_rep_path,if_pos hv]
  exact hP

theorem actual_route_terminal_cut(ℓ:Uleaf)(k:ℕ)(hk:1≤k)(hH:(routeSystem Lt F).Hits ℓ k):
    let j:=(routeSystem Lt F).M ℓ k-1
    let hJ:j<(W₀ ℓ.1).n:=by
      have hN : (Z₁).M ℓ k < (W₀ ℓ.1).n := actual_first_hit_before_escape Lt F ℓ k hk hH
      exact (Nat.sub_le _ _).trans_lt hN
    (routeSystem Lt F).term ℓ k=retainedCut F ℓ ⟨j,hJ⟩:=by
  dsimp only [RouteOrder.Sys.term]
  have hN : (Z₁).M ℓ k < (W₀ ℓ.1).n := actual_first_hit_before_escape Lt F ℓ k hk hH
  have hJ : (Z₁).M ℓ k - 1 < (W₀ ℓ.1).n := (Nat.sub_le _ _).trans_lt hN
  change RouteOrder.cut ((Z₁).γ ℓ) (left F ℓ ((Z₁).M ℓ k - 1)) (right F ℓ ((Z₁).M ℓ k - 1)) = _
  rw[actual_left_eq F ℓ _ hJ,actual_right_eq F ℓ _ hJ]
  rfl

theorem actual_route_target_term(ℓ:Uleaf)(k:ℕ)(hk:1≤k)(hH:(routeSystem Lt F).Hits ℓ k):
    uTgt E₁ (useg Lt F ℓ ((routeSystem Lt F).M ℓ k-1))=(routeSystem Lt F).v ℓ ((routeSystem Lt F).M ℓ k):=by
  have hp:0<(routeSystem Lt F).M ℓ k:=hit_pos hk hH.ex
  have he:((routeSystem Lt F).M ℓ k-1)+1=(routeSystem Lt F).M ℓ k:=by omega
  exact (actual_visit_finish Lt F ℓ ((routeSystem Lt F).M ℓ k-1)).symm.trans (congrArg ((routeSystem Lt F).v ℓ) he)

/-- Actual crossing of two flanked bundles of measured original
upper leaves, yielding the exact same proper-class trace. -/
theorem actual_relative_crossing(σ:Mon){k:ℕ}(hk:1≤k)
    {f g₁ g₂ f' g₁' g₂':Uleaf}
    (hp:∀j,1≤j→j≤k→(routeSystem Lt F).pcls Rim₁ j g₁=(routeSystem Lt F).pcls Rim₁ j f∧(routeSystem Lt F).pcls Rim₁ j g₂=(routeSystem Lt F).pcls Rim₁ j f)
    (hl:(routeSystem Lt F).lcls Rim₁ k g₁=(routeSystem Lt F).lcls Rim₁ k f∧(routeSystem Lt F).lcls Rim₁ k g₂=(routeSystem Lt F).lcls Rim₁ k f)
    (hp':∀j,1≤j→j≤k→(routeSystem Lt F).pcls Rim₁ j g₁'=(routeSystem Lt F).pcls Rim₁ j f'∧(routeSystem Lt F).pcls Rim₁ j g₂'=(routeSystem Lt F).pcls Rim₁ j f')
    (hl':(routeSystem Lt F).lcls Rim₁ k g₁'=(routeSystem Lt F).lcls Rim₁ k f'∧(routeSystem Lt F).lcls Rim₁ k g₂'=(routeSystem Lt F).lcls Rim₁ k f')
    (h1:(routeSystem Lt F).coord Rim₁ g₁<(routeSystem Lt F).coord Rim₁ f)(h2:(routeSystem Lt F).coord Rim₁ f<(routeSystem Lt F).coord Rim₁ g₂)
    (h1':(routeSystem Lt F).coord Rim₁ g₁'<(routeSystem Lt F).coord Rim₁ f')(h2':(routeSystem Lt F).coord Rim₁ f'<(routeSystem Lt F).coord Rim₁ g₂')
    (hd:∀g∈({g₁,g₂}:Set Uleaf),∀g'∈({g₁',g₂'}:Set Uleaf),∀y∈(routeSystem Lt F).dom g,∀y'∈(routeSystem Lt F).dom g',(routeSystem Lt F).γ g y≠Dk σ ((routeSystem Lt F).γ g' y'))
    (hm:∃y∈Ioo ((routeSystem Lt F).c f ((routeSystem Lt F).M f k-1)) ((routeSystem Lt F).d f ((routeSystem Lt F).M f k-1)),∃y'∈Ioo ((routeSystem Lt F).c f' ((routeSystem Lt F).M f' k-1)) ((routeSystem Lt F).d f' ((routeSystem Lt F).M f' k-1)),
      (routeSystem Lt F).γ f y=Dk σ ((routeSystem Lt F).γ f' y')):
    let a:=useg Lt F f ((routeSystem Lt F).M f k-1)
    let b:=useg Lt F f' ((routeSystem Lt F).M f' k-1)
    (a=σ•b∨a=reverseClass E₁ (σ•b))∧
    (a=σ•b→
      (∃g'∈({g₁',g₂'}:Set Uleaf),Trace (fun n=>((routeSystem Lt F).v g' n).map (Idk σ)) ((routeSystem Lt F).v g₁ 0)
        (fun j=>(routeSystem Lt F).v g₁ ((routeSystem Lt F).M g₁ j)) k)∨
      ∃g∈({g₁,g₂}:Set Uleaf),Trace ((routeSystem Lt F).v g) (((routeSystem Lt F).v g₁' 0).map (Idk σ))
        (fun j=>((routeSystem Lt F).v g₁' ((routeSystem Lt F).M g₁' j)).map (Idk σ)) k):=by
  have hFl:=route_flanks_of_classes Z₁ Rim₁ hk hp hl h1 h2
  have hFl':=route_flanks_of_classes Z₁ Rim₁ hk hp' hl' h1' h2'
  have hH:(routeSystem Lt F).Hits f k:=hFl.2.1.2.1
  have hH':(routeSystem Lt F).Hits f' k:=hFl'.2.1.2.1
  obtain ⟨hCross,hTrace⟩:=RouteOrder.Sys.crossing (Z:=Z₁) (B:=Rim₁) rectFact_checked
    (physicalPlaneCov A M s U B w₀ u)
    (actual_trimmed_deck_sym A M s U B w₀ L Ar arc Z u σ) hk hFl hFl' hd hm
  have hN : (Z₁).M f k < (W₀ f.1).n := actual_first_hit_before_escape Lt F f k hk hH
  have hN' : (Z₁).M f' k < (W₀ f'.1).n := actual_first_hit_before_escape Lt F f' k hk hH'
  let j:Fin (W₀ f.1).n:=⟨(routeSystem Lt F).M f k-1,by omega⟩
  let j':Fin (W₀ f'.1).n:=⟨(routeSystem Lt F).M f' k-1,by omega⟩
  have hEq:=actual_route_terminal_cut Lt F f k hk hH
  have hEq':=actual_route_terminal_cut Lt F f' k hk hH'
  refine ⟨?_,?_⟩
  · rcases hCross with h|h
    · left
      exact actual_retained_deck_seq_class Lt F f f' j j' σ (by rw[←hEq,←hEq'];exact h)
    · right
      exact actual_retained_reverse_deck_seq_class Lt F f f' j j' (by
        have hPos : 0 < (Z₁).M f' k := hit_pos hk hH'.ex
        change (Z₁).M f' k - 1 + 1 < (W₀ f'.1).n
        omega) σ (by rw[←hEq,←hEq'];exact h)
  · intro he
    apply hTrace
    rw[←actual_route_target_term Lt F f k hk hH,←actual_route_target_term Lt F f' k hk hH',he]
    exact actual_target_smul A M s U B w₀ L Ar arc Z u Lt σ _

end GeneralMultibrot.ActualALRelativeCrossing
