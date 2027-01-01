/- Recovery reconstruction: actual RouteOrder path system on the
true positive outer-trimmed regular Galois frame. Every first-hit
prefix ends strictly before the final physical escape segment.
Geometry and all paths are those of the same measured upper flow. -/
module
public import GeneralMultibrot.ActualALRelativeRetainedPassages
public import GeneralMultibrot.RouteOrderVerified
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical Finset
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
namespace GeneralMultibrot.ActualALRelativeRouteSystem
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
local notation "a"=>cuts A M s U B w₀ L Ar arc Z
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
local notation "Yₜ"=>trimmed H L a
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
local notation "g"=>fun ℓ:Uleaf=>fun t:ℝ=>F.flow.pos (ℓ,t)

local instance islandFinite:Finite (Isl Q π):=actual_island_finite Q π (projection_cover B.D.cover u)
  (actual_frame_projection_finite B.D w₀ u)
local notation "AA"=>arch Q π (projection_cover B.D.cover u)
local notation "As"=>Z.trim.bundle.arch
local notation "endR"=>endAt As C
local notation "Prim"=>range (primaryIndex A M s U B w₀ L Ar arc Z)

local notation "W"=>upperW A M s U B w₀ L Ar arc Z u
local notation "AT"=>trimmedArch A M s U B w₀ L Ar arc Z u
variable {A M s U B w₀ L Ar arc Z u Ls Lift C₁}

def visit(ℓ:Uleaf):ℕ→Option (Isl Q π):=vis (uSrc E₁) (uTgt E₁) (useg Lt F ℓ)
def left(_frame:MeasuredFrame A M s U B w₀ L Ar arc Z Ls Lift C₁ u)(ℓ:Uleaf)(k:ℕ):ℝ:=(W₀ ℓ.1).left (gapIndex C₁.W ℓ.1 k)
def right(_frame:MeasuredFrame A M s U B w₀ L Ar arc Z Ls Lift C₁ u)(ℓ:Uleaf)(k:ℕ):ℝ:=(W₀ ℓ.1).right (gapIndex C₁.W ℓ.1 k)
theorem actual_left_eq(ℓ:Uleaf)(k:ℕ)(hk:k<(W₀ ℓ.1).n):left F ℓ k=(W₀ ℓ.1).left ⟨k,hk⟩:=by simp[left,gapIndex_eq C₁.W ℓ.1 k hk]
theorem actual_right_eq(ℓ:Uleaf)(k:ℕ)(hk:k<(W₀ ℓ.1).n):right F ℓ k=(W₀ ℓ.1).right ⟨k,hk⟩:=by simp[right,gapIndex_eq C₁.W ℓ.1 k hk]
theorem actual_visit_source(ℓ:Uleaf)(k:ℕ)(hk:k<(W₀ ℓ.1).n):
    visit Lt F ℓ k=some (uSrc E₁ (useg Lt F ℓ k)):=by
  cases k with
  | zero=>rfl
  | succ k=>exact actual_upper_chain Lt F ℓ k hk
theorem actual_visit_finish(ℓ:Uleaf)(k:ℕ):visit Lt F ℓ (k+1)=uTgt E₁ (useg Lt F ℓ k):=rfl

theorem actual_visit_final_none(ℓ:Uleaf):visit Lt F ℓ (W₀ ℓ.1).n=none:=by
  let k:ℕ:=(W₀ ℓ.1).n-1
  have hk:k<(W₀ ℓ.1).n:=by have:=(W₀ ℓ.1).pos;omega
  have he:k+1=(W₀ ℓ.1).n:=by have:=(W₀ ℓ.1).pos;omega
  rw[←he,actual_visit_finish,useg,gapIndex_eq C₁.W ℓ.1 k hk]
  let R:=liftedGap Lt F ℓ ⟨k,hk⟩
  have hR:R.upperRep.tgt.map Down=none:=R.endEq.trans (C₁.W.out ℓ.1)
  change R.upperRep.tgt=none
  cases he':R.upperRep.tgt with
  | none=>rfl
  | some I=>rw[he'] at hR;cases hR

theorem actual_first_hit_before_escape(ℓ:Uleaf)(j:ℕ)(hj:1≤j)
    (hHits:∃k≤(W₀ ℓ.1).n,j+1≤#(met (visit Lt F ℓ) k)):
    hit (visit Lt F ℓ) j<(W₀ ℓ.1).n:=by
  obtain ⟨k,hk,hCount⟩:=hHits
  have hle:hit (visit Lt F ℓ) j≤k:=hit_le hCount
  have hs:∃I,visit Lt F ℓ (hit (visit Lt F ℓ) j)=some I:=by
    obtain ⟨I,hI,_⟩:=hit_new hj ⟨k,hCount⟩
    exact ⟨I,hI⟩
  by_contra! hBad
  have he:hit (visit Lt F ℓ) j=(W₀ ℓ.1).n:=by omega
  obtain ⟨I,hI⟩:=hs
  rw[he,actual_visit_final_none Lt F ℓ] at hI
  cases hI

theorem actual_first_retained_left(ℓ:Uleaf):left F ℓ 0=(C₁.C).t 0 ℓ.1:=by
  let j:Fin (W₀ ℓ.1).n:=⟨0,(W₀ ℓ.1).pos⟩
  rw[actual_left_eq F ℓ 0 j.isLt,C₁.W.left]
  let k:=C₁.W.ix ℓ.1 j
  have hmark:(C₁.C).g ℓ.1 ((C₁.C).t k ℓ.1)∈(Z.trim.bundle.arch).isle (some ((W₀ ℓ.1).src j)):=by
    have h: (factor u (g ℓ ((C₁.C).t k ℓ.1))).val∈Kₜ ((W₀ ℓ.1).src j):=by
      apply actual_raw_mark C₁ F ℓ k k.isLt.le
      rw[←C₁.eEq]
      exact C₁.W.src ℓ.1 j
    rw[Z.trim.bundle.archIsle,←actual_raw_point F ℓ k k.isLt.le]
    exact h
  have hPrim:((W₀ ℓ.1).src j)∈Prim:=by rw[(W₀ ℓ.1).first];exact mem_range_self _
  by_contra hn
  have hk':0<(k:ℕ):=by
    by_contra! hk
    have he:(k:ℕ)=0:=by omega
    exact hn (congrArg (fun k=>(C₁.C).t k ℓ.1) he)
  exact C₁.noPrim ℓ.1 ((C₁.C).t k ℓ.1)
    ⟨(C₁.C).order ℓ.1 (Nat.zero_le _) k.isLt.le hk',(C₁.C).order ℓ.1 k.isLt.le (mem_Iic.mpr le_rfl) k.isLt⟩ _ hPrim hmark

theorem actual_prefix_window(ℓ:Uleaf)(k:ℕ)(hk:0<k)(hk':k<(W₀ ℓ.1).n):
    Icc (left F ℓ 0) (right F ℓ (k-1))⊆Icc ((C₁.C).t 0 ℓ.1) ((C₁.C).t ((C₁.C).N ℓ.1) ℓ.1)∧
      right F ℓ (k-1)<(C₁.C).t ((C₁.C).N ℓ.1) ℓ.1:=by
  have hm:k-1<(W₀ ℓ.1).n:=by omega
  have hNext:((W₀ ℓ.1).right ⟨k-1,hm⟩)≤(W₀ ℓ.1).left ⟨k,hk'⟩:=
    (W₀ ℓ.1).order ⟨k-1,hm⟩ ⟨k,hk'⟩ (show k-1<k by omega)
  have hLT:(W₀ ℓ.1).left ⟨k,hk'⟩<(C₁.C).t ((C₁.C).N ℓ.1) ℓ.1:=by
    rw[C₁.W.left]
    exact (C₁.C).order ℓ.1 (C₁.W.ix ℓ.1 ⟨k,hk'⟩).isLt.le (mem_Iic.mpr le_rfl) (C₁.W.ix ℓ.1 ⟨k,hk'⟩).isLt
  rw[actual_first_retained_left F ℓ,actual_right_eq F ℓ _ hm]
  exact ⟨Icc_subset_Icc le_rfl (hNext.trans hLT.le),hNext.trans_lt hLT⟩

theorem actual_prefix_no_return(ℓ:Uleaf)(k:ℕ)(hk:0<k)(hk':k<(W₀ ℓ.1).n)
    {t:ℝ}(ht:t∈Ioo (left F ℓ 0) (right F ℓ (k-1)))(I:Isl Q π)
    (hI:g ℓ t∈fineClosed Q π I):visit Lt F ℓ 0≠some I:=by
  intro he
  have hWin:=actual_prefix_window F ℓ k hk hk'
  have hIn:t∈Icc ((C₁.C).t 0 ℓ.1) ((C₁.C).t ((C₁.C).N ℓ.1) ℓ.1):=hWin.1 (Ioo_subset_Icc_self ht)
  have hD:(factor u (g ℓ t)).val∈closedDisk B.D w₀ M₀ (down Q u I):=actual_down_fineClosed Q u I hI
  let R:=liftedGap Lt F ℓ ⟨0,(W₀ ℓ.1).pos⟩
  rw[visit,vis,useg,gapIndex_eq C₁.W ℓ.1 0 (W₀ ℓ.1).pos] at he
  have hI':R.upperRep.src=I:=Option.some.inj he
  have hK:Down I=((W₀ ℓ.1).src ⟨0,(W₀ ℓ.1).pos⟩):=hI' ▸ R.startEq
  have hP:Down I∈Prim:=by rw[hK,(W₀ ℓ.1).first];exact mem_range_self _
  have hMark:(C₁.C).g ℓ.1 t∈(Z.trim.bundle.arch).isle (some (Down I)):=by
    rw[Z.trim.bundle.archIsle,←actual_upper_window_point F ℓ hIn]
    change (factor u (g ℓ t)).val∈closedDisk B.D w₀ M₀ (F₀ (Down I))
    rw[downIndex,(Z.thin.F).apply_symm_apply]
    exact hD
  exact C₁.noPrim ℓ.1 t ⟨(actual_first_retained_left F ℓ) ▸ ht.1,ht.2.trans hWin.2⟩ _ hP hMark

theorem actual_route_wk(ℓ:Uleaf)(j:ℕ)(hj:1≤j)
    (hHits:∃k≤(W₀ ℓ.1).n,j+1≤#(met (visit Lt F ℓ) k)):
    Wk AT (visit Lt F ℓ) (hit (visit Lt F ℓ) j) (g ℓ) (left F ℓ) (right F ℓ):=by
  let k:=hit (visit Lt F ℓ) j
  have hk:k<(W₀ ℓ.1).n:=actual_first_hit_before_escape Lt F ℓ j hj hHits
  have hk0:0<k:=hit_pos hj (hHits.imp fun _ h=>h.2)
  have hWin:=actual_prefix_window F ℓ k hk0 hk
  refine ⟨hk0,?_,?_,?_,?_,?_,?_,(F.cont ℓ).mono (hWin.1.trans (F.window ℓ)),
    fun t ht=>actual_before_outer_in_W F ℓ (hWin.1 ht) (ht.2.trans_lt hWin.2),?_⟩
  · intro n hn
    rw[actual_left_eq F ℓ n (hn.trans hk),actual_right_eq F ℓ n (hn.trans hk)]
    exact ((W₀ ℓ.1).bounds ⟨n,hn.trans hk⟩).2.1
  · intro n hn
    rw[actual_right_eq F ℓ n (by omega),actual_left_eq F ℓ (n+1) (by omega)]
    exact (W₀ ℓ.1).order ⟨n,by omega⟩ ⟨n+1,by omega⟩ (Nat.lt_succ_self n)
  · intro n hn
    refine ⟨uSrc E₁ (useg Lt F ℓ n),actual_visit_source Lt F ℓ n (hn.trans hk),?_⟩
    rw[actual_left_eq F ℓ n (hn.trans hk)]
    exact actual_useg_first_contact Lt F ℓ n (hn.trans hk)
  · intro n hn
    have hh:n+1<(W₀ ℓ.1).n:=by omega
    refine ⟨uSrc E₁ (useg Lt F ℓ (n+1)),actual_visit_source Lt F ℓ (n+1) hh,?_⟩
    rw[actual_right_eq F ℓ n (hn.trans hk)]
    exact actual_useg_last_contact Lt F ℓ n (hn.trans hk) _ (actual_upper_chain Lt F ℓ n hh)
  · intro n hn t ht I
    rw[actual_left_eq F ℓ n (hn.trans hk),actual_right_eq F ℓ n (hn.trans hk)] at ht
    exact (actual_retained_upper_free F ℓ ⟨n,hn.trans hk⟩ ht).2 I
  · intro n hn t ht I hI
    have h':n+1<(W₀ ℓ.1).n:=by omega
    obtain ⟨J,hJ,hJ',hOnly,_⟩:=actual_between_retained_pas Lt F ℓ n h'
    rw[actual_right_eq F ℓ n (by omega),actual_left_eq F ℓ (n+1) h'] at ht
    exact (actual_visit_finish Lt F ℓ n).trans (hJ.trans (congrArg some (hOnly t ht I hI).symm))
  · intro t ht I hI
    exact actual_prefix_no_return Lt F ℓ k hk0 hk ht I hI

def routeSystem:RouteOrder.Sys AT Uleaf where
  v:=visit Lt F
  len:=fun ℓ=>(W₀ ℓ.1).n
  γ:=g
  c:=left F
  d:=right F
  dom:=F.dom
  wk:=actual_route_wk Lt F
  sub:=fun ℓ j hj hH=> (actual_prefix_window F ℓ _ (hit_pos hj (hH.imp fun _ h=>h.2))
    (actual_first_hit_before_escape Lt F ℓ j hj hH)).1.trans (F.window ℓ)
  inj:=F.inj

end GeneralMultibrot.ActualALRelativeRouteSystem
