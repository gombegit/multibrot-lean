/- Recovery reconstruction: actual RouteOrder Pas fields and real
closed/proper class equivalence on the same positive outer and
inner trim. These are the exact hypotheses for verified marked
route topology. No separate symbolic homotopy classes. -/
module
public import GeneralMultibrot.ActualALRelativeRouteSystem
public import GeneralMultibrot.ActualALSewnClosedFromProper
public import GeneralMultibrot.PrimitiveProperFromClosedHomotopy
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
open GeneralMultibrot.ActualALProperTrimCover (thinTarget)
namespace GeneralMultibrot.ActualALRelativeRoutePas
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
local notation "Z₁"=>routeSystem Lt F
local notation "hCov"=>projection_cover B.D.cover u
local notation "hFin"=>actual_frame_projection_finite B.D w₀ u

theorem actual_upper_thin_exact:S₁=thinOn Q π W:=by
  ext z
  constructor
  · intro hz
    have hPhys:(π z:ℂ)∈trimmed H L a:=hz
    have hPhys:(π z:ℂ)∈thinTarget B.D w₀ M₀ Z.trim.V:=Z.trim.thinTrimEq.le hPhys
    exact ⟨hPhys.1,fun h=>by obtain ⟨I,hi⟩:=mem_iUnion.1 h;exact hPhys.2 (mem_iUnion.2 ⟨I.1,hi.2⟩)⟩
  · intro hz
    have hPhys:(π z:ℂ)∈thinTarget B.D w₀ M₀ Z.trim.V:=by
      refine ⟨hz.1,?_⟩
      intro h
      obtain ⟨i,hi⟩:=mem_iUnion.1 h
      obtain ⟨I,hI,hZ⟩:=actual_island_component_at Q π i z ((Z.trim.collars).closedSub i (π z) hi)
      exact hz.2 (mem_iUnion.2 ⟨I,hZ,hI.symm ▸ hi⟩)
    exact Z.trim.thinTrimEq.symm ▸ hPhys

theorem actual_tiny_mark_ring(I:Isl Q π)(x:S₁)(hx:x∈(E₁).near (some I)):
    ∃j:AllRing Q π,x.val∈lowBand Q π hCov hFin j:=
  actual_qFrame_tiny_point Q u H L Lt.Ltiny a Z.trim.radial Z.trim.originalTrimEq
    (actual_target_thin_regular A M s U B w₀ L Ar arc Z)
    hFin (fun i=>⟨Z.fullPositive i,Z.fullHalf i⟩) Lt.small
    (actual_collar_cut_r A M s U B w₀ L Ar arc Z) Lt.tin
    (actual_collar_cut_big A M s U B w₀ L Ar arc Z) Z.trim.contourExact Z.trim.radialForward I.1 x hx.1

section
variable {A M s U B w₀ L Ar arc Z u Ls Lift C₁}

theorem actual_retained_curve_ordinary(ℓ:Uleaf)(j:Fin (W₀ ℓ.1).n)
    (hj:j.val+1<(W₀ ℓ.1).n):
    ∀t:unitInterval,retainedCut F ℓ j t∈(AT).S ∅:=by
  intro t
  let α:=retainedCut F ℓ j
  let a':ℝ:=(W₀ ℓ.1).left j
  let b':ℝ:=(W₀ ℓ.1).right j
  let y:=a'+(t:ℝ)*(b'-a')
  have hab:a'<b':=((W₀ ℓ.1).bounds j).2.1
  have hy:y∈Icc a' b':=by
    dsimp[y]
    constructor <;> nlinarith[mul_nonneg t.property.1 (sub_nonneg.2 hab.le),
      mul_nonneg (sub_nonneg.2 t.property.2) (sub_nonneg.2 hab.le)]
  have hWin:=actual_retained_cut_window C₁ ℓ j
  have hLt:b'<(C₁.C).t ((C₁.C).N ℓ.1) ℓ.1:=by
    have he:((W₀ ℓ.1).right j)≤(W₀ ℓ.1).left ⟨j.val+1,hj⟩:=(W₀ ℓ.1).order j ⟨j.val+1,hj⟩ (Nat.lt_succ_self j.val)
    rw[C₁.W.left] at he
    exact he.trans_lt ((C₁.C).order ℓ.1 (C₁.W.ix ℓ.1 ⟨j.val+1,hj⟩).isLt.le (mem_Iic.mpr le_rfl) (C₁.W.ix ℓ.1 ⟨j.val+1,hj⟩).isLt)
  have hYW:g ℓ y∈W:=actual_before_outer_in_W F ℓ (hWin hy) (hy.2.trans_lt hLt)
  apply (Arch.mem_S AT).2
  refine ⟨hYW,fun I _ hBad=>?_⟩
  rcases eq_or_ne t 0 with rfl|ht
  · exact actual_raw_contact_no_fine_open C₁ F ℓ (C₁.W.ix ℓ.1 j) (C₁.W.ix ℓ.1 j).isLt.le I.1
      (by simpa[α,retainedCut,closedCut,C₁.W.left] using! hBad.2)
  rcases eq_or_ne t 1 with rfl|ht'
  · exact actual_raw_contact_no_fine_open C₁ F ℓ ((C₁.W.ix ℓ.1 j:ℕ)+1) (C₁.W.ix ℓ.1 j).isLt I.1
      (by simpa[α,retainedCut,closedCut,C₁.W.right] using! hBad.2)
  have hy':y∈Ioo a' b':=by
    dsimp[y]
    constructor <;> nlinarith[mul_pos (show (0:ℝ)<(t:ℝ) from unitInterval.pos_iff_ne_zero.2 ht) (sub_pos.2 hab),
      mul_pos (sub_pos.2 (show (t:ℝ)<1 from unitInterval.lt_one_iff_ne_one.2 ht')) (sub_pos.2 hab)]
  exact (actual_retained_upper_free F ℓ j hy').2 I (fine_open_sub Q π I hBad)

theorem actual_retained_upper_closed_seq(ℓ ℓ':Uleaf)(j:Fin (W₀ ℓ.1).n)(j':Fin (W₀ ℓ'.1).n)
    (hj:j.val+1<(W₀ ℓ.1).n)(hj':j'.val+1<(W₀ ℓ'.1).n)
    (he:useg Lt F ℓ j.val=useg Lt F ℓ' j'.val):
    Seq AT (retainedCut F ℓ j) (retainedCut F ℓ' j'):=by
  let α:=retainedCut F ℓ j
  let β:=retainedCut F ℓ' j'
  let R:=liftedGap Lt F ℓ j
  let R':=liftedGap Lt F ℓ' j'
  have hEq:ActualALUpperProperSegments.mk E₁ R.upperRep=ActualALUpperProperSegments.mk E₁ R'.upperRep:=by
    rw[useg,useg,gapIndex_eq C₁.W ℓ.1 _ j.isLt,gapIndex_eq C₁.W ℓ'.1 _ j'.isLt] at he
    exact he
  have hPH:PHom R.upperRep.path R'.upperRep.path:=Quotient.exact hEq
  have hα(t:ActualALUpperProperSegments.J):α (toClosed t)∈S₁:=R.literal t ▸ (R.upperRep.path t).property
  have hβ(t:ActualALUpperProperSegments.J):β (toClosed t)∈S₁:=R'.literal t ▸ (R'.upperRep.path t).property
  let I:=R.upperRep.src
  let J₀:=uSrc E₁ (useg Lt F ℓ (j.val+1))
  have hT:R.upperRep.tgt=some J₀:=by
    have h:=actual_upper_chain Lt F ℓ j.val hj
    rw[useg,gapIndex_eq C₁.W ℓ.1 _ j.isLt] at h
    exact h
  have hR:R.upperRep.src=R'.upperRep.src∧R.upperRep.tgt=R'.upperRep.tgt:=
    actual_upper_end_labels E₁ hPH
  have hB0:β 0∉thinOn Q π W:=fun h=>h.2 (mem_iUnion.2 ⟨R'.upperRep.src,R'.start⟩)
  have hB1:β 1∉thinOn Q π W:=fun h=>h.2 (mem_iUnion.2 ⟨J₀,R'.finish J₀ (hR.2.symm.trans hT)⟩)
  have hA0:∃r>0,∀t:ActualALUpperProperSegments.J,(t:ℝ)<r→(⟨α (toClosed t),hα t⟩:S₁)∈(E₁).near (some I):=by
    obtain ⟨r,hr,hR⟩:=R.upperRep.start
    exact ⟨r,hr,fun t ht=>by rw[show (⟨α (toClosed t),hα t⟩:S₁)=R.upperRep.path t from Subtype.ext (R.literal t).symm];exact hR t ht⟩
  have hA1:∃r>0,∀t:ActualALUpperProperSegments.J,1-r<(t:ℝ)→(⟨α (toClosed t),hα t⟩:S₁)∈(E₁).near (some J₀):=by
    obtain ⟨r,hr,hR⟩:=R.upperRep.finish
    rw[hT] at hR
    exact ⟨r,hr,fun t ht=>by rw[show (⟨α (toClosed t),hα t⟩:S₁)=R.upperRep.path t from Subtype.ext (R.literal t).symm];exact hR t ht⟩
  apply actual_seq_of_proper Q π hCov hFin W (actual_upperW_island A M s U B w₀ L Ar arc Z u)
    ((actual_upper_thin_exact A M s U B w₀ L Ar arc Z u).le) E₁ E₁ (fun _=>subset_rfl)
    (actual_tiny_mark_ring A M s U B w₀ L Ar arc Z u Lt) α.continuous β.continuous
    (actual_retained_curve_ordinary F ℓ j hj) (actual_retained_curve_ordinary F ℓ' j' hj')
    hα hβ I J₀ R.start (R.finish J₀ hT) hB0 hB1 hA0 hA1
  have h1:(fun t:ActualALUpperProperSegments.J=>⟨α (toClosed t),hα t⟩:ActualALUpperProperSegments.J→S₁)=R.upperRep.path:=funext fun t=>Subtype.ext (R.literal t).symm
  have h2:(fun t:ActualALUpperProperSegments.J=>⟨β (toClosed t),hβ t⟩:ActualALUpperProperSegments.J→S₁)=R'.upperRep.path:=funext fun t=>Subtype.ext (R'.literal t).symm
  rw[h1,h2]
  exact hPH

def routePas:Pas Z₁ (USeg E₁) where
  cls:=useg Lt F
  cls_eq:=by
    intro ℓ ℓ' k k' hk hk' hH hH' j j' hj hj' he
    have hN:=actual_first_hit_before_escape Lt F ℓ k hk hH
    have hN':=actual_first_hit_before_escape Lt F ℓ' k' hk' hH'
    have hJ:j<(W₀ ℓ.1).n:=hj.trans hN
    have hJ':j'<(W₀ ℓ'.1).n:=hj'.trans hN'
    have hS:=actual_retained_upper_closed_seq Lt F ℓ ℓ' ⟨j,hJ⟩ ⟨j',hJ'⟩ (lt_of_le_of_lt hj hN) (lt_of_le_of_lt hj' hN') he
    change Seq AT (cut (g ℓ) (left F ℓ j) (right F ℓ j)) (cut (g ℓ') (left F ℓ' j') (right F ℓ' j'))
    rw[actual_left_eq F ℓ j hJ,actual_right_eq F ℓ j hJ,actual_left_eq F ℓ' j' hJ',actual_right_eq F ℓ' j' hJ']
    exact hS
  «Q»:=fun I=>I.2.val
  isle_Q:=fun _ _ hz=>hz.1
  Q_disj:=fun I J z hi hj=>actual_component_mark_unique Q π I J hi hj
  Q_S:=by
    intro I T hI z hz
    apply (Arch.mem_S AT).2
    exact ⟨actual_upperW_island A M s U B w₀ L Ar arc Z u I hz,fun J hJ hj=>
      hJ ((actual_component_mark_unique Q π J I hj.1 hz).symm ▸ hI)⟩
  gap:=by
    intro ℓ k hk hH j hj
    have hN:=actual_first_hit_before_escape Lt F ℓ k hk hH
    have hJ:j+1<(W₀ ℓ.1).n:=hj.trans hN
    obtain ⟨I,hI,hI',_,b,hbc,hb,hHom⟩:=actual_between_retained_pas Lt F ℓ j hJ
    refine ⟨I,by exact hI,b,hbc,hb,?_⟩
    change Hom ((AT).S {I}) {b 0} {b 1} b (cut (g ℓ) (right F ℓ j) (left F ℓ (j+1)))
    rw[actual_right_eq F ℓ j (by omega),actual_left_eq F ℓ (j+1) hJ]
    have hEnds:=RouteOrder.Sys.Hom.ends hHom
    simp only [Set.mem_singleton_iff] at hEnds
    simpa only[hEnds.1.1,hEnds.1.2] using hHom

end

/-- Converse, needed when the actual crossing theorem produces a
physical closed Seq. The same positive collar push gives proper
homotopy in the exact thin frame, not in a larger domain. -/
theorem actual_proper_of_closed_seq {α β:unitInterval→Regular u}(hα:Continuous α)(hβ:Continuous β)
    (hA:∀t:ActualALUpperProperSegments.J,α (toClosed t)∈S₁)(hB:∀t:ActualALUpperProperSegments.J,β (toClosed t)∈S₁)(hSeq:Seq AT α β):
    PHom (fun t:ActualALUpperProperSegments.J=>⟨α (toClosed t),hA t⟩:ActualALUpperProperSegments.J→S₁) (fun t:ActualALUpperProperSegments.J=>⟨β (toClosed t),hB t⟩:ActualALUpperProperSegments.J→S₁):=by
  obtain ⟨I,J,hHom⟩:=hSeq
  obtain ⟨Push,hPc,hP0,hPin,hPpos⟩:=actual_outer_arch_positive_push Q π hCov hFin W
    (actual_upperW_island A M s U B w₀ L Ar arc Z u)
  have hI:Disjoint (fineClosed Q π I) S₁:=by
    rw[actual_upper_thin_exact A M s U B w₀ L Ar arc Z u]
    exact disjoint_left.2 (fun z hz h=>h.2 (mem_iUnion.2 ⟨I,hz⟩))
  have hJ:Disjoint (fineClosed Q π J) S₁:=by
    rw[actual_upper_thin_exact A M s U B w₀ L Ar arc Z u]
    exact disjoint_left.2 (fun z hz h=>h.2 (mem_iUnion.2 ⟨J,hz⟩))
  exact actual_relative_hom_to_proper Push hPc hP0
    (by simpa only[actual_upper_thin_exact A M s U B w₀ L Ar arc Z u] using hPin)
    (by simpa only[actual_upper_thin_exact A M s U B w₀ L Ar arc Z u] using! hPpos) hI hJ hα hβ hA hB hHom
end GeneralMultibrot.ActualALRelativeRoutePas
