/- Recovery reconstruction: actual literal closed subcurves of
the same measured upper leaf, including every raw contact, and
upper proper classes of all same retained nontrivial segments. -/
module
public import GeneralMultibrot.ActualALRelativeUpperGap
public import GeneralMultibrot.ActualALSewnLocalPas
public import GeneralMultibrot.ActualALSewnRetainedPassages
public import GeneralMultibrot.ActualALSewnUpperOuterRetraction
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
namespace GeneralMultibrot.ActualALRelativeUpperWalkLeaves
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

variable {A M s U B w₀ L Ar arc Z u Ls Lift}
section
variable {C₁}

theorem actual_upper_window_point(ℓ:Uleaf){t:ℝ}
    (ht:t∈Icc ((C₁.C).t 0 ℓ.1) ((C₁.C).t ((C₁.C).N ℓ.1) ℓ.1)):
    (factor u (g ℓ t)).val=(C₁.C).g ℓ.1 t:=by
  rw[F.pos ℓ t (F.window ℓ ht),C₁.gEq ℓ.1]

def closedCut(ℓ:Uleaf)(a' b':ℝ)(hsub:Icc a' b'⊆Icc ((C₁.C).t 0 ℓ.1) ((C₁.C).t ((C₁.C).N ℓ.1) ℓ.1))(hab:a'≤b'):
    C(unitInterval,Regular u):=by
  let v:unitInterval→ℝ:=fun t=>a'+(t:ℝ)*(b'-a')
  have hv:MapsTo v univ (F.dom ℓ):=by
    intro t ht
    apply F.window ℓ
    apply hsub
    constructor <;> dsimp[v] <;> nlinarith[mul_nonneg t.property.1 (sub_nonneg.2 hab),
      mul_nonneg (sub_nonneg.2 t.property.2) (sub_nonneg.2 hab)]
  exact ⟨g ℓ∘v,(F.cont ℓ).comp_continuous (by unfold v;fun_prop) (fun t=>hv (mem_univ t))⟩

theorem actual_closed_cut_point(ℓ:Uleaf)(a' b':ℝ)
    (hsub:Icc a' b'⊆Icc ((C₁.C).t 0 ℓ.1) ((C₁.C).t ((C₁.C).N ℓ.1) ℓ.1))(hab:a'≤b')(t:unitInterval):
    (factor u (closedCut F ℓ a' b' hsub hab t)).val=(C₁.C).g ℓ.1 (a'+(t:ℝ)*(b'-a')):=by
  apply actual_upper_window_point F ℓ
  apply hsub
  constructor <;> nlinarith[mul_nonneg t.property.1 (sub_nonneg.2 hab),
    mul_nonneg (sub_nonneg.2 t.property.2) (sub_nonneg.2 hab)]

end

theorem actual_retained_cut_window(ℓ:Uleaf)(j:Fin (W₀ ℓ.1).n):
    Icc ((W₀ ℓ.1).left j) ((W₀ ℓ.1).right j)⊆Icc ((C₁.C).t 0 ℓ.1) ((C₁.C).t ((C₁.C).N ℓ.1) ℓ.1):=by
  rw[C₁.W.left,C₁.W.right]
  exact Icc_subset_Icc (((C₁.C).order ℓ.1).monotoneOn (Nat.zero_le _) (C₁.W.ix ℓ.1 j).isLt.le (Nat.zero_le _))
    (((C₁.C).order ℓ.1).monotoneOn (C₁.W.ix ℓ.1 j).isLt (mem_Iic.mpr le_rfl) (C₁.W.ix ℓ.1 j).isLt)

section
variable {C₁}
def retainedCut(ℓ:Uleaf)(j:Fin (W₀ ℓ.1).n):C(unitInterval,Regular u):=
  closedCut F ℓ ((W₀ ℓ.1).left j) ((W₀ ℓ.1).right j) (actual_retained_cut_window C₁ ℓ j) ((W₀ ℓ.1).bounds j).2.1.le

end

def lowerRep(ℓ:Uleaf)(j:Fin (W₀ ℓ.1).n):GenuineSegment Hs Ls:=
  segment Z.trim.bundle.arch Hs Ls Exs C
    (ActualALIndexedPartialLift.Ω (E:=Xₜ) Lift) (ActualALIndexedPartialLift.srcMap (E:=Xₜ) Lift)
    C₁.R (range (primaryIndex A M s U B w₀ L Ar arc Z)) _ C₁.W ℓ.1 j

variable {C₁}

theorem actual_retained_lifted_gap(ℓ:Uleaf)(j:Fin (W₀ ℓ.1).n):
    Nonempty (LiftedGap A M s U B w₀ L Ar arc Z u Ls Lt (lowerRep C₁ ℓ j) (retainedCut F ℓ j)):=by
  let S':RawGap (U:=Vₜ) (K:=Kₜ) ((C₁.C).g ℓ.1) ((W₀ ℓ.1).left j) ((W₀ ℓ.1).right j)
    (some ((W₀ ℓ.1).src j)) ((W₀ ℓ.1).tgt j):=(W₀ ℓ.1).seg j
  have hProj(t:unitInterval):(factor u (retainedCut F ℓ j t)).val=S'.γ t:=by
    rw[S'.eq]
    exact actual_closed_cut_point F ℓ _ _ _ _ t
  apply actual_lifted_gap A M s U B w₀ L Ar arc Z u Ls Lt (lowerRep C₁ ℓ j) (retainedCut F ℓ j)
  · exact fun t=>hProj (toClosed t)
  · rw[hProj]
    exact S'.start
  · intro k hk
    rw[hProj]
    change (W₀ ℓ.1).tgt j=some k at hk
    exact (congrArg (endBoundary Vₜ Kₜ) hk).le S'.finish

def liftedGap(ℓ:Uleaf)(j:Fin (W₀ ℓ.1).n):
    LiftedGap A M s U B w₀ L Ar arc Z u Ls Lt (lowerRep C₁ ℓ j) (retainedCut F ℓ j):=
  (actual_retained_lifted_gap Lt F ℓ j).some
def useg(ℓ:Uleaf)(j:ℕ):USeg E₁:=
  ActualALUpperProperSegments.mk E₁ (liftedGap Lt F ℓ (gapIndex C₁.W ℓ.1 j)).upperRep

theorem actual_useg_down(ℓ:Uleaf)(j:ℕ)(hj:j<(W₀ ℓ.1).n):
    lowerClass A M s U B w₀ L Ar arc Z u Ls Lt (useg Lt F ℓ j)=seg C₁.W ℓ.1 j:=by
  rw[useg,seg]
  exact actual_lifted_gap_down A M s U B w₀ L Ar arc Z u Ls Lt _ _ (liftedGap Lt F ℓ (gapIndex C₁.W ℓ.1 j))

theorem actual_useg_first_contact(ℓ:Uleaf)(j:ℕ)(hj:j<(W₀ ℓ.1).n):
    g ℓ ((W₀ ℓ.1).left ⟨j,hj⟩)∈fineClosed Q π (uSrc E₁ (useg Lt F ℓ j)):=by
  rw[useg,gapIndex_eq C₁.W ℓ.1 j hj]
  simpa [retainedCut,closedCut] using (liftedGap Lt F ℓ ⟨j,hj⟩).start

theorem actual_useg_last_contact(ℓ:Uleaf)(j:ℕ)(hj:j<(W₀ ℓ.1).n)(I:Isl Q π)
    (hi:uTgt E₁ (useg Lt F ℓ j)=some I):
    g ℓ ((W₀ ℓ.1).right ⟨j,hj⟩)∈fineClosed Q π I:=by
  rw[useg,gapIndex_eq C₁.W ℓ.1 j hj] at hi
  simpa [retainedCut,closedCut] using (liftedGap Lt F ℓ ⟨j,hj⟩).finish I hi

theorem actual_retained_upper_free(ℓ:Uleaf)(j:Fin (W₀ ℓ.1).n){t:ℝ}
    (ht:t∈Ioo ((W₀ ℓ.1).left j) ((W₀ ℓ.1).right j)):
    g ℓ t∈S₁∧∀I:Isl Q π,g ℓ t∉fineClosed Q π I:=by
  let a':ℝ:=(W₀ ℓ.1).left j
  let b':ℝ:=(W₀ ℓ.1).right j
  let y:unitInterval:=⟨(t-a')/(b'-a'),(div_nonneg (sub_nonneg.2 ht.1.le)
    (sub_nonneg.2 ((W₀ ℓ.1).bounds j).2.1.le)),(div_le_one₀ (sub_pos.2 ((W₀ ℓ.1).bounds j).2.1)).2 (by linarith[ht.2])⟩
  have hy:(y:ℝ)∈Ioo (0:ℝ) 1:=
    ⟨div_pos (sub_pos.2 ht.1) (sub_pos.2 ((W₀ ℓ.1).bounds j).2.1),
      (div_lt_one (sub_pos.2 ((W₀ ℓ.1).bounds j).2.1)).2 (by linarith[ht.2])⟩
  have he:a'+(y:ℝ)*(b'-a')=t:=by
    dsimp[y]
    rw [div_mul_cancel₀ _ (show b'-a'≠0 from ne_of_gt (sub_pos.2 ((W₀ ℓ.1).bounds j).2.1))]
    ring
  have hP:(C₁.C).g ℓ.1 t∈Xₜ:=by
    have h:=((W₀ ℓ.1).seg j).inner y (fun h=>hy.1.ne' (congrArg Subtype.val h))
      (fun h=>hy.2.ne (congrArg Subtype.val h))
    rw[((W₀ ℓ.1).seg j).eq,he] at h
    exact h
  apply actual_thin_upper_free A M s U B w₀ L Ar arc Z u
  rw[actual_upper_window_point F ℓ (actual_retained_cut_window C₁ ℓ j (Ioo_subset_Icc_self ht))]
  exact hP

end GeneralMultibrot.ActualALRelativeUpperWalkLeaves
