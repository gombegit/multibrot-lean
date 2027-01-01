/- Recovery reconstruction: every literal retained gap of the same
measured upper flow determines an actual upper proper segment.
Integer deck labels are not selected independently; the endpoint
island contains the real closed endpoint in the original frame. -/
module
public import GeneralMultibrot.ActualALRelativeUpperMetric
public import GeneralMultibrot.ActualALSewnUpperLiteralEnds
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
open GeneralMultibrot.ActualALProperTrimCover (thinTarget)
namespace GeneralMultibrot.ActualALRelativeUpperGap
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
def lowerClass:USeg E₁→Seg Hs Ls:=sdown Hs Ls E₁ f₁ (hF).1 (hF).2 Down hStart hFinish

theorem actual_upper_contact_label(k:Fin U.P.m)(z:Regular u)
    (hz:(factor u z).val∈Kₜ k):
    ∃I:Isl Q π,I.1=ov B.D w₀ M₀ (F₀ k)∧z∈fineClosed Q π I∧Down I=k:=by
  let i:=ov B.D w₀ M₀ (F₀ k)
  have hM:(factor u z).val∈region (A.time.A (s*p₀)).D (closure ((Z.thin.thin.M).V i)) U.R.G:=by
    have hSub:(factor u z).val∈⋃I:{I:Disk B.D w₀ M₀//ov B.D w₀ M₀ I=i},closedDisk B.D w₀ M₀ I.val:=
      mem_iUnion.2 ⟨⟨F₀ k,rfl⟩,hz⟩
    exact (actual_whole_closed_inverse B.D w₀ M₀ hd Z.thin.thin.hJ Z.thin.thin.hJV Z.thin.thin.hReg i).symm ▸ hSub
  have hPi:(π z:ℂ)∈closure ((Z.thin.thin.M).V i):=by exact hM.2
  let I:=islAt Q π i z ((Z.trim.collars).closedSub i (π z) hPi)
  have hI:z∈fineClosed Q π I:=⟨mem_connectedComponentIn ((Z.trim.collars).closedSub i (π z) hPi),hPi⟩
  have hDown:(factor u z).val∈closedDisk B.D w₀ M₀ (down Q u I):=actual_down_fineClosed Q u I hI
  have he:Down I=k:=by
    let k':=Down I
    have he':F₀ k'=down Q u I:=(Z.thin.F).apply_symm_apply _
    have hk':(factor u z).val∈Kₜ k':=by change _∈closedDisk B.D w₀ M₀ (F₀ k');rw[he'];exact hDown
    by_contra hn
    exact disjoint_left.1 (Z.trim.bundle.holes.disj _ _ hn) hk' hz
  exact ⟨I,rfl,hI,he⟩

theorem actual_thin_upper_free(z:Regular u)(hz:(factor u z).val∈Xₜ):
    z∈S₁∧∀I:Isl Q π,z∉fineClosed Q π I:=by
  have hT:(π z:ℂ)∈Yₜ:=by exact ((actual_source_thin_iff A M s U B w₀ L Ar arc Z (factor u z)).1 hz)
  refine ⟨hT,?_⟩
  intro I hI
  have hD:(π z:ℂ)∈thinTarget B.D w₀ M₀ Z.trim.V:=Z.trim.thinTrimEq ▸ hT
  exact hD.2 (mem_iUnion.2 ⟨I.1,hI.2⟩)

structure LiftedGap(β:GenuineSegment Hs Ls)(γ:C(unitInterval,Regular u)) where
  upperRep:Rep E₁
  literal:∀t:ActualALUpperProperSegments.J,(upperRep.path t:Regular u)=γ (toClosed t)
  projection:f₁∘upperRep.path=β.path
  start:γ 0∈fineClosed Q π upperRep.src
  finish:∀I,upperRep.tgt=some I→γ 1∈fineClosed Q π I
  endEq:upperRep.tgt.map Down=β.tgt
  startEq:Down upperRep.src=β.src

/-- Literal proper lower path with physical frame lift over its
whole closed interval. The collar filters, upper endpoints, and
lower class are now reconstructed, including the final none. -/
theorem actual_lifted_gap(β:GenuineSegment Hs Ls)(γ:C(unitInterval,Regular u))
    (hProj:∀t:ActualALUpperProperSegments.J,(factor u (γ (toClosed t))).val=(β.path t:ℂ))
    (hL:(factor u (γ 0)).val∈Kₜ β.src)
    (hR:∀k,β.tgt=some k→(factor u (γ 1)).val∈Kₜ k):
    Nonempty (LiftedGap A M s U B w₀ L Ar arc Z u Ls Lt β γ):=by
  have hγ(t:ActualALUpperProperSegments.J):γ (toClosed t)∈S₁:=(actual_thin_upper_free A M s U B w₀ L Ar arc Z u _
    (by rw[hProj t];exact (β.path t).property)).1
  let «λ»:=properPart γ hγ
  have hLambdaArg:Continuous «λ»:=actual_proper_part_continuous γ hγ
  have hEq:f₁∘«λ»=β.path:=funext fun t=>Subtype.ext (hProj t)
  have hQ:∀t:ActualALUpperProperSegments.J,q₁ («λ» t)=q₀ (β.path t):=by
    intro t
    rw[actual_upper_q_commute]
    exact congrArg q₀ (congrFun hEq t)
  obtain ⟨I,hI,hI0,hDown⟩:=actual_upper_contact_label A M s U B w₀ L Ar arc Z u β.src (γ 0) hL
  have hi:phase I.1=mark A M s U β.src:=by
    rw[hI]
    exact actual_relative_phase_label A M s U B w₀ L Ar arc Z β.src
  have hLo:∃r>0,∀t:ActualALUpperProperSegments.J,(t:ℝ)<r→q₁ («λ» t)∈O H Lt.Ltiny (some (phase I.1)):=by
    obtain ⟨r,hr,hR⟩:=actual_lower_mark_tail A M s U B w₀ L Ar arc Z (some β.src) β.path β.start
      (Lt.Ltiny.k (some (phase I.1))) (Lt.Ltiny.pos _)
    exact ⟨r,hr,fun t ht=>by rw[hQ]; specialize hR t ht; rw [hi] at hR ⊢; exact hR⟩
  have hLow:=actual_upper_lower_mark_tail Q π (projection_cover B.D.cover u) H Lt.Ltiny q₁ γ hγ I hI0.1 hLo
  have hEnd:∃e:Option (Isl Q π),(e.map Down=β.tgt)∧
      (∀J,e=some J→γ 1∈fineClosed Q π J)∧
      ∃r>0,∀t:ActualALUpperProperSegments.J,1-r<(t:ℝ)→«λ» t∈(E₁).near e:=by
    cases he:β.tgt with
    | none=>
      refine ⟨none,rfl,by simp,?_⟩
      obtain ⟨r,hr,hR⟩:=actual_lower_mark_high_tail A M s U B w₀ L Ar arc Z β.tgt β.path β.finish
        (Lt.Ltiny.k none) (Lt.Ltiny.pos _)
      exact ⟨r,hr,fun t ht=>by change q₁ («λ» t)∈O H Lt.Ltiny none;rw[hQ];specialize hR t ht; rw[he] at hR; exact hR⟩
    | some k=>
      obtain ⟨J,hJ,hJ1,hD⟩:=actual_upper_contact_label A M s U B w₀ L Ar arc Z u k (γ 1) (hR k he)
      have hj:phase J.1=mark A M s U k:=by
        rw[hJ]
        exact actual_relative_phase_label A M s U B w₀ L Ar arc Z k
      obtain ⟨r,hr,hR'⟩:=actual_lower_mark_high_tail A M s U B w₀ L Ar arc Z β.tgt β.path β.finish
        (Lt.Ltiny.k (some (phase J.1))) (Lt.Ltiny.pos _)
      have hHi:∃r>0,∀t:ActualALUpperProperSegments.J,1-r<(t:ℝ)→q₁ («λ» t)∈O H Lt.Ltiny (some (phase J.1)):=
        ⟨r,hr,fun t ht=>by rw[hQ,hj];specialize hR' t ht; rw[he,hj] at hR'; exact hR'⟩
      exact ⟨some J,congrArg some hD,fun I h=>Option.some.inj h ▸ hJ1,
        actual_upper_high_mark_tail Q π (projection_cover B.D.cover u) H Lt.Ltiny q₁ γ hγ J hJ1.1 hHi⟩
  obtain ⟨e,hE,hFin,hHigh⟩:=hEnd
  let R:=literalUpperRep Hs Ls E₁ f₁ (hF).1 (hF).2 β «λ» hLambdaArg hEq I e hLow hHigh
  exact ⟨⟨R,fun _=>rfl,hEq,hI0,hFin,hE,hDown⟩⟩

theorem actual_lifted_gap_down(β:GenuineSegment Hs Ls)(γ:C(unitInterval,Regular u))
    (R:LiftedGap A M s U B w₀ L Ar arc Z u Ls Lt β γ):
    lowerClass A M s U B w₀ L Ar arc Z u Ls Lt (ActualALUpperProperSegments.mk E₁ R.upperRep)=mk Hs Ls β:=
  actual_literal_upper_rep_down Hs Ls E₁ f₁ (hF).1 (hF).2 Down hStart hFinish β R.upperRep R.projection

end GeneralMultibrot.ActualALRelativeUpperGap
