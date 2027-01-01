/- Recovery reconstruction: the true global deck transformations
on the same upper proper class quotient, and local class-lift
cardinality from the actual selected lower marked class. -/
module
public import GeneralMultibrot.ActualALRelativeUpperGap
public import GeneralMultibrot.ActualALRelativeRouteBorel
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
open GeneralMultibrot.ActualALRelativeUpperGap GeneralMultibrot.ActualALRelativeRouteBorel
open GeneralMultibrot.ActualALUpperSegmentAction GeneralMultibrot.ActualALSewnUpperDeckIslands
open GeneralMultibrot.ActualALSewnUpperSegmentFields GeneralMultibrot.ActualALSewnUpperMarkedEnds
open GeneralMultibrot.ActualALRelativeRetainedPassages
open GeneralMultibrot.ActualMonodromyQA (monodromyGroup)
open GeneralMultibrot.PrimitiveActualLocalMonodromy (commonLocal)
namespace GeneralMultibrot.ActualALRelativeDeckCount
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
local notation "Mon"=>monodromyGroup B.D.cover w₀
local notation "Dk"=>deck B.D.cover u
local notation "hProj"=>deck_projection B.D.cover u
def deckThin(σ:Mon):S₁≃ₜS₁:=restrictDeck u Yₜ (Dk σ) (hProj σ)
def deckIsl(σ:Mon):Isl Q π≃Isl Q π:=deckIslandEquiv Q π (Dk σ) (hProj σ)
theorem actual_deck_thin_coordinate(σ:Mon)(x:S₁):(deckThin A M s U B w₀ L Ar arc Z u σ x:Regular u)=Dk σ x.val:=rfl
theorem actual_deck_q(σ:Mon)(x:S₁):q₁ (deckThin A M s U B w₀ L Ar arc Z u σ x)=q₁ x:=by
  simp only [upperQ, qFrame, Function.comp_apply, deckThin, actual_restricted_deck_projection]
  rfl

theorem actual_deck_near(σ:Mon):
    ∀i x,x∈(E₁).near i→deckThin A M s U B w₀ L Ar arc Z u σ x∈(E₁).near (i.map (deckIsl A M s U B w₀ L Ar arc Z u σ)):=by
  rintro (_|I) x hx
  · change q₁ (deckThin A M s U B w₀ L Ar arc Z u σ x)∈O H Lt.Ltiny none
    rw[actual_deck_q]
    exact hx
  · change q₁ (deckThin A M s U B w₀ L Ar arc Z u σ x)∈O H Lt.Ltiny (some (phase I.1))∧
      Dk σ x.val∈Dk σ '' I.2.val
    rw[actual_deck_q]
    exact ⟨hx.1,mem_image_of_mem _ hx.2⟩

@[instance_reducible] def segAction:MulAction Mon (USeg E₁) where
  smul σ:=deckClass E₁ (deckThin A M s U B w₀ L Ar arc Z u σ) (deckIsl A M s U B w₀ L Ar arc Z u σ)
    (actual_deck_near A M s U B w₀ L Ar arc Z u Lt σ)
  one_smul:=by
    intro a
    apply deck_class_of_identity
    intro x
    exact Subtype.ext (deck_one B.D.cover u x.val)
  mul_smul:=by
    intro σ η a
    apply deck_class_comp
    intro x
    exact Subtype.ext (deck_mul B.D.cover u σ η x.val)

theorem actual_smul_reverse(σ:Mon)(a:USeg E₁):
    letI:=segAction A M s U B w₀ L Ar arc Z u Lt
    σ•reverseClass E₁ a=reverseClass E₁ (σ•a):=by
  letI:=segAction A M s U B w₀ L Ar arc Z u Lt
  exact deck_reverse_commute E₁ _ _ (actual_deck_near A M s U B w₀ L Ar arc Z u Lt σ) a

theorem actual_target_smul(σ:Mon)(a:USeg E₁):
    letI:=segAction A M s U B w₀ L Ar arc Z u Lt
    uTgt E₁ (σ•a)=(uTgt E₁ a).map (deckIsl A M s U B w₀ L Ar arc Z u σ):=by
  letI:=segAction A M s U B w₀ L Ar arc Z u Lt
  obtain ⟨a⟩:=a
  rfl

local instance hIsl:Finite (Isl Q π):=actual_island_finite Q π (projection_cover B.D.cover u) (actual_frame_projection_finite B.D w₀ u)
theorem actual_trimmed_deck_sym(σ:Mon):
    GeneralMultibrot.RouteOrder.Sym (trimmedArch A M s U B w₀ L Ar arc Z u) (Dk σ) (deckIsl A M s U B w₀ L Ar arc Z u σ):=
  ⟨actual_deck_fine_closed Q π (Dk σ) (hProj σ),actual_deck_fine_open Q π (Dk σ) (hProj σ),
    fun z=>by
      change (π (Dk σ z):ℂ)∈Z.trim.V↔(π z:ℂ)∈Z.trim.V
      rw [show π (Dk σ z) = π z from hProj σ z]⟩

theorem actual_lowerClass_src(v:USeg E₁):
    F₀ (src Hs Ls (lowerClass A M s U B w₀ L Ar arc Z u Ls Lt v))=down Q u (uSrc E₁ v):=
  actual_frame_sdown_src Q u E₁ Hs Ls f₁ (hF).1 (hF).2 F₀ hStart hFinish v
theorem actual_lowerClass_tgt(v:USeg E₁):
    (tgt Hs Ls (lowerClass A M s U B w₀ L Ar arc Z u Ls Lt v)).map F₀=(uTgt E₁ v).map (down Q u):=
  actual_frame_sdown_tgt Q u E₁ Hs Ls f₁ (hF).1 (hF).2 F₀ hStart hFinish v

variable (hneq:∀α β,α≠β→¬(arc α).Eqv (arc β))
variable (hB0:∀α,(arc α).e=some (phase (Ar.asrc α)))
variable (hB1:∀α,(arc α).f=some (phase (Ar.atgt α)))
local notation "Pr"=>proj Hs Ls H L q₀ (And.right (actual_lower_q_cover A M s U B w₀ L Ar arc Z)) arc hneq B.targetHoles.openDomain

include hB0 hB1 in
theorem actual_relative_upper_class_budget(I:Isl Q π)(α:Ar.Arc):
    {v:USeg E₁|uSrc E₁ v=I∧Pr (lowerClass A M s U B w₀ L Ar arc Z u Ls Lt v)=some α}.encard≤
      Nat.card (commonLocal B.D.cover ((Z.thin.thin.M).x I.1) ((Z.thin.thin.M).γ I.1)):=by
  let S₀:Set (USeg E₁):={v|uSrc E₁ v=I∧Pr (lowerClass A M s U B w₀ L Ar arc Z u Ls Lt v)=some α}
  change S₀.encard≤_
  rcases S₀.eq_empty_or_nonempty with hE|⟨v,hv⟩
  · rw[hE,encard_empty]
    exact bot_le
  have hA:Ar.asrc α=I.1:=by
    have he:Ar.asrc α=ov B.D w₀ M₀ (F₀ (src Hs Ls (lowerClass A M s U B w₀ L Ar arc Z u Ls Lt v))):=
      (actual_projected_seg_marks A M s U B w₀ L Ar arc Z Ls hneq hB0 hB1 _ α hv.2).1
    rw[actual_lowerClass_src A M s U B w₀ L Ar arc Z u Ls Lt,hv.1,down_over] at he
    exact he
  have he: (arc α).e=some (phase I.1):=by rw[hB0,hA]
  have hCompact(C:Set (physicalDomain (A.time.A 0).D (targetPalette A M)))(hC:IsCompact C)(i:Option (Fin p₀)):(Subtype.val '' C)ᶜ∈physicalF (A.time.A 0).D (targetPalette A M) i:=
    actual_compact_avoids_ends (hC.image continuous_subtype_val) (by rintro _ ⟨z,_,rfl⟩;exact z.property) i
  apply actual_frame_class_lift_budget Q u E₁ Hs Ls f₁ (hF).1 (hF).2 F₀ hStart hFinish H L q₀
    (actual_lower_q_cover A M s U B w₀ L Ar arc Z).2 q₁ (actual_upper_q_cover A M s U B w₀ L Ar arc Z u).1
    (actual_upper_q_commute A M s U B w₀ L Ar arc Z u)
    Subtype.val continuous_subtype_val Subtype.val_injective v₀ ?_ arc hneq B.targetHoles.openDomain hCompact
    (fun I x hx=>hx.2) ?_ I α he
  · intro x
    apply Subtype.ext
    exact (actual_qFrame_physical_push u H L cuts₀ Z.trim.radial Z.trim.originalTrimEq (actual_target_thin_regular A M s U B w₀ L Ar arc Z) x).symm
  · intro I' α' h' γ
    have he':Ar.asrc α'=I'.1:=(ZMod.finEquiv p₀).symm.injective (Option.some.inj ((hB0 α').symm.trans h'))
    rw[←he']
    exact actual_relative_target_class_low A M s U B w₀ L Ar arc Z α' hB0 γ

end GeneralMultibrot.ActualALRelativeDeckCount
