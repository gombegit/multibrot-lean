/- Recovery reconstruction: genuine Galois frame above the exact
cleaned escaping lower contact family. All upper vertical paths
retain the same original transverse coordinate and height. The
physical area, gradient and deck crossing coarea use those very
lifts, not a new flow or measure. -/
module
public import GeneralMultibrot.ActualALRelativeFrameEnvironment
public import GeneralMultibrot.ActualALSewnMeasuredGradient
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical unitInterval ENNReal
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
open MeasureTheory ENNReal
open GeneralMultibrot.ActualALRelativeLowerCount GeneralMultibrot.ActualALRelativeOmittedMetric
open GeneralMultibrot.ActualALRetainedReadouts GeneralMultibrot.ActualALRawContactRead
open GeneralMultibrot.ActualALRetainedBorelRegistry GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
open GeneralMultibrot.ActualALSewnLiteralBase GeneralMultibrot.PrimitiveWalkLossFull
open GeneralMultibrot.ActualALPartialLeafSmooth GeneralMultibrot.ActualALEscapingPartialFlow
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.RouteOrder GeneralMultibrot.ActualPrimitivePhysicalGapPaths
open GeneralMultibrot.ActualALRelativeLowerMeasured GeneralMultibrot.ActualALRelativeLowerBorel
open GeneralMultibrot.ActualALIndexedEscapeWindows GeneralMultibrot.ActualALIndexedPartialLift
open GeneralMultibrot.ActualALEscapeCleanLabels GeneralMultibrot.ActualALMeasuredContactFamily
open GeneralMultibrot.ActualALEscapeWindowRegistry GeneralMultibrot.ActualALContactStrata
open GeneralMultibrot.ActualALWindowCutChoice GeneralMultibrot.ActualALCompactContactRegistry
open GeneralMultibrot.ActualDLMaximalInitialLift GeneralMultibrot.ActualPrimitiveThinSystem
open GeneralMultibrot.ActualALRelativeEscapeContactProvider
open GeneralMultibrot.ActualALRelativeFrameEnvironment GeneralMultibrot.ActualALSewnMeasuredUpperFlow
open GeneralMultibrot.ActualALSewnMeasuredGradient GeneralMultibrot.ActualALSewnFrameMeasure
open GeneralMultibrot.ActualALSewnFrameAtlas GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.ActualMonodromyQA
open GeneralMultibrot.PrimitiveCountablePhysicalCoverCharts
open GeneralMultibrot.ActualPrimitiveFiniteLiftFlow GeneralMultibrot.ActualPrimitiveLiftFlowMeasureTransport
namespace GeneralMultibrot.ActualALRelativeMeasuredFrame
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
local notation "Xₜ"=>sourceThin A M s U B w₀ L Ar arc Z
local notation "Vₜ"=>sourceOuter A M s U B w₀ L Ar arc Z
local notation "Kₜ"=>sourceHoles A M s U B w₀ L Ar arc Z
local notation "q₀"=>lowerQ A M s U B w₀ L Ar arc Z
local notation "Q"=>Z.trim.collars
local notation "v₀"=>targetPush A M s U B w₀ L Ar arc Z
local notation "J₀"=>sourceInclude A M s U B w₀ L Ar arc Z

local notation "Hs"=>Z.trim.bundle.S
local notation "Exs"=>Z.trim.bundle.Ex
local notation "F₀"=>Z.thin.F
local notation "Aₜ"=>Z.trim.bundle.arch
variable (Ls:LowSystem Z.trim.bundle.S)
variable (hneq:∀α β,α≠β→¬(arc α).Eqv (arc β))
variable (hB0:∀α,(arc α).e=some (phase (Ar.asrc α)))
variable (hB1:∀α,(arc α).f=some (phase (Ar.atgt α)))
local notation "Pr"=>proj Hs Ls H L q₀
  (And.right (actual_lower_q_cover A M s U B w₀ L Ar arc Z)) arc hneq B.targetHoles.openDomain

local notation "Prim"=>range (primaryIndex A M s U B w₀ L Ar arc Z)

local notation "Pprim"=>Finset.univ.image (primaryIndex A M s U B w₀ L Ar arc Z)
variable {m:ℕ}{X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}
variable {ι:ℂ→ℂ}
variable (Lift:∀i,MarkedInitialLift (X i) (q i) ι (A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).D)
variable (hInj:∀i,InjOn (q i) (Bx (X i)))
variable (hDis:∀i j,i≠j→Disjoint (q i '' Bx (X i)) (q j '' Bx (X j)))
variable {Bad:Set (Fin m×ℝ)}(hBad:MeasurableSet Bad)
variable (hMax:∀ℓ∈Bad,∃τ:ℝ,0<τ∧τ≤1∧fiber (Lift ℓ.1) ℓ.2=Ioo 0 τ∧
  ∀C:Set ℂ,IsCompact C→C⊆(A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).D→∀ᶠ t:ℝ in 𝓝[<] τ,vertical (Lift ℓ.1) ℓ.2 t∉C)
variable (hStart:∀ℓ∈Bad,∃ε>0,∀t∈Ioo (0:ℝ) ε,∃i:ZMod (towerPeriod 1 T'.relative (level+1)),
  vertical (Lift ℓ.1) ℓ.2 t∈openDisk B.D w₀ (Z.thin.thin.M) (dk B.D w₀ (Z.thin.thin.M) i ((Z.thin.thin.M).primary i)))
local notation "Ωₜ"=>ActualALIndexedPartialLift.Ω (E:=Xₜ) Lift
local notation "φₜ"=>ActualALIndexedPartialLift.srcMap (E:=Xₜ) Lift

variable (C₁:EscapeContactData A M s U B w₀ L Ar arc Z Ls Lift (Bad:=Bad))
local notation "S₀"=>C₁.S₀
local notation "μ"=>Measure.comap (Subtype.val:S₀→Fin m×ℝ) (lm X)
attribute [local instance] GeneralMultibrot.ActualALRelativeFrameEnvironment.targetLPC
variable {n:ℕ}(u:Fin (n+1)≃Sheet w₀)
local notation "π"=>GeneralMultibrot.PrimitiveActualGaloisFactor.projection u
local notation "E₁"=>source U.R
local notation "F₁"=>factor u
local notation "S₁"=>Regular u
local notation "fdeg"=>facDegree B.D w₀ u
local notation "μu"=>Measure.prod μ (Measure.count:Measure (Fin fdeg))
local instance actualFrameMeas:MeasurableSpace S₁:=borel _
local instance actualFrameBorel:BorelSpace S₁:=⟨rfl⟩

include B in
theorem actual_sewn_regular_deriv(z:E₁):deriv U.R.G z.val≠0:=by
  obtain ⟨E,hz,hE⟩:=B.D.cover.isLocalHomeomorph z
  let O:Set ℂ:=Subtype.val '' E.source
  have hOo:IsOpen O:=B.D.sourceOpen.isOpenEmbedding_subtypeVal.isOpenMap E.source E.open_source
  have hSub:O⊆(A.time.A (s*p₀)).D:=by rintro x ⟨v,hv,rfl⟩;exact v.property.1
  have hI:InjOn U.R.G O:=by
    rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ he
    have hEq:proj U.R v=proj U.R w:=Subtype.ext he
    rw[hE] at hEq
    exact congrArg Subtype.val (E.injOn hv hw hEq)
  exact TauCeti.deriv_ne_zero_of_injOn (U.R.diff.mono hSub) hOo hI ⟨z,hz,rfl⟩

include B in
theorem actual_frame_projection_local:
    ∀z:S₁,∃O∈𝓝 z,InjOn (physicalProjection w₀ u) O:=by
  intro z
  obtain ⟨E,hz,hE⟩:=(projection_cover B.D.cover u).isLocalHomeomorph z
  refine ⟨E.source,E.open_source.mem_nhds hz,?_⟩
  intro v hv w hw he
  apply E.injOn hv hw
  rw[←hE]
  exact Subtype.ext he

include hMax in
/-- A retained original positive height and all earlier positive
heights lie in the same regular joint partial lift domain. -/
theorem actual_contact_window_in_udom(ℓ:S₀×Fin fdeg){t:ℝ}
    (ht:t∈Icc (C₁.C.t 0 ℓ.1) (C₁.C.t (C₁.C.N ℓ.1) ℓ.1)):
    t∈udom (E:=E₁) Lift ℓ:=by
  obtain ⟨τ,hτ,hτ₁,hF,hEsc⟩:=hMax ℓ.1.val (C₁.sub ℓ.1.property)
  have hT:linePt ℓ.1.val.2 t∈(Lift ℓ.1.val.1).Good:=C₁.good ℓ.1 t ht
  have ht':t∈Ioo 0 τ:=by rw [←hF];exact hT
  apply actual_true_prefix Lift ℓ.1.val.1 ht'.1
  · intro v hv
    change v∈fiber (Lift ℓ.1.val.1) ℓ.1.val.2
    rw[hF]
    exact ⟨hv.1,hv.2.trans_lt ht'.2⟩
  · intro v hv
    apply C₁.regular ℓ.1 v
    change v∈fiber (Lift ℓ.1.val.1) ℓ.1.val.2
    rw[hF]
    exact ⟨hv.1,hv.2.trans_lt ht'.2⟩

structure MeasuredFrame where
  AS:Measure S₁
  areaEq:∀V,MeasurableSet V→AS V=∫⁻z:ℂ,((V∩physicalProjection w₀ u ⁻¹'{z}).encard:ℝ≥0∞)
  flow:PrimitiveQuantitative.Flow μu AS (ENNReal.ofReal (1:ℝ))
  dom:(S₀×Fin fdeg)→Set ℝ
  domEq:dom=udom (E:=E₁) Lift
  inj:InjOn flow.pos {z|z.2∈dom z.1}
  window:∀ℓ,Icc (C₁.C.t 0 ℓ.1) (C₁.C.t (C₁.C.N ℓ.1) ℓ.1)⊆dom ℓ
  cont:∀ℓ,ContinuousOn (fun t=>flow.pos (ℓ,t)) (dom ℓ)
  pos:∀ℓ t,t∈dom ℓ→((F₁ (flow.pos (ℓ,t))):ℂ)=vertical (Lift ℓ.1.val.1) ℓ.1.val.2 t
  speed:∀ℓ t,t∈dom ℓ→flow.speed (ℓ,t)=‖deriv (U.R.G∘(Lift ℓ.1.val.1).endpoint) (linePt ℓ.1.val.2 t)‖ₑ
  grad:Set (S₀×Fin fdeg)→S₁→ℝ≥0∞
  grad_meas:∀V,MeasurableSet V→Measurable (grad V)
  grad_energy:∀V,MeasurableSet V→∫⁻z,(grad V z)^2 ∂AS≤μu V
  coarea:∀A B,MeasurableSet A→MeasurableSet B→∀γ:S₁≃ₜS₁,
    (∀z,physicalProjection w₀ u (γ z)=physicalProjection w₀ u z)→
    ((μu).prod μu) {z|z.1∈A∧z.2∈B∧∃t∈dom z.1,∃v∈dom z.2,flow.pos (z.1,t)=γ (flow.pos (z.2,v))}≤
      ∫⁻z,grad A z*grad B (γ.symm z) ∂AS

include hInj hDis hMax in
theorem actual_measured_frame:Nonempty (MeasuredFrame A M s U B w₀ L Ar arc Z Ls Lift C₁ u):=by
  letI:PolishSpace S₁:=actual_frame_polish B.D w₀ u
  obtain ⟨AS,hA⟩:=actual_frame_physical_area B.D w₀ u
  obtain ⟨T,hT⟩:=actual_countable_factor_charts B.D w₀ u
  let η:Fin (m*fdeg)≃Fin m×Fin fdeg:=finProdFinEquiv.symm
  let z₀:S₁:=(baseRegEquiv B.D.cover u 1).val
  let hCov: IsCoveringMap F₁:=(actual_frame_factor_cover B.D w₀ u).2
  have hG:DifferentiableOn ℂ U.R.G E₁:=U.R.diff.mono inter_subset_left
  have hπ(z:S₁):physicalProjection w₀ u z=U.R.G (F₁ z):=(congrArg Subtype.val (projection_factor u z)).symm
  have hπc:Continuous (physicalProjection w₀ u):=continuous_subtype_val.comp (projection_cover B.D.cover u).continuous
  let hLoc:=actual_frame_projection_local A M s U B w₀ u
  let hReg:=actual_sewn_regular_deriv A M s U B
  let G₀:=upperFlow Lift B.D.sourceOpen hCov T hT η hG (physicalProjection w₀ u) hπ hπc hLoc hA hInj hDis C₁.measurable z₀
  let G:PrimitiveQuantitative.Flow μu AS (ENNReal.ofReal (1:ℝ)):=
    ⟨G₀.pos,G₀.speed,G₀.pos_meas,G₀.speed_meas,by simpa using G₀.area_le⟩
  let ρ:=ugrad (J:=S₀) Lift hCov T hT η (G:=U.R.G) z₀
  refine ⟨⟨AS,hA,G,udom (E:=E₁) Lift,rfl,?_,
    fun ℓ t ht=>actual_contact_window_in_udom A M s U B w₀ L Ar arc Z Ls Lift hMax C₁ u ℓ ht,
    fun ℓ=>actual_up_vertical_continuous Lift B.D.sourceOpen hCov T hT η hG (physicalProjection w₀ u) hπ hπc hLoc hA hInj hDis C₁.measurable z₀ ℓ,
    fun ℓ t ht=>actual_up_projection Lift B.D.sourceOpen hCov T hT η hG (physicalProjection w₀ u) hπ hπc hLoc hA hInj hDis C₁.measurable z₀ ℓ t ht,
    fun ℓ t ht=>actual_up_speed Lift B.D.sourceOpen hCov T hT η hG (physicalProjection w₀ u) hπ hπc hLoc hA hInj hDis C₁.measurable z₀ ℓ t ht,
    ρ,?_,?_,?_⟩⟩
  · intro a ha b hb he
    let qa:upDomain (E:=E₁) Lift η:=
      ⟨(actualUpCoord η (Equiv.refl S₀) (a).1,(a).2),(actual_up_domain_iff Lift η (a).1 (a).2).2 ha⟩
    let qb:upDomain (E:=E₁) Lift η:=
      ⟨(actualUpCoord η (Equiv.refl S₀) b.1,b.2),(actual_up_domain_iff Lift η b.1 b.2).2 hb⟩
    have hEq:upLift Lift hCov T hT η qa=upLift Lift hCov T hT η qb:=by
      change ActualPrimitiveFiniteLiftFlow.pos (upLift Lift hCov T hT η) z₀ qa.val=
        ActualPrimitiveFiniteLiftFlow.pos (upLift Lift hCov T hT η) z₀ qb.val at he
      rw[ActualPrimitiveFiniteLiftFlow.pos,dif_pos qa.property,ActualPrimitiveFiniteLiftFlow.pos,dif_pos qb.property] at he
      exact he
    have hEq':qa.val=qb.val:=congrArg Subtype.val ((actual_up_lift_injective Lift hCov T hT η hInj hDis) hEq)
    have hSnd:=congrArg Prod.snd hEq'
    exact Prod.ext ((actual_coordinate_embed (J:=S₀) η C₁.measurable).injective (congrArg Prod.fst hEq')) hSnd
  · intro V hV
    exact (actual_ugrad_energy Lift B.D.sourceOpen hCov T hT η hG (physicalProjection w₀ u) hπ hπc hLoc hReg hA hInj hDis C₁.measurable z₀ V hV).1
  · intro V hV
    exact (actual_ugrad_energy Lift B.D.sourceOpen hCov T hT η hG (physicalProjection w₀ u) hπ hπc hLoc hReg hA hInj hDis C₁.measurable z₀ V hV).2
  · intro A' B' hA' hB' γ hγ
    exact actual_ugrad_coarea Lift B.D.sourceOpen hCov T hT η hG (physicalProjection w₀ u) hπ hπc hLoc hReg hA hInj hDis C₁.measurable z₀ A' B' hA' hB' γ hγ
end GeneralMultibrot.ActualALRelativeMeasuredFrame
