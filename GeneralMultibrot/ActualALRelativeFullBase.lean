/- Literal lower measured Base from the same escape-contact registry. Independent of the upper Galois Cover. Recovery source awaiting fresh validation. -/
module
public import GeneralMultibrot.ActualALRelativeLowerBorel
public import GeneralMultibrot.ActualALRelativeEscapeContactProvider
public import GeneralMultibrot.ActualALEscapingPartialFlow
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical unitInterval ENNReal Finset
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
open GeneralMultibrot.ActualALRelativeLowerMeasured
namespace GeneralMultibrot.ActualALRelativeFullBase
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

local notation "Hs"=>Z.trim.bundle.S
local notation "Exs"=>Z.trim.bundle.Ex
local notation "F₀"=>Z.thin.F
variable (Ls:LowSystem Z.trim.bundle.S)
variable (hneq:∀α β,α≠β→¬(arc α).Eqv (arc β))
variable (hB0:∀α,(arc α).e=some (phase (Ar.asrc α)))
variable (hB1:∀α,(arc α).f=some (phase (Ar.atgt α)))
local notation "Pr"=>proj Hs Ls H L q₀
  (And.right (actual_lower_q_cover A M s U B w₀ L Ar arc Z)) arc hneq B.targetHoles.openDomain
variable {m:ℕ}{X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}
variable {ι:ℂ→ℂ}
variable (Lift:∀i,MarkedInitialLift (X i) (q i) ι (A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).D)
variable {Bad:Set (Fin m×ℝ)}
open GeneralMultibrot.ActualALRelativeEscapeContactProvider
variable (C₁:EscapeContactData A M s U B w₀ L Ar arc Z Ls Lift (Bad:=Bad))
local notation "S₀"=>C₁.S₀
local notation "W₀"=>C₁.W.W
local notation "As"=>Z.trim.bundle.arch
local notation "Prim"=>range (primaryIndex A M s U B w₀ L Ar arc Z)
local notation "Ω₀"=>ActualALIndexedPartialLift.Ω (E:=Xₜ) Lift
local notation "φ₀"=>ActualALIndexedPartialLift.srcMap (E:=Xₜ) Lift
local notation "μ"=>Measure.comap (Subtype.val:S₀→Fin m×ℝ) (lm X)
open GeneralMultibrot.ActualALRelativeLowerBorel
open GeneralMultibrot.ActualALSewnLiteralBase GeneralMultibrot.PrimitiveWalkLossFull
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.ActualALIndexedPartialLift
open GeneralMultibrot.ActualALRetainedBorelRegistry
local instance actualFiniteMeasure:IsFiniteMeasure μ:=(actual_escaping_flow_measure (X:=X) C₁.measurable).1

structure LowerFlow where
  F:PrimitiveQuantitative.Flow μ (volume.restrict (A.time.A (s*p₀)).D) (ENNReal.ofReal (1:ℝ))
  pos:∀ℓ:S₀,∀t:ℝ,linePt ℓ.val.2 t∈(Lift ℓ.val.1).Good→F.pos (ℓ,t)=(Lift ℓ.val.1).endpoint (linePt ℓ.val.2 t)
  speed:∀ℓ:S₀,∀t:ℝ,linePt ℓ.val.2 t∈(Lift ℓ.val.1).Good→F.speed (ℓ,t)=‖deriv (Lift ℓ.val.1).endpoint (linePt ℓ.val.2 t)‖ₑ

theorem actual_lower_flow_exists
    (hInj:∀i,InjOn (q i) (Bx (X i)))
    (hDis:∀i k,i≠k→Disjoint (q i '' Bx (X i)) (q k '' Bx (X k))):
    Nonempty (LowerFlow A M s U B w₀ L Ar arc Z Ls Lift C₁):=by
  obtain ⟨F,hPos,hSpeed,_⟩:=actual_escaping_unit_flow Lift (A.time.A (s*p₀)).Dopen hInj hDis C₁.measurable
  let F':PrimitiveQuantitative.Flow μ (volume.restrict (A.time.A (s*p₀)).D) (ENNReal.ofReal (1:ℝ)):=
    ⟨F.pos,F.speed,F.pos_meas,F.speed_meas,by simpa using F.area_le⟩
  exact ⟨⟨F',hPos,hSpeed⟩⟩

variable (F₀':LowerFlow A M s U B w₀ L Ar arc Z Ls Lift C₁)
variable (hCount:∀k:Fin U.P.m,∀α:Ar.Arc,
  Ar.asrc α=ov B.D w₀ (Z.thin.thin.M) ((Z.thin.F) k)→
  {v:Seg (Z.trim.bundle.S) Ls | src (Z.trim.bundle.S) Ls v=k∧(proj (Z.trim.bundle.S) Ls (M.marked.B.S.S) L (lowerQ A M s U B w₀ L Ar arc Z)
    (actual_lower_q_cover A M s U B w₀ L Ar arc Z).2 arc hneq B.targetHoles.openDomain) v=some α}.encard≤deg B.D w₀ (Z.thin.thin.M) ((Z.thin.F) k))
variable {Dmax:ℕ}(hD:d^s≤Dmax)
def lowerGeometry:ActualLeafGeometry B.D w₀ M₀ Ar:=
  actual_relative_leaf_geometry A M s U B w₀ L Ar arc Z Ls hneq hB0 hB1 Lift
    C₁.start C₁.C Ω₀ φ₀ C₁.R C₁.W F₀'.F C₁.gEq C₁.good F₀'.pos F₀'.speed
    (actual_escaping_flow_measure (X:=X) C₁.measurable).2.1 hCount

def lowerBase:Base p₀ s Dmax 1 w Wout 53:=
  actual_base B.D w₀ M₀ Ar hD (lowerGeometry A M s U B w₀ L Ar arc Z Ls hneq hB0 hB1 Lift C₁ F₀' hCount)
local notation "BB"=>lowerBase A M s U B w₀ L Ar arc Z Ls hneq hB0 hB1 Lift C₁ F₀' hCount hD

theorem actual_lower_base_mass:(BB).μ univ=lm X Bad:=
  (actual_escaping_flow_measure (X:=X) C₁.measurable).2.2.trans C₁.mass
theorem actual_lower_base_escapes(ℓ:(BB).Leaf):(BB).sTgt ((BB).seg ℓ ((BB).slen ℓ-1))=none:=by
  let n:ℕ:=(W₀ ℓ).n-1
  have hN:n<(W₀ ℓ).n:=by have:=(W₀ ℓ).pos;omega
  change (tgt Hs Ls (seg C₁.W ℓ n)).map F₀=none
  rw[actual_seg_tgt C₁.W ℓ n hN]
  exact congrArg (Option.map F₀) (C₁.W.out ℓ)

theorem actual_lower_base_long_meas(k:ℕ)(f:ℕ→ℝ):MeasurableSet ((BB).Long k f):=by
  change MeasurableSet {ℓ:S₀|¬(∃n<(W₀ ℓ).n,
    #(met (vis (F₀∘src Hs Ls) (fun v=>(tgt Hs Ls v).map F₀) (seg C₁.W ℓ)) n)≤k∧
    ¬∃α:Ar.Arc,Pr (seg C₁.W ℓ n)=some α∧
      f #(met (vis (F₀∘src Hs Ls) (fun v=>(tgt Hs Ls v).map F₀) (seg C₁.W ℓ)) n)*w≤Ar.X α)∧
    ∃n≤(W₀ ℓ).n,k+1≤#(met (vis (F₀∘src Hs Ls) (fun v=>(tgt Hs Ls v).map F₀) (seg C₁.W ℓ)) n)}
  exact actual_relative_long_meas A M s U B w₀ L Ar arc Z Ls hneq C₁.start C₁.C Ω₀ φ₀ C₁.R C₁.W
    (ActualALIndexedPartialLift.actual_omega_open Lift Z.trim.bundle.holes.openDomain) k f

end GeneralMultibrot.ActualALRelativeFullBase
