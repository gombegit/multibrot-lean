/- Recovery reconstruction: upper selected canonical-class unit
metric on the actual base plane of the relative Galois flow. A
single uniform finite-support cutoff is chosen BEFORE trimming;
each selected lower proper gap gives its literal radial target
projection and the same original heights. -/
module
public import GeneralMultibrot.ActualALRelativeMeasuredFrame
public import GeneralMultibrot.ActualALSelectedUpperMetric
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical unitInterval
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
open scoped ENNReal
open GeneralMultibrot.ActualALRelativeMeasuredFrame GeneralMultibrot.ActualALRelativeEscapeContactProvider
open GeneralMultibrot.ActualALRelativeLowerMeasured GeneralMultibrot.ActualALSelectedUpperMetric
open GeneralMultibrot.ActualPrimitiveUniformPhysicalTargetMetric GeneralMultibrot.ActualPrimitiveTrimmedMarking
open GeneralMultibrot.ActualPrimitiveCanonicalHomotopyIff GeneralMultibrot.ActualPrimitiveProperClassEquiv
open GeneralMultibrot.ActualALRetainedReadouts GeneralMultibrot.ActualALRawContactRead
open GeneralMultibrot.ActualALSewnFrameMeasure GeneralMultibrot.ActualALSewnFrameAtlas
open GeneralMultibrot.PrimitiveActualGaloisFactor GeneralMultibrot.PrimitiveActualGaloisAction
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.ActualPrimitiveThinSystem
open GeneralMultibrot.ActualPrimitiveCanonicalRetainedLeaf
namespace GeneralMultibrot.ActualALRelativeUpperMetric
open GeneralMultibrot.ActualALPartialLeafSmooth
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

variable (hWt:∀α,Ar.X α=(arc α).wid-2)
section
variable {A M}
def η(α:Ar.Arc):ℝ:=min (1/8) (1/(8*((arc α).wid+1)))
include hWt in
theorem actual_upper_eta(α:Ar.Arc):0<η Ar arc α∧η Ar arc α+η Ar arc α<1∧
    2*(η Ar arc α+η Ar arc α)*((arc α).wid+1)≤1:=by
  have hw:0<(arc α).wid+1:=by linarith[Ar.X_nonneg α,hWt α]
  have he:η Ar arc α≤1/8:=min_le_left _ _
  have hη:η Ar arc α≤1/(8*((arc α).wid+1)):=min_le_right _ _
  have hBound:η Ar arc α*(8*((arc α).wid+1))≤1:=(le_div_iff₀ (by positivity:0<8*((arc α).wid+1))).1 hη
  exact ⟨lt_min (by norm_num) (by positivity),by linarith,by nlinarith⟩

include hWt in
theorem actual_uniform_upper_cutoff:
    ∃ρ>0,∀α:Ar.Arc,ρ≤η Ar arc α*(M.marked.B.S).h (arc α).e∧
      ρ≤η Ar arc α*(M.marked.B.S).h (arc α).f:=by
  obtain ⟨ρ,hρ,hR⟩:=GeneralMultibrot.ActualPrimitiveFiniteFarCutoff.actual_common_positive_height
    (fun α:Ar.Arc=>min (η Ar arc α*(M.marked.B.S).h (arc α).e)
      (η Ar arc α*(M.marked.B.S).h (arc α).f))
    (fun α=>lt_min (mul_pos (actual_upper_eta Ar arc hWt α).1 ((M.marked.B.S).S.pos _))
      (mul_pos (actual_upper_eta Ar arc hWt α).1 ((M.marked.B.S).S.pos _)))
  exact ⟨ρ,hρ,fun α=>⟨(hR α).trans (min_le_left _ _),(hR α).trans (min_le_right _ _)⟩⟩

end

variable (hCut:∀α:Ar.Arc,Z.cutUpper≤η Ar arc α*(M.marked.B.S).h (arc α).e∧
    Z.cutUpper≤η Ar arc α*(M.marked.B.S).h (arc α).f)
local notation "Hs"=>Z.trim.bundle.S
local notation "Exs"=>Z.trim.bundle.Ex
variable (Ls:LowSystem Z.trim.bundle.S)
variable (hneq:∀α β,α≠β→¬(arc α).Eqv (arc β))
local notation "Pr"=>proj Hs Ls H L q₀
  (And.right (actual_lower_q_cover A M s U B w₀ L Ar arc Z)) arc hneq B.targetHoles.openDomain
variable {m:ℕ}{X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}
variable {ι:ℂ→ℂ}
variable (Lift:∀i,MarkedInitialLift (X i) (q i) ι (A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).D)
variable {Bad:Set (Fin m×ℝ)}
variable (C₁:EscapeContactData A M s U B w₀ L Ar arc Z Ls Lift (Bad:=Bad))
local notation "S₀"=>C₁.S₀
local notation "W₀"=>C₁.W.W
attribute [local instance] GeneralMultibrot.ActualALRelativeFrameEnvironment.targetLPC
variable {n:ℕ}(u:Fin (n+1)≃Sheet w₀)
local notation "S₁"=>Regular u
local notation "fd"=>facDegree B.D w₀ u
local instance frameMeas:MeasurableSpace S₁:=borel _
local instance frameBorel:BorelSpace S₁:=⟨rfl⟩
variable (F:MeasuredFrame A M s U B w₀ L Ar arc Z Ls Lift C₁ u)
variable (Rec₀:∀α,Rec (arc α))

theorem actual_raw_target_admissible(β:GenuineSegment Hs Ls)(α:Ar.Arc)
    (hα:Pr (mk Hs Ls β)=some α):
    AdmissibleTarget H L a (E:=Z.trim.radial) (arc α)
      (physicalTrimMap A M s U B w₀ L Ar arc Z∘β.path):=by
  obtain ⟨M₁,hM₁⟩:=(rawProj_some_iff Hs Ls H L q₀ arc hneq B.targetHoles.openDomain β α).1 hα
  have hEq:pulledPath H L a (E:=Z.trim.radial)
      (physicalTrimMap A M s U B w₀ L Ar arc Z∘β.path)=q₀∘β.path:=by
    funext t
    exact Subtype.ext rfl
  unfold AdmissibleTarget
  rw[hEq]
  exact ⟨(actual_physical_trim_map_cover A M s U B w₀ L Ar arc Z).2.comp β.proper,
    GeneralMultibrot.ActualPrimitiveSelectedClassFamilyLift.actual_marked_path_in_class H L B.targetHoles (M.marked.B.S).exhaust B.targetHoles.openDomain (arc α) M₁ _
      (phom_symm hM₁)⟩

include hWt hCut Rec₀ in
theorem actual_relative_upper_selected_metric(α:Ar.Arc):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2)≤ENNReal.ofReal (Ar.X α+3)∧
      ∀ℓ:S₀×Fin fd,∀j,j<(W₀ ℓ.1).n→Pr (seg C₁.W ℓ.1 j)=some α→
        1≤F.flow.len (ρ∘physicalProjection w₀ u) ℓ (piece C₁.W ℓ.1 j):=by
  have hEta:=actual_upper_eta Ar arc hWt α
  have hC0:a (arc α).e<η Ar arc α*(M.marked.B.S).h (arc α).e:=
    (Z.fullUpper _).trans_le (hCut α).1
  have hC1:a (arc α).f<η Ar arc α*(M.marked.B.S).h (arc α).f:=
    (Z.fullUpper _).trans_le (hCut α).2
  let G:PrimitiveQuantitative.Flow _ F.AS 1:=⟨F.flow.pos,F.flow.speed,F.flow.pos_meas,F.flow.speed_meas,by simpa using F.flow.area_le⟩
  obtain ⟨ρ,hρ,hArea,hTest⟩:=actual_selected_upper_metric H L B.targetHoles (M.marked.B.S).exhaust a
    (fun e=>⟨(Z.fullPositive e).le,Z.fullHalf e⟩)
    (fun C hC hSub=>actual_compact_avoids_ends hC hSub) Z.trim.radialForward Z.trim.radialInverse
    G (physicalProjection w₀ u) (arc α) (Rec₀ α) (η Ar arc α) hC0 hC1 hEta.2.1 hEta.2.2
  have he:(arc α).wid+1=Ar.X α+3:=by linarith[hWt α]
  refine ⟨ρ,hρ,he ▸ hArea,?_⟩
  intro ℓ j hj hSel
  let j':Fin (W₀ ℓ.1).n:=⟨j,hj⟩
  let a':ℝ:=(W₀ ℓ.1).left j'
  let b':ℝ:=(W₀ ℓ.1).right j'
  let β:GenuineSegment Hs Ls:=ActualALRetainedReadouts.segment Z.trim.bundle.arch Hs Ls Exs C₁.C
    (ActualALIndexedPartialLift.Ω (E:=Xₜ) Lift) (ActualALIndexedPartialLift.srcMap (E:=Xₜ) Lift) C₁.R
    (range (primaryIndex A M s U B w₀ L Ar arc Z)) _ C₁.W ℓ.1 j'
  have hSel':Pr (mk Hs Ls β)=some α:=by rw[seg,gapIndex_eq C₁.W ℓ.1 j hj] at hSel;exact hSel
  let g:ℝ→ℂ:=U.R.G∘vertical (Lift ℓ.1.val.1) ℓ.1.val.2
  have hab:a'<b':=((W₀ ℓ.1).bounds j').2.1
  have hW:Icc a' b'⊆Icc (C₁.C.t 0 ℓ.1) (C₁.C.t (C₁.C.N ℓ.1) ℓ.1):=by
    apply Icc_subset_Icc
    · rw[show a'=C₁.C.t (C₁.W.ix ℓ.1 j') ℓ.1 from C₁.W.left ℓ.1 j']
      exact (C₁.C.order ℓ.1).monotoneOn (Nat.zero_le _) (C₁.W.ix ℓ.1 j').isLt.le (Nat.zero_le _)
    · rw[show b'=C₁.C.t ((C₁.W.ix ℓ.1 j':ℕ)+1) ℓ.1 from C₁.W.right ℓ.1 j']
      exact (C₁.C.order ℓ.1).monotoneOn (C₁.W.ix ℓ.1 j').isLt (mem_Iic.mpr le_rfl) (C₁.W.ix ℓ.1 j').isLt
  have hg:∀t∈Ioo a' b',linePt ℓ.1.val.2 t∈(Lift ℓ.1.val.1).Good:=fun t ht=>C₁.good ℓ.1 t (hW (Ioo_subset_Icc_self ht))
  have hdom:∀t∈Ioo a' b',t∈F.dom ℓ:=fun t ht=>F.window ℓ (hW (Ioo_subset_Icc_self ht))
  have hDiff:∀t∈Ioo a' b',HasDerivAt g
      (deriv (U.R.G∘(Lift ℓ.1.val.1).endpoint) (linePt ℓ.1.val.2 t)*Complex.I) t:=by
    intro t ht
    have hO:=(Lift ℓ.1.val.1).actual_partial_lift_open_holomorphic
    have hD:DifferentiableAt ℂ (U.R.G∘(Lift ℓ.1.val.1).endpoint) (linePt ℓ.1.val.2 t):=
      (U.R.diff.differentiableAt ((A.time.A (s*p₀)).Dopen.mem_nhds ((Lift ℓ.1.val.1).endpoint_maps_eq (hg t ht)).1)).comp _
        (hO.2.2.1.differentiableAt (hO.1.mem_nhds (hg t ht)))
    have hLine:HasDerivAt (linePt ℓ.1.val.2) Complex.I t:=by
      change HasDerivAt (fun v:ℝ=>(ℓ.1.val.2:ℂ)+(v:ℂ)*Complex.I) Complex.I t
      simpa using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=t)).mul_const Complex.I).const_add (ℓ.1.val.2:ℂ)
    simpa only[smul_eq_mul,mul_comm,vertical,Function.comp_def,g] using hD.hasDerivAt.scomp t hLine
  let O:Occurrence H L a G (physicalProjection w₀ u) (E:=Z.trim.radial) (arc α):={
    leaf:=ℓ
    left:=a'
    right:=b'
    lr:=hab
    g:=g
    diff:=fun t ht=>(hDiff t ht).differentiableAt.differentiableWithinAt
    β:=physicalTrimMap A M s U B w₀ L Ar arc Z∘β.path
    marked:=actual_raw_target_admissible A M s U B w₀ L Ar arc Z Ls hneq β α hSel'
    literal:=by
      intro t
      change U.R.G (((W₀ ℓ.1).seg j').γ (toClosed t))=_
      rw[((W₀ ℓ.1).seg j').eq]
      exact congrArg U.R.G (congrFun (C₁.gEq ℓ.1) _)
    pos:=fun t ht=>by
      exact congrArg U.R.G (F.pos ℓ t (hdom t ht))
    speed:=fun t ht=>by
      change F.flow.speed (ℓ,t)=_
      rw[F.speed ℓ t (hdom t ht),(hDiff t ht).deriv,enorm_mul,
        show ‖Complex.I‖ₑ=1 by rw[←ofReal_norm,Complex.norm_I,ENNReal.ofReal_one],mul_one]}
  have hL:=hTest O
  simpa only[piece,dif_pos hj,O,G,a',b',j',PrimitiveQuantitative.Flow.len] using hL
end GeneralMultibrot.ActualALRelativeUpperMetric
