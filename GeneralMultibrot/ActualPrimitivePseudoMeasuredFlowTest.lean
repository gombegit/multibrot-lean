/- Actual selected physical target tests on lifted corrected leaves:
true proper segments and real chain-rule speed. Source-only integration. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoMeasuredFlow
public import GeneralMultibrot.ActualPrimitiveOmittedGapChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoPreparedPrefixLift
open GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular GeneralMultibrot.ActualPrimitivePseudoIndexedLift
open GeneralMultibrot.ActualPrimitivePseudoMeasuredFlow GeneralMultibrot.ActualPrimitiveFiniteRealLiftFlow
open GeneralMultibrot.ActualPrimitiveQRRectangleComposition GeneralMultibrot.ActualPrimitivePseudoSegmentLiftCard
open GeneralMultibrot.ActualPrimitiveMeasuredInclusion GeneralMultibrot.ActualPrimitivePseudoCertifiedMeasuredSource
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoCountableCharts GeneralMultibrot.ActualPrimitivePseudoIndexedLiftField
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitivePseudoLiteralProjection GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses GeneralMultibrot.ActualPrimitiveProperClassEquiv
open GeneralMultibrot.ActualPrimitiveWalkBaseData GeneralMultibrot.ActualPrimitiveWalkBaseAssembly
open GeneralMultibrot.ActualPrimitiveNormalizedLeaf GeneralMultibrot.ActualPrimitiveGapFlowLength
open GeneralMultibrot.ActualPrimitivePseudoProperLiftClasses GeneralMultibrot.ActualPrimitivePseudoProjectedNontrivial GeneralMultibrot.ActualPrimitiveUniformPhysicalTargetMetric
open GeneralMultibrot.ActualPrimitiveSelectedClassFamilyLift GeneralMultibrot.ActualPrimitiveTrimmedMarking GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
namespace GeneralMultibrot.ActualPrimitivePseudoMeasuredFlowTest
set_option maxHeartbeats 4000000
set_option Elab.async false

section ProjectFlow
variable {L S Y:Type}[MeasurableSpace L][MeasurableSpace S][MeasurableSpace Y]
variable {μ:Measure L}{AS:Measure S}{κ:ℝ≥0∞}(V:GeneralMultibrot.PrimitiveQuantitative.Flow μ AS κ)(G:S→Y)(hG:Measurable G)
include hG in
/-- Push the actual projection and its true area measure together.
This does not identify the sheet-area measure with planar area. -/
def projectedFlow:GeneralMultibrot.PrimitiveQuantitative.Flow μ (Measure.map G AS) κ where
  pos:=G∘V.pos
  speed:=V.speed
  pos_meas:=hG.comp V.pos_meas
  speed_meas:=V.speed_meas
  area_le B hB:=by
    rw [Measure.map_apply hG hB]
    exact V.area_le (G ⁻¹' B) (hB.preimage hG)
end ProjectFlow

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local instance : MeasurableSpace Q.W.data.Leaf := Q.W.data.mLeaf
local notation "F₀"=>(criticalIter d c∘φ)^[τ*p]
local notation "L₀"=>Q.W.data.Leaf
local notation "W"=>Q.W.data.W
local notation "idx₀"=>GeneralMultibrot.ActualPrimitivePseudoMeasuredSource.pseudoPrimaryIndex (τ:=τ) hd Q.e Q.W.data.start

def rawTarget : ↥(physicalDomain (((criticalIter d c∘φ)^[τ*p]) ⁻¹' U) (fun i:Fin Q.q₀=>closure (Q.e i).val))→trimmed H Q.L Q.r :=
  pseudoProjection (d:=d) (c:=c) (φ:=φ) (n:=τ*p) (trimmed H Q.L Q.r) ∘ Homeomorph.setCongr Q.he

theorem raw_target_proper:IsProperMap (rawTarget Q):=
  (actual_pseudo_projection_proper (d:=d) (c:=c) (φ:=φ) (n:=τ*p) hd (trimmed H Q.L Q.r)).comp (Homeomorph.setCongr Q.he).isProperMap

theorem actual_literal_target_admissible
    (Ex:EndExhaustion (U:=U) (K:=K) P h)(s:GenuineSegment Q.Hs Q.Ls)(α:A.Arc)
    (hSel:PseudoPrepared.projection hd C H D A b hneq Q (ActualPrimitiveSourceSegmentClasses.mk Q.Hs Q.Ls s)=some α):
    AdmissibleTarget H Q.L Q.r (E:=Q.E) (b α) (rawTarget Q∘s.path):=by
  let q:=literalMap (τ:=τ) hd H Q.L Q.r (E:=Q.E) Q.e Q.he
  have hRaw:rawProj Q.Hs Q.Ls q b s=some α:=hSel
  obtain ⟨B,hB⟩:=(rawProj_some_iff Q.Hs Q.Ls H Q.L q b hneq C.openDomain s α).1 hRaw
  have hPath:pulledPath H Q.L Q.r (E:=Q.E) (rawTarget Q∘s.path)=q∘s.path:=by
    funext t
    exact Subtype.ext rfl
  obtain ⟨B',hB'⟩:=actual_marked_path_in_class H Q.L C Ex C.openDomain (b α) B
    (pulledPath H Q.L Q.r (E:=Q.E) (rawTarget Q∘s.path)) (by rw [hPath];exact phom_symm hB)
  exact ⟨(raw_target_proper Q).comp s.proper,B',hB'⟩

def projectedLeaf (ℓ:L₀):ℝ→ℂ:=F₀∘Q.W.data.g ℓ

theorem actual_projected_leaf_derivative (ℓ:L₀)(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (projectedLeaf Q ℓ)
      (fderiv ℝ (F₀∘D.q (Q.W.coord ℓ).val.1) (planePoint ((Q.W.coord ℓ).val.2,t)) I) t:=by
  let j:Fin m:=(Q.W.coord ℓ).val.1
  let x:ℝ:=(Q.W.coord ℓ).val.2
  have hX:x∈Ioo 0 (D.X j):=
    (actual_good_horizontal_mass D.rect.nonneg Q.W.J₀ Q.W.Ebad Q.W.Em Q.W.En).2.1 (Q.W.coord ℓ).property
  have hZ:((x:ℂ)+(t:ℂ)*I)∈GeneralMultibrot.FoliatedRectangleFlow.Bx (D.X j):=GeneralMultibrot.CanonicalQuadCore.bx_pt hX ht
  have hD:DifferentiableAt ℝ F₀ (D.q j ((x:ℂ)+(t:ℂ)*I)):=
    (Q.smoothF.differentiable (by norm_num)) _
  have hQ:HasDerivAt ((F₀∘D.q j)∘fun u:ℝ=>(x:ℂ)+(u:ℂ)*I)
      (fderiv ℝ (F₀∘D.q j) ((x:ℂ)+(t:ℂ)*I) I) t:=
    actual_real_QR_rect_vertical_derivative hD ((D.rect.hol j).differentiableAt ((GeneralMultibrot.FoliatedRectangleFlow.isOpen_Bx _).mem_nhds hZ))
  rw[projectedLeaf,Q.W.leaf_eq ℓ]
  simpa only[Function.comp_def,planePoint,leaf,j,x] using hQ

theorem actual_projected_leaf_smooth (ℓ:L₀):DifferentiableOn ℝ (projectedLeaf Q ℓ) (Ioo (0:ℝ) 1):=
  fun t ht=>(actual_projected_leaf_derivative Q ℓ t ht).differentiableAt.differentiableWithinAt

theorem actual_piece_prefix (ℓ:L₀)(j:Fin ((W ℓ).n)):
    Ioo ((W ℓ).left j) ((W ℓ).right j)⊆Ioo (0:ℝ) (stop Q ℓ):=by
  have hC : ∀ j':Fin ((Q.W.cert ℓ).W.n),
      Ioo ((Q.W.cert ℓ).W.left j') ((Q.W.cert ℓ).W.right j')⊆Ioo (0:ℝ) (stop Q ℓ):=by
    intro j' t ht
    let W' := (Q.W.cert ℓ).W
    let k:=lastIdx (Q.W.cert ℓ)
    have hLast:W'.right k=stop Q ℓ:=rfl
    have hL:0<W'.left j':=(W'.bounds j').1
    have hLe:j'.val≤k.val:=by
      have hj:=j'.isLt
      change j'.val≤(Q.W.cert ℓ).W.n-1
      omega
    refine ⟨hL.trans ht.1,?_⟩
    rcases eq_or_lt_of_le hLe with he|he
    · rw [←hLast,←Fin.ext he];exact ht.2
    · rw [←hLast]
      exact ht.2.trans ((W'.order j' k he).trans_lt (W'.bounds k).2.1)
  rw [Q.W.same ℓ] at hC
  exact hC j

variable {S:Type}[TopologicalSpace S][PolishSpace S][MeasurableSpace S][BorelSpace S]
variable {F:S→↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer)}{e:ℕ}(hF:IsCoveringMap F)
variable (T:ℕ→Chart F e)(hT:∀z:↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer),∃k,z∈(T k).U)
variable {G:S→ℂ}(hG:Continuous G)(hComp:∀z:S,G z=(criticalIter d c∘φ)^[τ*p] (F z).val)
variable (hLoc:∀z:S,∃N∈𝓝 z,InjOn G N)
variable {AS:Measure S}(hA:∀B,MeasurableSet B→AS B=∫⁻ y,((B∩G⁻¹'{y}).encard:ℝ≥0∞))
theorem actual_piece_udom (ℓ:L₀×Fin e)(j:Fin ((W ℓ.1).n)):
    Ioo ((W ℓ.1).left j) ((W ℓ.1).right j)⊆udom Q ℓ:=
  fun t ht=>prefix_udom Q ℓ t (actual_piece_prefix Q ℓ.1 j ht)

include hComp in
theorem actual_projected_flow_on_domain (z₀:S)(ℓ:L₀×Fin e)(t:ℝ)(ht:t∈udom Q ℓ):
    G ((uflow Q hF T hT hG hComp hLoc hA z₀).pos (ℓ,t))=projectedLeaf Q ℓ.1 t:=by
  rw [position_on_domain Q hF T hT hG hComp hLoc hA z₀ ℓ t ht,projected_lift Q hF T hT hComp]
  rw [projectedLeaf,Q.W.leaf_eq ℓ.1]
  simp [ActualPrimitivePseudoMeasuredFlow.f,transverseCoord,ActualPrimitivePseudoLiftFlowMeasureTransport.actualUpCoord,
    ActualPrimitivePseudoLiftFlowMeasureTransport.merge,ActualPrimitiveFiniteRealLiftFlow.coord,planePoint,leaf]

include hComp in
theorem actual_projected_speed_on_domain (z₀:S)(ℓ:L₀×Fin e)(t:ℝ)(ht:t∈udom Q ℓ)(h1:t∈Ioo (0:ℝ) 1):
    (uflow Q hF T hT hG hComp hLoc hA z₀).speed (ℓ,t)=‖deriv (projectedLeaf Q ℓ.1) t‖ₑ:=by
  rw [speed_on_domain Q hF T hT hG hComp hLoc hA z₀ ℓ t ht,(actual_projected_leaf_derivative Q ℓ.1 t h1).deriv]


include hComp in
theorem actual_utest (Ex:EndExhaustion (U:=U) (K:=K) P h)(z₀:S)(α:A.Arc):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻y,ρ y^2)≤ENNReal.ofReal (A.X α+3)∧
      ∀ℓ:L₀×Fin e,∀j:Fin ((W ℓ.1).n),
        PseudoPrepared.projection hd C H D A b hneq Q (actualSeg Q.Hs Q.Ls Q.Es Q.e idx₀ Q.W.data.g W ℓ.1 j)=some α→
        1≤(uflow Q hF T hT hG hComp hLoc hA z₀).len (ρ∘G) ℓ (Ioo ((W ℓ.1).left j) ((W ℓ.1).right j)):=by
  obtain ⟨ρ,hρ,hArea,hTest⟩:=Q.target_metric α
  refine ⟨ρ,hρ,hArea,fun ℓ j hSel=>?_⟩
  let g:=walkSegment Q.Hs Q.Ls Q.Es Q.e idx₀ Q.W.data.g W ℓ.1 j
  have hSel':PseudoPrepared.projection hd C H D A b hneq Q (ActualPrimitiveSourceSegmentClasses.mk Q.Hs Q.Ls g)=some α:=by
    let V₁ : Fin ((W ℓ.1).n) → Option A.Arc := fun i=>
      PseudoPrepared.projection hd C H D A b hneq Q (ActualPrimitiveSourceSegmentClasses.mk Q.Hs Q.Ls
        (walkSegment Q.Hs Q.Ls Q.Es Q.e idx₀ Q.W.data.g W ℓ.1 i))
    have hI : index Q.e idx₀ Q.W.data.g W ℓ.1 j.val=j :=
      index_eq Q.e idx₀ Q.W.data.g W ℓ.1 j.isLt
    have h1:V₁ (index Q.e idx₀ Q.W.data.g W ℓ.1 j.val)=some α:=hSel
    exact (congrArg V₁ hI).symm.trans h1
  let β:=rawTarget Q∘g.path
  have hβ:AdmissibleTarget H Q.L Q.r (E:=Q.E) (b α) β:=actual_literal_target_admissible Q Ex g α hSel'
  let s:ℝ:=(W ℓ.1).left j
  let t:ℝ:=(W ℓ.1).right j
  have hLR:0<s∧s<t∧t<1:=(W ℓ.1).bounds j
  let q:ℝ→ℝ:=fun u=>s+u*(t-s)
  let f:ℝ→ℂ:=projectedLeaf Q ℓ.1∘q
  have hMap(u:ℝ)(hu:u∈Ioo (0:ℝ) 1):q u∈Ioo s t:=by
    dsimp [q]; exact ⟨by nlinarith [mul_pos hu.1 (sub_pos.2 hLR.2.1)],by nlinarith [mul_pos (sub_pos.2 hu.2) (sub_pos.2 hLR.2.1)]⟩
  have hDiff:∀u∈Ioo (0:ℝ) 1,HasDerivAt f (deriv f u) u:=by
    intro u hu
    have hq:Differentiable ℝ q:=by unfold q;fun_prop
    have hU:q u∈Ioo (0:ℝ) 1:=⟨hLR.1.trans (hMap u hu).1,(hMap u hu).2.trans hLR.2.2⟩
    exact (((actual_projected_leaf_derivative Q ℓ.1 (q u) hU).differentiableAt).comp u (hq u)).hasDerivAt
  have hPath:∀u:J,f u=(β u:ℂ):=by
    intro u
    change F₀ (Q.W.data.g ℓ.1 (q u))=F₀ (g.path u).val
    congr 1
    change Q.W.data.g ℓ.1 (s+(u:ℝ)*(t-s)) = ((W ℓ.1).seg j).γ ⟨u.val,u.property.1.le,u.property.2.le⟩
    exact (((W ℓ.1).seg j).eq ⟨u.val,u.property.1.le,u.property.2.le⟩).symm
  have hOne:=hTest β hβ f (deriv f) hPath hDiff
  let V':GeneralMultibrot.PrimitiveQuantitative.Flow (Q.W.data.μ.prod (Measure.count:Measure (Fin e))) (Measure.map G AS) (ENNReal.ofReal Λ):=projectedFlow (uflow Q hF T hT hG hComp hLoc hA z₀) G hG.measurable
  have hP(t':ℝ)(ht':t'∈Ioo s t):V'.pos (ℓ,t')=projectedLeaf Q ℓ.1 t':=
    actual_projected_flow_on_domain Q hF T hT hG hComp hLoc hA z₀ ℓ t' (actual_piece_udom Q ℓ j ht')
  have hSpeed(t':ℝ)(ht':t'∈Ioo s t):V'.speed (ℓ,t')=‖deriv (projectedLeaf Q ℓ.1) t'‖ₑ:=
    actual_projected_speed_on_domain Q hF T hT hG hComp hLoc hA z₀ ℓ t' (actual_piece_udom Q ℓ j ht') ⟨hLR.1.trans ht'.1,ht'.2.trans hLR.2.2⟩
  exact actual_normalized_gap_to_flow_length V' ℓ (actual_projected_leaf_smooth Q ℓ.1) hLR.1.le hLR.2.1 hLR.2.2.le subset_rfl hP hSpeed hρ hOne

end GeneralMultibrot.ActualPrimitivePseudoMeasuredFlowTest
