/- Consolidated previously unbuilt actual physical Cover Flow and length-test components. Exact originals SHA-archived. -/
module
public import GeneralMultibrot.ActualPrimitiveIndexedLift
public import GeneralMultibrot.ActualPrimitiveLiftFlowMechanics
public import GeneralMultibrot.ActualPrimitiveOmittedGapChain
@[expose] public section
section
/- Source draft ActualPrimitiveMeasuredFlow.lean SHA256 4e72511fbae7b6ce40aec5dc739918e7ff5d4c4a4046fba8e71d1600d89879d2; exact archived body. -/
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePreparedSource GeneralMultibrot.ActualPrimitivePreparedPrefixLift
open GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular GeneralMultibrot.ActualPrimitiveIndexedLift
open GeneralMultibrot.ActualPrimitiveMeasuredInclusion GeneralMultibrot.ActualPrimitiveCertifiedMeasuredSource
open GeneralMultibrot.PrimitiveActualRegularCover GeneralMultibrot.PrimitiveActualMarkedTower
open GeneralMultibrot.PrimitiveCountablePhysicalCoverCharts GeneralMultibrot.PrimitiveIndexedLiftField
open GeneralMultibrot.ActualPrimitiveFiniteLiftFlow GeneralMultibrot.ActualPrimitiveLiftFlowMeasureTransport
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.PrimitiveQuantitative
namespace GeneralMultibrot.ActualPrimitiveMeasuredFlow
set_option maxHeartbeats 2700000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {w Wout Cerr:ℝ}{A:Arcs p 1 w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:Prepared (τ:=τ) (c:=c) hd C H D A b hneq)
local instance : MeasurableSpace Q.W.data.Leaf := Q.W.data.mLeaf
local notation "E₀"=>regularSource (d:=d) c (τ*p) U
local notation "F₀"=>(criticalIter d c)^[τ*p]
variable {S:Type}[TopologicalSpace S][PolishSpace S][MeasurableSpace S][BorelSpace S]
variable {F:S→↥(regularSource (d:=d) c (τ*p) U)}{e:ℕ}(hF:IsCoveringMap F)
variable (T:ℕ→Chart F e)(hT:∀z:↥(regularSource (d:=d) c (τ*p) U),∃k,z∈(T k).U)
local notation "L₀"=>Q.W.data.Leaf

abbrev η : Fin (m*e)≃Fin m×Fin e:=finProdFinEquiv.symm
def split (z : ((Fin (m*e) × ℝ) × ℝ)):(Fin m×Fin e)×(ℝ×ℝ):=(η (m:=m) (e:=e) z.1.1,(z.1.2,z.2))
theorem split_measurable:Measurable (split (m:=m) (e:=e)):=
  ((measurable_of_finite (η (m:=m) (e:=e))).comp (measurable_fst.comp measurable_fst)).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
theorem split_injective:Injective (split (m:=m) (e:=e)):=by
  intro z z' he
  exact Prod.ext (Prod.ext ((η (m:=m) (e:=e)).injective (congrArg Prod.fst he))
    (congrArg (fun (w : (Fin m × Fin e) × (ℝ × ℝ)) =>w.2.1) he)) (congrArg (fun (w : (Fin m × Fin e) × (ℝ × ℝ)) =>w.2.2) he)

def sweptDom : Set ((Fin (m*e) × ℝ) × ℝ):=split (m:=m) (e:=e) ⁻¹' domain (n:=e) (rectangleDomain Q)
theorem swept_domain_measurable:MeasurableSet (sweptDom (e:=e) Q):=
  (domain_measurable (n:=e) (rectangleDomain Q) (rectangle_domain_open Q)).preimage split_measurable
def lift (z:sweptDom (e:=e) Q):S:=actualField (d:=d) (p:=p) (τ:=τ) (c:=c) (U:=U) Q hF T hT ⟨split (m:=m) (e:=e) z.val,z.property⟩
theorem lift_measurable:Measurable (lift Q hF T hT):=
  (actual_field_measurable Q hF T hT).comp ((split_measurable.comp measurable_subtype_coe).subtype_mk)
theorem lift_injective:Injective (lift Q hF T hT):=by
  intro z w he
  exact Subtype.ext (split_injective (congrArg Subtype.val (actual_field_injective Q hF T hT he)))

def X (i:Fin (m*e)):ℝ:=D.X (η (m:=m) (e:=e) i).1
def f (i:Fin (m*e)):ℂ→ℂ:=F₀∘D.q (η (m:=m) (e:=e) i).1
theorem box (z : ((Fin (m*e) × ℝ) × ℝ))(hz:z∈sweptDom (e:=e) Q):coord (m:=m*e) z∈GeneralMultibrot.FoliatedRectangleFlow.Bx (X (D:=D) (e:=e) z.1.1):=
  actual_rectangle_box Q (η (m:=m) (e:=e) z.1.1).1 ⟨(z.1.2,z.2),hz⟩
theorem holo (i:Fin (m*e)):DifferentiableOn ℂ (f (τ:=τ) (d:=d) (p:=p) (c:=c) (D:=D) i) (GeneralMultibrot.FoliatedRectangleFlow.Bx (X (D:=D) (e:=e) i)):=
  (LittleCycleDynamics.iterate_holo d c (τ*p)).comp_differentiableOn (D.rect.hol _)

variable {G:S→ℂ}(hG:Continuous G)(hComp:∀z,G z=(criticalIter d c)^[τ*p] (F z).val)
variable (hLoc:∀z:S,∃N∈𝓝 z,InjOn G N)
variable {AS:Measure S}(hA:∀B,MeasurableSet B→AS B=∫⁻ y,((B∩G⁻¹'{y}).encard:ℝ≥0∞))
include hComp in
theorem projected_lift (z:sweptDom (e:=e) Q):
    G (lift Q hF T hT z)=f (τ:=τ) (d:=d) (p:=p) (c:=c) (D:=D) z.val.1.1 (coord z.val):=by
  rw [hComp]
  change F₀ (F (actualField (d:=d) (p:=p) (τ:=τ) (c:=c) (U:=U) Q hF T hT ⟨split (m:=m) (e:=e) z.val,z.property⟩)).val=_
  rw [actual_field_projection]
  rfl

include hG hLoc hComp hA in
def repeatedFlow (z₀:S):GeneralMultibrot.PrimitiveQuantitative.Flow (lm (X (D:=D) (e:=e))) AS 1:=
  actualFlow hG hLoc hA (X (D:=D) (e:=e)) (f (τ:=τ) (d:=d) (p:=p) (c:=c) (D:=D))
    (swept_domain_measurable Q) (box Q) (lift Q hF T hT) (lift_measurable Q hF T hT)
    (lift_injective Q hF T hT) (projected_lift Q hF T hT hComp) holo z₀

def transverseCoord (ℓ:L₀×Fin e):Fin (m*e)×ℝ:=
  actualUpCoord (η (m:=m) (e:=e)) Q.W.coord ℓ
theorem transverse_coord_measurable:Measurable (transverseCoord (e:=e) Q):=
  actual_up_coord_measurable (η (m:=m) (e:=e)) Q.W.coord Q.W.coord_meas
theorem transverse_coord_inj:Injective (transverseCoord (e:=e) Q):=by
  intro z w he
  have hh:((Q.W.coord z.1).val.1,z.2)=((Q.W.coord w.1).val.1,w.2):=
    ((η (m:=m) (e:=e)).symm).injective (congrArg Prod.fst he)
  have h1 : (Q.W.coord z.1).val.1=(Q.W.coord w.1).val.1:=congrArg (fun u:Fin m×Fin e=>u.1) hh
  have h2 : (Q.W.coord z.1).val.2=(Q.W.coord w.1).val.2:=congrArg (fun u:Fin (m*e)×ℝ=>u.2) he
  have h3 : z.2=w.2:=congrArg (fun u:Fin m×Fin e=>u.2) hh
  apply Prod.ext
  · apply Q.W.coord.injective
    apply Subtype.ext
    exact Prod.ext h1 h2
  · exact h3
theorem transverse_mass_le:
    Measure.map (transverseCoord (e:=e) Q) (Q.W.data.μ.prod (Measure.count:Measure (Fin e)))≤lm (X (D:=D) (e:=e)):=
  actual_up_coord_mass_le D.X (η (m:=m) (e:=e))
    (actual_good_horizontal_mass D.rect.nonneg Q.W.J₀ Q.W.Ebad Q.W.Em Q.W.En).1
    Q.W.coord Q.W.coord_meas Q.W.μ_coord

def udom (ℓ : Q.W.data.Leaf × Fin e):Set ℝ:={s|(transverseCoord Q ℓ,s)∈sweptDom (e:=e) Q}
theorem udom_measurable:MeasurableSet {v:(L₀×Fin e)×ℝ|v.2∈udom Q v.1}:=
  (swept_domain_measurable Q).preimage ((transverse_coord_measurable Q).comp measurable_fst |>.prodMk measurable_snd)
theorem prefix_udom (ℓ:L₀×Fin e)(s:ℝ)(hs:s∈Ioo (0:ℝ) (stop Q ℓ.1)):s∈udom Q ℓ:=by
  have he:split (m:=m) (e:=e) (transverseCoord Q ℓ,s)=((idx Q (Q.W.coord ℓ.1),ℓ.2),xy Q (Q.W.coord ℓ.1) s):=by
    simp [split,transverseCoord,actualUpCoord,merge,idx,xy]
  change split (m:=m) (e:=e) (transverseCoord Q ℓ,s)∈domain (n:=e) (rectangleDomain Q)
  rw [he]
  exact actual_prefix_in_indexed_domain Q ℓ.1 ℓ.2 s hs

include hG hLoc hComp hA in
/-- Actual Flow using precisely the original measured physical leaf
space and one copy for each genuine covering sheet. -/
def uflow (z₀:S):GeneralMultibrot.PrimitiveQuantitative.Flow (Q.W.data.μ.prod (Measure.count:Measure (Fin e))) AS 1:=
  pullback_flow (repeatedFlow Q hF T hT hG hComp hLoc hA z₀)
    (transverseCoord Q) (transverse_coord_measurable Q) (transverse_mass_le Q)

theorem position_on_domain (z₀:S)(ℓ:L₀×Fin e)(s:ℝ)(hs:s∈udom Q ℓ):
    (uflow Q hF T hT hG hComp hLoc hA z₀).pos (ℓ,s)=lift Q hF T hT ⟨(transverseCoord Q ℓ,s),hs⟩:=by
  change (transverseCoord Q ℓ,s)∈sweptDom (e:=e) Q at hs
  change pos (lift Q hF T hT) z₀ (transverseCoord Q ℓ,s)=_
  rw [pos,dif_pos hs]
theorem speed_on_domain (z₀:S)(ℓ:L₀×Fin e)(s:ℝ)(hs:s∈udom Q ℓ):
    (uflow Q hF T hT hG hComp hLoc hA z₀).speed (ℓ,s)=
      ‖deriv (F₀∘D.q (Q.W.coord ℓ.1).val.1) (planePoint ((Q.W.coord ℓ.1).val.2,s))‖ₑ:=by
  change speed (sweptDom (e:=e) Q) (f (τ:=τ) (d:=d) (p:=p) (c:=c) (D:=D)) (transverseCoord Q ℓ,s)=_
  change (transverseCoord Q ℓ,s)∈sweptDom (e:=e) Q at hs
  rw [speed,indicator_of_mem hs,trueSpeed]
  simp [f,transverseCoord,actualUpCoord,merge,coord,planePoint]

/-- Actual measured lifted positions are globally injective on the
selected domain, using both the literal finite-coordinate bijection
and the actual physical covering-lift injectivity. -/
theorem uflow_injective (z₀:S):
    InjOn (uflow Q hF T hT hG hComp hLoc hA z₀).pos {v:(L₀×Fin e)×ℝ|v.2∈udom Q v.1}:=by
  intro z hz w hw he
  rw [position_on_domain Q hF T hT hG hComp hLoc hA z₀ _ _ hz,
    position_on_domain Q hF T hT hG hComp hLoc hA z₀ _ _ hw] at he
  have hh:=congrArg Subtype.val (lift_injective Q hF T hT he)
  have h1 : transverseCoord Q z.1=transverseCoord Q w.1 :=
    congrArg (fun v:(Fin (m*e)×ℝ)×ℝ=>v.1) hh
  have h2 : z.2=w.2 := congrArg (fun v:(Fin (m*e)×ℝ)×ℝ=>v.2) hh
  exact Prod.ext (transverse_coord_inj Q h1) h2

end GeneralMultibrot.ActualPrimitiveMeasuredFlow

end

section
/- Source draft ActualPrimitiveMeasuredFlowTest.lean SHA256 54a9e68a785dd95996f367b61badae01f3b25d87e7b06e3e900e6be7f85b24ed; exact archived body. -/
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePreparedSource GeneralMultibrot.ActualPrimitivePreparedPrefixLift
open GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular GeneralMultibrot.ActualPrimitiveIndexedLift
open GeneralMultibrot.ActualPrimitiveMeasuredFlow GeneralMultibrot.ActualPrimitiveFiniteLiftFlow
open GeneralMultibrot.ActualPrimitiveMeasuredInclusion GeneralMultibrot.ActualPrimitiveCertifiedMeasuredSource
open GeneralMultibrot.PrimitiveActualRegularCover GeneralMultibrot.PrimitiveActualMarkedTower
open GeneralMultibrot.PrimitiveCountablePhysicalCoverCharts GeneralMultibrot.PrimitiveIndexedLiftField
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveLiteralProjection GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses GeneralMultibrot.ActualPrimitiveProperClassEquiv
open GeneralMultibrot.ActualPrimitiveWalkBaseData GeneralMultibrot.ActualPrimitiveWalkBaseAssembly
open GeneralMultibrot.ActualPrimitiveNormalizedLeaf GeneralMultibrot.ActualPrimitiveGapFlowLength
open GeneralMultibrot.ActualPrimitiveProperLiftClasses GeneralMultibrot.ActualPrimitiveProjectedNontrivial GeneralMultibrot.ActualPrimitiveUniformPhysicalTargetMetric
open GeneralMultibrot.ActualPrimitiveSelectedClassFamilyLift GeneralMultibrot.ActualPrimitiveTrimmedMarking GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
namespace GeneralMultibrot.ActualPrimitiveMeasuredFlowTest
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

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {w Wout Cerr:ℝ}{A:Arcs p 1 w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:Prepared (τ:=τ) (c:=c) hd C H D A b hneq)
local instance : MeasurableSpace Q.W.data.Leaf := Q.W.data.mLeaf
local notation "F₀"=>(criticalIter d c)^[τ*p]
local notation "L₀"=>Q.W.data.Leaf
local notation "W"=>Q.W.data.W
local notation "idx₀"=>primaryIndex (τ:=τ) hd Q.e Q.W.data.start

def rawTarget : ↥(physicalDomain (((criticalIter d c)^[τ*p]) ⁻¹' U) (fun i:Fin Q.q₀=>closure (Q.e i).val))→trimmed H Q.L Q.r :=
  physicalProjection (d:=d) (c:=c) (n:=τ*p) (trimmed H Q.L Q.r) ∘ Homeomorph.setCongr Q.he

theorem raw_target_proper:IsProperMap (rawTarget Q):=
  (actual_polynomial_projection_proper (d:=d) (c:=c) (n:=τ*p) hd (trimmed H Q.L Q.r)).comp (Homeomorph.setCongr Q.he).isProperMap

theorem actual_literal_target_admissible
    (Ex:EndExhaustion (U:=U) (K:=K) P h)(s:GenuineSegment Q.Hs Q.Ls)(α:A.Arc)
    (hSel:Prepared.projection hd C H D A b hneq Q (ActualPrimitiveSourceSegmentClasses.mk Q.Hs Q.Ls s)=some α):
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
      (I*deriv (F₀∘D.q (Q.W.coord ℓ).val.1) (planePoint ((Q.W.coord ℓ).val.2,t))) t:=by
  let j:Fin m:=(Q.W.coord ℓ).val.1
  let x:ℝ:=(Q.W.coord ℓ).val.2
  have hX:x∈Ioo 0 (D.X j):=
    (actual_good_horizontal_mass D.rect.nonneg Q.W.J₀ Q.W.Ebad Q.W.Em Q.W.En).2.1 (Q.W.coord ℓ).property
  have hZ:((x:ℂ)+(t:ℂ)*I)∈GeneralMultibrot.FoliatedRectangleFlow.Bx (D.X j):=GeneralMultibrot.CanonicalQuadCore.bx_pt hX ht
  have hD:HasDerivAt (fun t:ℝ=>(x:ℂ)+(t:ℂ)*I) I t:=by
    convert (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=t)).mul_const I |>.const_add (x:ℂ) using 1 <;> simp
  have hQ:HasDerivAt (F₀∘D.q j) (deriv (F₀∘D.q j) ((x:ℂ)+(t:ℂ)*I)) ((x:ℂ)+(t:ℂ)*I):=
    (((LittleCycleDynamics.iterate_holo d c (τ*p)).differentiableAt).comp _ ((D.rect.hol j).differentiableAt ((isOpen_Bx _).mem_nhds hZ))).hasDerivAt
  rw [projectedLeaf,Q.W.leaf_eq ℓ]
  simpa [Function.comp_def,planePoint,leaf,j,x,mul_comm,smul_eq_mul] using hQ.scomp t hD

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
variable {F:S→↥(regularSource (d:=d) c (τ*p) U)}{e:ℕ}(hF:IsCoveringMap F)
variable (T:ℕ→Chart F e)(hT:∀z:↥(regularSource (d:=d) c (τ*p) U),∃k,z∈(T k).U)
variable {G:S→ℂ}(hG:Continuous G)(hComp:∀z:S,G z=(criticalIter d c)^[τ*p] (F z).val)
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
  simp [ActualPrimitiveMeasuredFlow.f,transverseCoord,ActualPrimitiveLiftFlowMeasureTransport.actualUpCoord,
    ActualPrimitiveLiftFlowMeasureTransport.merge,ActualPrimitiveFiniteLiftFlow.coord,planePoint,leaf]

include hComp in
theorem actual_projected_speed_on_domain (z₀:S)(ℓ:L₀×Fin e)(t:ℝ)(ht:t∈udom Q ℓ)(h1:t∈Ioo (0:ℝ) 1):
    (uflow Q hF T hT hG hComp hLoc hA z₀).speed (ℓ,t)=‖deriv (projectedLeaf Q ℓ.1) t‖ₑ:=by
  rw [speed_on_domain Q hF T hT hG hComp hLoc hA z₀ ℓ t ht,(actual_projected_leaf_derivative Q ℓ.1 t h1).deriv]
  rw [eNorm_mul,show ‖Complex.I‖ₑ=(1:ℝ≥0∞) by rw [←ofReal_norm,Complex.norm_I,ENNReal.ofReal_one],one_mul]

include hComp in
theorem actual_utest (Ex:EndExhaustion (U:=U) (K:=K) P h)(z₀:S)(α:A.Arc):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻y,ρ y^2)≤ENNReal.ofReal (A.X α+3)∧
      ∀ℓ:L₀×Fin e,∀j:Fin ((W ℓ.1).n),
        Prepared.projection hd C H D A b hneq Q (actualSeg Q.Hs Q.Ls Q.Es Q.e idx₀ Q.W.data.g W ℓ.1 j)=some α→
        1≤(uflow Q hF T hT hG hComp hLoc hA z₀).len (ρ∘G) ℓ (Ioo ((W ℓ.1).left j) ((W ℓ.1).right j)):=by
  obtain ⟨ρ,hρ,hArea,hTest⟩:=Q.target_metric α
  refine ⟨ρ,hρ,hArea,fun ℓ j hSel=>?_⟩
  let g:=walkSegment Q.Hs Q.Ls Q.Es Q.e idx₀ Q.W.data.g W ℓ.1 j
  have hSel':Prepared.projection hd C H D A b hneq Q (ActualPrimitiveSourceSegmentClasses.mk Q.Hs Q.Ls g)=some α:=by
    let V₁ : Fin ((W ℓ.1).n) → Option A.Arc := fun i=>
      Prepared.projection hd C H D A b hneq Q (ActualPrimitiveSourceSegmentClasses.mk Q.Hs Q.Ls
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
    exact (((W ℓ.1).seg j).eq ⟨u.val,u.property.1.le,u.property.2.le⟩).symm
  have hOne:=hTest β hβ f (deriv f) hPath hDiff
  let V':GeneralMultibrot.PrimitiveQuantitative.Flow (Q.W.data.μ.prod (Measure.count:Measure (Fin e))) (Measure.map G AS) 1:=projectedFlow (uflow Q hF T hT hG hComp hLoc hA z₀) G hG.measurable
  have hP(t':ℝ)(ht':t'∈Ioo s t):V'.pos (ℓ,t')=projectedLeaf Q ℓ.1 t':=
    actual_projected_flow_on_domain Q hF T hT hG hComp hLoc hA z₀ ℓ t' (actual_piece_udom Q ℓ j ht')
  have hSpeed(t':ℝ)(ht':t'∈Ioo s t):V'.speed (ℓ,t')=‖deriv (projectedLeaf Q ℓ.1) t'‖ₑ:=
    actual_projected_speed_on_domain Q hF T hT hG hComp hLoc hA z₀ ℓ t' (actual_piece_udom Q ℓ j ht') ⟨hLR.1.trans ht'.1,ht'.2.trans hLR.2.2⟩
  exact actual_normalized_gap_to_flow_length V' ℓ (actual_projected_leaf_smooth Q ℓ.1) hLR.1.le hLR.2.1 hLR.2.2.le subset_rfl hP hSpeed hρ hOne

end GeneralMultibrot.ActualPrimitiveMeasuredFlowTest

end
