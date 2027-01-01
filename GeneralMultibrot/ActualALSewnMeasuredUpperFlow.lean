/- Recovery reconstruction: actual upper repeated-sheet Flow from
the exact original maximal partial leaves. The projection derivative
is that of the physical return composed with the actual lower lift,
not the unrelated lower speed nor a globally holomorphic extension. -/
module
public import GeneralMultibrot.ActualALIndexedPartialLift
public import GeneralMultibrot.ActualALSewnFrameMeasure
public import GeneralMultibrot.ActualALUpperPartialFlow
public import GeneralMultibrot.ActualPrimitiveVerticalFieldContinuity
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.PrimitiveCountablePhysicalCoverCharts
open GeneralMultibrot.PrimitiveVerticalInitialSamples GeneralMultibrot.PrimitiveMeasurableLiftPatching
open GeneralMultibrot.PrimitiveIndexedLiftField
open GeneralMultibrot.ActualALIndexedPartialLift GeneralMultibrot.ActualALUpperPartialFlow
open GeneralMultibrot.ActualPrimitiveFiniteLiftFlow GeneralMultibrot.ActualPrimitiveLiftFlowMeasureTransport
namespace GeneralMultibrot.ActualALSewnMeasuredUpperFlow
set_option maxHeartbeats 3000000
variable {m e N:ℕ}{X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}{f:ℂ→ℂ}{D E:Set ℂ}
variable (L:∀i,MarkedInitialLift (X i) (q i) f D)(hE:IsOpen E)
variable {S:Type}[TopologicalSpace S][PolishSpace S][MeasurableSpace S][BorelSpace S]
variable {F:S→E}(hF:IsCoveringMap F)
variable (T:ℕ→Chart F e)(hT:∀z:E,∃k,z∈(T k).U)
variable (η:Fin N≃Fin m×Fin e)
variable {G:ℂ→ℂ}(hG:DifferentiableOn ℂ G E)
variable (π:S→ℂ)(hπ:∀z,π z=G (F z))
variable (hπc:Continuous π)(hLoc:∀z:S,∃O∈𝓝 z,InjOn π O)
variable {AS:Measure S}(hA:∀B,MeasurableSet B→AS B=∫⁻z,((B∩π⁻¹'{z}).encard:ℝ≥0∞))
variable (hqI:∀i,InjOn (q i) (Bx (X i)))
variable (hqD:∀i j,i≠j→Disjoint (q i '' Bx (X i)) (q j '' Bx (X j)))
def split (z:((Fin N×ℝ)×ℝ)):(Fin m×Fin e)×(ℝ×ℝ):=
  (η z.1.1,(z.1.2,z.2))
def upDomain:Set ((Fin N×ℝ)×ℝ):=
  split η⁻¹'PrimitiveIndexedLiftField.domain (n:=e) (Ω (E:=E) L)
include hE in
theorem actual_up_domain_measurable:MeasurableSet (upDomain (E:=E) L η):=
  (domain_measurable (n:=e) (Ω (E:=E) L) (actual_omega_open L hE)).preimage
    (((measurable_of_finite η).comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

def upLift(z:upDomain (E:=E) L η):S:=
  field hF (Ω (E:=E) L) (srcMap L) T hT ⟨split η z.val,z.property⟩

include hE in
theorem actual_up_lift_measurable:Measurable (upLift L hF T hT η):=
  (field_measurable hF (Ω (E:=E) L) (srcMap L) T hT (actual_omega_open L hE)).comp
    ((((measurable_of_finite η).comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).comp measurable_subtype_coe).subtype_mk

include hqI hqD in
theorem actual_up_lift_injective:Injective (upLift L hF T hT η):=by
  intro z v he
  have hField:=base_inj_field_inj hF (Ω (E:=E) L) (srcMap L) T hT
    (actual_indexed_base_injection (E:=E) L hqI hqD)
  have hEq:split η z.val=split η v.val:=congrArg Subtype.val (hField he)
  have h1:η z.val.1.1=η v.val.1.1:=congrArg Prod.fst hEq
  have h2:(z.val.1.2,z.val.2)=(v.val.1.2,v.val.2):=congrArg Prod.snd hEq
  exact Subtype.ext (Prod.ext (Prod.ext (η.injective h1) (Prod.mk.inj h2).1) (Prod.mk.inj h2).2)

def upMap(k:Fin N):ℂ→ℂ:=G∘(L (η k).1).endpoint

theorem actual_up_source_coordinate(z:upDomain (E:=E) L η):
    (F (upLift L hF T hT η z):ℂ)=(L (η z.val.1.1).1).endpoint (coord z.val):=by
  unfold upLift
  exact congrArg Subtype.val (field_projection hF (Ω (E:=E) L) (srcMap L) T hT ⟨split η z.val,z.property⟩)

theorem actual_up_box(z:((Fin N×ℝ)×ℝ))(hz:z∈upDomain (E:=E) L η):
    coord z∈Bx (repeatedWidth X η z.1.1):=
  (L (η z.1.1).1).actual_partial_lift_open_holomorphic.2.1
    (initial_domain_sub L (η z.1.1).1 hz).1

include hE hG in
theorem actual_up_diff(z:((Fin N×ℝ)×ℝ))(hz:z∈upDomain (E:=E) L η):
    DifferentiableAt ℂ (upMap L η (G:=G) z.1.1) (coord z):=by
  have hh:=initial_domain_sub L (η z.1.1).1 hz
  have hD:coord z∈(L (η z.1.1).1).Good:=hh.1
  have hP:(L (η z.1.1).1).endpoint (coord z)∈E:=hh.2
  exact (hG.differentiableAt (hE.mem_nhds hP)).comp _
    ((L (η z.1.1).1).actual_partial_lift_open_holomorphic.2.2.1.differentiableAt
      ((L (η z.1.1).1).actual_partial_lift_open_holomorphic.1.mem_nhds hD))

def upperRepeatedFlow(z₀:S):GeneralMultibrot.PrimitiveQuantitative.Flow
    (lm (repeatedWidth X η)) AS 1:=
  actualPartialFlow hπc hLoc hA (repeatedWidth X η) (upMap L η)
    (actual_up_domain_measurable L hE η) (actual_up_box L η)
    (upLift L hF T hT η) (actual_up_lift_measurable L hE hF T hT η)
    (actual_up_lift_injective L hF T hT η hqI hqD)
    (fun z=>by rw[hπ,actual_up_source_coordinate];rfl) (actual_up_diff L hE η hG) z₀

variable {J:Set (Fin m×ℝ)}(hJ:MeasurableSet J)
def upperFlow(z₀:S):GeneralMultibrot.PrimitiveQuantitative.Flow (((lm X).comap (Subtype.val:J→Fin m×ℝ)).prod (Measure.count:Measure (Fin e))) AS 1:=
  pullback_flow (upperRepeatedFlow L hE hF T hT η hG π hπ hπc hLoc hA hqI hqD z₀)
    (actualUpCoord η (Equiv.refl J)) (actual_up_coord_measurable η (Equiv.refl J) measurable_id)
    (actual_up_coord_mass_le X η hJ (Equiv.refl J) measurable_id Measure.map_id)


open GeneralMultibrot.ActualPrimitiveVerticalFieldContinuity

def udom (ℓ:J×Fin e):Set ℝ:={t|(ℓ.1.val.2,t)∈initialDomain (Ω (E:=E) L ℓ.1.val.1)}

theorem actual_up_parameter (ℓ:J×Fin e)(t:ℝ):
    split η (actualUpCoord η (Equiv.refl J) ℓ,t)=
      ((ℓ.1.val.1,ℓ.2),(ℓ.1.val.2,t)):=by
  simp[split,actualUpCoord,merge]

theorem actual_up_domain_iff (ℓ:J×Fin e)(t:ℝ):
    (actualUpCoord η (Equiv.refl J) ℓ,t)∈upDomain (E:=E) L η↔t∈udom (E:=E) L ℓ:=by
  change split η (actualUpCoord η (Equiv.refl J) ℓ,t)∈PrimitiveIndexedLiftField.domain (Ω (E:=E) L)↔_
  rw[actual_up_parameter]
  rfl

theorem actual_up_pos(z₀:S)(ℓ:J×Fin e)(t:ℝ)(ht:t∈udom (E:=E) L ℓ):
    (upperFlow L hE hF T hT η hG π hπ hπc hLoc hA hqI hqD hJ z₀).pos (ℓ,t)=
      globalLift hF (Ω (E:=E) L ℓ.1.val.1) (srcMap L ℓ.1.val.1) T hT ℓ.2
        ⟨(ℓ.1.val.2,t),ht⟩:=by
  let v:((Fin N×ℝ)×ℝ):=(actualUpCoord η (Equiv.refl J) ℓ,t)
  have hv:v∈upDomain (E:=E) L η:=(actual_up_domain_iff L η ℓ t).2 ht
  change ActualPrimitiveFiniteLiftFlow.pos (upLift L hF T hT η) z₀ v=_
  rw[ActualPrimitiveFiniteLiftFlow.pos,dif_pos hv]
  unfold upLift
  have he:(⟨split η v,hv⟩:PrimitiveIndexedLiftField.domain (n:=e) (Ω (E:=E) L))=
      ⟨((ℓ.1.val.1,ℓ.2),(ℓ.1.val.2,t)),ht⟩:=Subtype.ext (actual_up_parameter η ℓ t)
  rw[he]
  rfl

theorem actual_up_projection(z₀:S)(ℓ:J×Fin e)(t:ℝ)(ht:t∈udom (E:=E) L ℓ):
    (F ((upperFlow L hE hF T hT η hG π hπ hπc hLoc hA hqI hqD hJ z₀).pos (ℓ,t)):ℂ)=
      (L ℓ.1.val.1).endpoint (linePt ℓ.1.val.2 t):=by
  rw[actual_up_pos L hE hF T hT η hG π hπ hπc hLoc hA hqI hqD hJ z₀ ℓ t ht,
    global_lift_projection hF _ _ T hT]
  rfl

theorem actual_up_speed(z₀:S)(ℓ:J×Fin e)(t:ℝ)(ht:t∈udom (E:=E) L ℓ):
    (upperFlow L hE hF T hT η hG π hπ hπc hLoc hA hqI hqD hJ z₀).speed (ℓ,t)=
      ‖deriv (G∘(L ℓ.1.val.1).endpoint) (linePt ℓ.1.val.2 t)‖ₑ:=by
  let v:((Fin N×ℝ)×ℝ):=(actualUpCoord η (Equiv.refl J) ℓ,t)
  have hv:v∈upDomain (E:=E) L η:=(actual_up_domain_iff L η ℓ t).2 ht
  change ActualPrimitiveFiniteLiftFlow.speed (upDomain (E:=E) L η) (upMap L η) v=_
  rw[ActualPrimitiveFiniteLiftFlow.speed,indicator_of_mem hv]
  simp[trueSpeed,upMap,v,actualUpCoord,merge,coord,linePt]
  erw [η.apply_symm_apply]

theorem actual_up_vertical_continuous(z₀:S)(ℓ:J×Fin e):
    ContinuousOn (fun t=>(upperFlow L hE hF T hT η hG π hπ hπc hLoc hA hqI hqD hJ z₀).pos (ℓ,t))
      (udom (E:=E) L ℓ):=by
  rw[continuousOn_iff_continuous_domRestrict]
  have hV:=actual_vertical_field_continuous hF (Ω (E:=E) L ℓ.1.val.1) (srcMap L ℓ.1.val.1) T hT
    (actual_omega_open L hE ℓ.1.val.1) ℓ.1.val.2 ℓ.2
  have he:(udom (E:=E) L ℓ).domRestrict
      (fun t=>(upperFlow L hE hF T hT η hG π hπ hπc hLoc hA hqI hqD hJ z₀).pos (ℓ,t))=
      verticalField hF (Ω (E:=E) L ℓ.1.val.1) (srcMap L ℓ.1.val.1) T hT ℓ.1.val.2 ℓ.2:=by
    funext t
    exact actual_up_pos L hE hF T hT η hG π hπ hπc hLoc hA hqI hqD hJ z₀ ℓ t.val t.property
  rw[he]
  exact hV

end GeneralMultibrot.ActualALSewnMeasuredUpperFlow
