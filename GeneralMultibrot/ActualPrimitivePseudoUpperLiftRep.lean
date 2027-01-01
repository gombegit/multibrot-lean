/- Source-only corrected-map integration; not a post-recovery kernel lock. -/
/- Every literal genuine source retained segment lifted continuously
through the actual physical upper covering is the correct upper
proper segment class. Properness, nontriviality and both target-end
labels follow, without a separately selected geometric representative. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoUpperSegmentProjection
public import GeneralMultibrot.ActualPrimitivePHomJoinRecovery
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.ActualPrimitivePseudoPreparedSource
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface GeneralMultibrot.ActualPrimitivePseudoTargetEndAtlas
open GeneralMultibrot.ActualPrimitivePseudoUpperSegmentCore GeneralMultibrot.ActualPrimitivePseudoUpperSegmentProjection
open GeneralMultibrot.ActualPrimitiveProperEndExhaustion GeneralMultibrot.ActualPrimitivePseudoSkippedUpperBridge
open GeneralMultibrot.ActualPrimitivePseudoThinEndProjection GeneralMultibrot.ActualPrimitiveSourceSegmentClasses
open GeneralMultibrot.ActualPrimitivePseudoProjectedNontrivial GeneralMultibrot.PrimitiveActualRegularCover
open GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
namespace GeneralMultibrot.ActualPrimitivePseudoUpperLiftRep
set_option maxHeartbeats 2500000
local notation "J" => Set.Ioo (0:ℝ) 1
variable {X Y:Type}[TopologicalSpace X][TopologicalSpace Y]
variable {F:X→Y}

theorem proper_map_ptriv (hF:IsProperMap F){γ:J→X}(hT:PTriv γ):PTriv (F ∘ γ):=by
  intro K hK
  obtain ⟨β,hβ,hAvoid⟩:=hT (F ⁻¹' K) (hF.isCompact_preimage hK)
  exact ⟨F ∘ β,proper_map_phom hF hβ,fun t=>hAvoid t⟩

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer
local notation "π₀"=>π (τ:=τ) Q.O.outer
variable {S:Type}[TopologicalSpace S][T2Space S][FirstCountableTopology S]

/-- The actual lift in the full regular surface lies in the literal
trimmed upper surface wherever its factor is the actual proper
source segment. -/
def toThin (G:S→X₀)(F:S→E₀)(hComp:∀z,π₀ (F z)=G z)
    (β:GenuineSegment Q.Hs Q.Ls)(L:J→S)
    (hEq:∀t,(F (L t)).val=(β.path t).val):J→upperThin Q G:=
  fun t=>⟨L t,by
    rw [actual_upper_factor_domain Q G F hComp]
    change F (L t)∈Ereg Q
    rw [source_membership,hEq]
    exact (β.path t).property⟩

theorem to_thin_factor (G:S→X₀)(F:S→E₀)(hComp:∀z,π₀ (F z)=G z)
    (β:GenuineSegment Q.Hs Q.Ls)(L:J→S)(hEq:∀t,(F (L t)).val=(β.path t).val):
    factorThin Q G F hComp ∘ toThin Q G F hComp β L hEq=β.path:=by
  funext t
  apply Subtype.ext
  exact hEq t

def upperRep (G:S→X₀)(F:S→E₀)(hComp:∀z,π₀ (F z)=G z)
    (hG:IsCoveringMap G)(hGp:IsProperMap G)(hF:IsCoveringMap F)(hFp:IsProperMap F)
    (Ex:EndExhaustion (U:=U) (K:=K) P h)
    (β:GenuineSegment Q.Hs Q.Ls)(L:J→S)(hLc:Continuous L)
    (hEq:∀t,(F (L t)).val=(β.path t).val):Rep Q G:=by
  let α:=toThin Q G F hComp β L hEq
  have hαc:Continuous α:=hLc.subtype_mk _
  have hβ:factorThin Q G F hComp ∘ α=β.path:=to_thin_factor Q G F hComp β L hEq
  have hFac:=actual_thin_factor_cover Q G F hComp hF hFp
  have hα:IsProperMap α:=isProperMap_of_comp_of_t2 hαc hFac.1.continuous (hβ.symm ▸ β.proper)
  have hNon:¬PTriv α:=fun hT=>β.nontriv (hβ ▸ proper_map_ptriv hFac.2 hT)
  have hPr:projectionThin Q G ∘ α=downProjection Q ∘ β.path:=by
    funext t
    rw [←hβ]
    exact (thin_factor_commutes Q G F hComp _).symm
  have hT: IsProperMap (projectionThin Q G ∘ α):=(actual_thin_projection_cover Q G hG hGp).2.comp hα
  let ends:=actual_trimmed_target_ends Q Ex (projectionThin Q G ∘ α) hT
  let e:=ends.choose
  let f:=ends.choose_spec.choose
  have hStart:=ends.choose_spec.choose_spec.1
  have hFinish:=ends.choose_spec.choose_spec.2
  change ∃ r > 0,∀t:J,(t:ℝ)<r→(projectionThin Q G ∘ α) t∈endSet Q e at hStart
  change ∃ r > 0,∀t:J,1-r<(t:ℝ)→(projectionThin Q G ∘ α) t∈endSet Q f at hFinish
  have hStart' := hStart
  rw [hPr] at hStart'
  have hFinish' := hFinish
  rw [hPr] at hFinish'
  have he:e=(some β.src).map (fun j=>phase (ov (Q.e j))):=
    actual_low_end_label Q Ex β.path (some β.src) e β.start hStart'
  have hf:f=β.tgt.map (fun j=>phase (ov (Q.e j))):=
    actual_high_end_label Q Ex β.path β.tgt f β.finish hFinish'
  refine ⟨α,hα,hNon,ov (Q.e β.src),f,?_,hFinish⟩
  rw [he] at hStart
  exact hStart

theorem upper_rep_literal_path (G:S→X₀)(F:S→E₀)(hComp:∀z,π₀ (F z)=G z)
    (hG:IsCoveringMap G)(hGp:IsProperMap G)(hF:IsCoveringMap F)(hFp:IsProperMap F)
    (Ex:EndExhaustion (U:=U) (K:=K) P h)
    (β:GenuineSegment Q.Hs Q.Ls)(L:J→S)(hLc:Continuous L)
    (hEq:∀t,(F (L t)).val=(β.path t).val):
    (upperRep Q G F hComp hG hGp hF hFp Ex β L hLc hEq).path=toThin Q G F hComp β L hEq:=rfl

/-- The actual upper segment class projects to exactly the original
retained proper source class. -/
theorem actual_lift_class_down (G:S→X₀)(F:S→E₀)(hComp:∀z,π₀ (F z)=G z)
    (hG:IsCoveringMap G)(hGp:IsProperMap G)(hF:IsCoveringMap F)(hFp:IsProperMap F)
    (Ex:EndExhaustion (U:=U) (K:=K) P h)
    (β:GenuineSegment Q.Hs Q.Ls)(L:J→S)(hLc:Continuous L)
    (hEq:∀t,(F (L t)).val=(β.path t).val):
    sdown Q G F hComp hF hFp Ex
      (ActualPrimitivePseudoUpperSegmentCore.mk Q G (upperRep Q G F hComp hG hGp hF hFp Ex β L hLc hEq))=
      ActualPrimitiveSourceSegmentClasses.mk Q.Hs Q.Ls β:=by
  apply Quotient.sound
  change PHom (sourceRep Q G F hComp hF hFp Ex (upperRep Q G F hComp hG hGp hF hFp Ex β L hLc hEq)).path β.path
  rw [source_rep_path,upper_rep_literal_path,to_thin_factor]
  exact phom_refl β.proper

end GeneralMultibrot.ActualPrimitivePseudoUpperLiftRep
