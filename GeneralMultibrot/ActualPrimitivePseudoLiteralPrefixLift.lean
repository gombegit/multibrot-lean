/- The true indexed Borel field, restricted to each actual retained
open prefix, is continuous and projects to exactly that prefix.
This is the SAME lift as the measured Flow, not a reselected
lift through each individual segment. Source-only prepared adapter. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoMeasuredFlow
public import GeneralMultibrot.ActualPrimitivePseudoLiftRowContinuity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoPreparedPrefixLift
open GeneralMultibrot.ActualPrimitivePseudoIndexedLift GeneralMultibrot.ActualPrimitivePseudoMeasuredFlow
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoCountableCharts GeneralMultibrot.ActualPrimitivePseudoMeasurableLiftPatching
open GeneralMultibrot.ActualPrimitivePseudoIndexedLiftField GeneralMultibrot.ActualPrimitivePseudoLiftRowContinuity
open GeneralMultibrot.ActualPrimitivePseudoLiftFlowMeasureTransport GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.PrimitiveQuantitative
namespace GeneralMultibrot.ActualPrimitivePseudoLiteralPrefixLift
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local instance : MeasurableSpace Q.W.data.Leaf := Q.W.data.mLeaf
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer
variable {S:Type}[TopologicalSpace S][PolishSpace S][MeasurableSpace S][BorelSpace S]
variable {F:S→(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer)}{e:ℕ}(hF:IsCoveringMap F)
variable (T:ℕ→Chart F e)(hT:∀z:(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer),∃k,z∈(T k).U)
variable (ℓ:Q.W.data.Leaf×Fin e)

def literalPrefix : C(↥(Ioo (0:ℝ) (stop Q ℓ.1)),S):=by
  let j:=idx Q (Q.W.coord ℓ.1)
  let x:ℝ:=(Q.W.coord ℓ.1).val.2
  let L(t:↥(Ioo (0:ℝ) (stop Q ℓ.1))):S:=actualField Q hF T hT ⟨((j,ℓ.2),(x,t.val)),
    actual_prefix_in_indexed_domain Q ℓ.1 ℓ.2 t.val t.property⟩
  refine ⟨L,?_⟩
  exact actual_row_global_lift_continuous hF (rectangleDomain Q j) (sourceMap Q j) T hT
    (rectangle_domain_open Q j) ℓ.2 x
    (nonempty_Ioo.2 (stop_bounds Q ℓ.1).1) (fun t ht=>actual_prefix_xy Q ℓ.1 t ht)

theorem actual_literal_prefix_factor (t:↥(Ioo (0:ℝ) (stop Q ℓ.1))):
    F (literalPrefix Q hF T hT ℓ t)=prefixMap Q ℓ.1 t:=by
  apply Subtype.ext
  change (F (actualField Q hF T hT _)).val=Q.W.data.g ℓ.1 t.val
  rw[actual_field_projection]
  exact (actual_xy_leaf Q (Q.W.coord ℓ.1) t.val).trans
    (congrArg (fun L=>Q.W.data.g L t.val) (Q.W.coord.symm_apply_apply ℓ.1))

variable {G:S→ℂ}(hG:Continuous G)(hComp:∀z,G z=(criticalIter d c∘φ)^[τ*p] (F z).val)
variable (hLoc:∀z:S,∃N∈𝓝 z,InjOn G N)
variable {AS:Measure S}(hA:∀B,MeasurableSet B→AS B=∫⁻ y,((B∩G⁻¹'{y}).encard:ℝ≥0∞))
include hG hComp hLoc hA in
theorem actual_literal_prefix_flow (z₀:S)(t:↥(Ioo (0:ℝ) (stop Q ℓ.1))):
    literalPrefix Q hF T hT ℓ t=(uflow Q hF T hT hG hComp hLoc hA z₀).pos (ℓ,t.val):=by
  rw[position_on_domain Q hF T hT hG hComp hLoc hA z₀ ℓ t.val (prefix_udom Q ℓ t.val t.property)]
  simp only[literalPrefix,ActualPrimitivePseudoMeasuredFlow.lift,split,transverseCoord,actualUpCoord,merge,Equiv.apply_symm_apply,idx,xy]
  rfl

end GeneralMultibrot.ActualPrimitivePseudoLiteralPrefixLift
