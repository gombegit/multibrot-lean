/- Every retained upper segment is the actual SAME Borel measured lift
of the literal source gap. Projection and proper nontriviality follow
from the genuine thin covering, not a separately chosen path.
Source-only adapter pending prepared-source verification. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoMeasuredFlowTest
public import GeneralMultibrot.ActualPrimitivePseudoLiteralPrefixLift
public import GeneralMultibrot.ActualPrimitivePseudoUpperLiftRep
public import GeneralMultibrot.ActualPrimitivePseudoIslandDown
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoPreparedPrefixLift
open GeneralMultibrot.ActualPrimitivePseudoLiteralPrefixLift GeneralMultibrot.ActualPrimitivePseudoMeasuredFlow
open GeneralMultibrot.ActualPrimitivePseudoMeasuredFlowTest GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoCertifiedMeasuredSource
open GeneralMultibrot.ActualPrimitivePseudoUpperLiftRep GeneralMultibrot.ActualPrimitivePseudoUpperSegmentCore
open GeneralMultibrot.ActualPrimitivePseudoUpperSegmentProjection GeneralMultibrot.ActualPrimitivePseudoIslandDown
open GeneralMultibrot.ActualPrimitiveWalkBaseData GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitivePseudoCountableCharts
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitivePseudoMeasuredSource (pseudoPrimaryIndex)
namespace GeneralMultibrot.ActualPrimitivePseudoLiteralUpperSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local instance : MeasurableSpace Q.W.data.Leaf:=Q.W.data.mLeaf
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer
local notation "π₀"=>π (τ:=τ) Q.O.outer
variable {S:Type}[TopologicalSpace S][PolishSpace S][MeasurableSpace S][BorelSpace S]
variable {G:S→(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer)}{F:S→(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer)}{e:ℕ}(hF:IsCoveringMap F)
variable (hFp:IsProperMap F)(hG:IsCoveringMap G)(hGp:IsProperMap G)
variable (hComp:∀z,(π (τ:=τ) Q.O.outer) (F z)=G z)
variable (T:ℕ→Chart F e)(hT:∀z:(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer),∃k,z∈(T k).U)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable (ℓ:Q.W.data.Leaf×Fin e)
local notation "W"=>Q.W.data.W
local notation "idx₀"=>pseudoPrimaryIndex (τ:=τ) hd Q.e Q.W.data.start
variable (j:Fin (((Q.W.data.W) ℓ.1).n))

def normalTime (t:J):Ioo (0:ℝ) (stop Q ℓ.1):=by
  let s:ℝ:=(W ℓ.1).left j
  let r:ℝ:=(W ℓ.1).right j
  have hLR:s<r:=((W ℓ.1).bounds j).2.1
  have hT:s+(t:ℝ)*(r-s)∈Ioo s r:=
    ⟨by nlinarith[mul_pos t.property.1 (sub_pos.2 hLR)],
     by nlinarith[mul_pos (sub_pos.2 t.property.2) (sub_pos.2 hLR)]⟩
  exact ⟨_,actual_piece_prefix Q ℓ.1 j hT⟩

def lowerRep:GenuineSegment Q.Hs Q.Ls:=walkSegment Q.Hs Q.Ls Q.Es Q.e idx₀ Q.W.data.g W ℓ.1 j

def liftedRep : C(J,S):=
  (literalPrefix Q hF T hT ℓ).comp ⟨normalTime Q ℓ j,by
    apply Continuous.subtype_mk
    change Continuous (fun t:J=>(W ℓ.1).left j+(t:ℝ)*((W ℓ.1).right j-(W ℓ.1).left j))
    fun_prop⟩

theorem actual_lifted_rep_factor (t:J):
    (F (liftedRep Q hF T hT ℓ j t)).val=(lowerRep Q ℓ j).path t:=by
  change (F (literalPrefix Q hF T hT ℓ (normalTime Q ℓ j t))).val=_
  rw[actual_literal_prefix_factor Q hF T hT ℓ (normalTime Q ℓ j t)]
  exact (((W ℓ.1).seg j).eq ⟨t.val,t.property.1.le,t.property.2.le⟩).symm

def physicalUpperRep : Rep Q G:=
  upperRep Q G F hComp hG hGp hF hFp Ex (lowerRep Q ℓ j)
    (liftedRep Q hF T hT ℓ j) (liftedRep Q hF T hT ℓ j).continuous
    (actual_lifted_rep_factor Q hF T hT ℓ j)

def useg (k:ℕ):USeg Q G:=
  ActualPrimitivePseudoUpperSegmentCore.mk Q G
    (physicalUpperRep Q hF hFp hG hGp hComp T hT Ex ℓ (index Q.e idx₀ Q.W.data.g W ℓ.1 k))

theorem actual_useg_down (k:ℕ)(hk:k<(W ℓ.1).n):
    sdown Q G F hComp hF hFp Ex (useg Q hF hFp hG hGp hComp T hT Ex ℓ k)=
      actualSeg Q.Hs Q.Ls Q.Es Q.e idx₀ Q.W.data.g W ℓ.1 k:=by
  unfold useg actualSeg physicalUpperRep lowerRep
  exact actual_lift_class_down Q G F hComp hG hGp hF hFp Ex _
    _ _ _

end GeneralMultibrot.ActualPrimitivePseudoLiteralUpperSegments
