/- Source-only actual measured lifted-gap adapter. No arbitrary
   total-path agreement premise is introduced: both the literal
   open prefix and the actual Flow position are the same indexed
   covering lift. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoRetainedGapPasPass
public import GeneralMultibrot.ActualPrimitivePseudoTerminalPrefixExtension
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Classical unitInterval ENNReal
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoPreparedPrefixLift
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp
open GeneralMultibrot.ActualPrimitivePseudoRawUpperChain GeneralMultibrot.ActualPrimitivePseudoRetainedGapPasPass
open GeneralMultibrot.ActualPrimitivePseudoActualArch GeneralMultibrot.ActualPrimitivePseudoMeasuredFlow
open GeneralMultibrot.ActualPrimitivePseudoCountableCharts GeneralMultibrot.ActualPrimitivePseudoLiteralPrefixLift
open GeneralMultibrot.ActualPrimitivePseudoTerminalPrefixExtension
open GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy GeneralMultibrot.ActualPrimitiveCycleIndex GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveProperHomotopyTails
namespace GeneralMultibrot.ActualPrimitivePseudoFlowRetainedGapPasPass
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 4000000
local notation "I₀"=>unitInterval
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local instance : MeasurableSpace Q.W.data.Leaf:=Q.W.data.mLeaf
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer
local notation "π₀"=>π (τ:=τ) Q.O.outer
local notation "D₀"=>fun i:ZMod p=>small Q i
local notation "B₀"=>fun i:ZMod p=>large Q i (GeneralMultibrot.ActualPrimitivePseudoRawUpperChain.Rbig Q i)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable {Y:Type}[TopologicalSpace Y][PolishSpace Y][MeasurableSpace Y][BorelSpace Y]
variable [LocallyPathConnectedSpace ↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer)]
variable {G:Y→(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer)}(hG:IsCoveringMap G)
local notation "J₀"=>Island (G:=G) D₀
variable (hFin:Finite (Island (G:=G) (fun i:ZMod p=>small Q i)))
local notation "AF"=>fineArch Q Ex hG hFin
variable {F:Y→(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer)}{e:ℕ}(hF:IsCoveringMap F)
variable (T:ℕ→Chart F e)(hT:∀z:(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer),∃k,z∈(T k).U)
variable (hComp:∀z,π (τ:=τ) Q.O.outer (F z)=G z)
local notation "Gℂ"=>fun z:Y=>(G z:ℂ)
variable (hLoc:∀z:Y,∃N∈𝓝 z,InjOn (fun z:Y=>(G z:ℂ)) N)
variable {AS:Measure Y}(hA:∀B,MeasurableSet B→AS B=∫⁻ y,((B∩(fun z:Y=>(G z:ℂ))⁻¹'{y}).encard:ℝ≥0∞))
variable (z₀:Y)(ℓ:Q.W.data.Leaf×Fin e)

include hComp in
theorem actual_projection_complex_factor(z:Y):Gℂ z=((criticalIter d c∘φ)^[τ*p]) (F z).val:=
  (congrArg Subtype.val (hComp z)).symm

def routePosition:ℝ→Y:=fun s=>
  (uflow Q hF T hT (continuous_subtype_val.comp hG.continuous)
    (actual_projection_complex_factor Q hComp) hLoc hA z₀).pos (ℓ,s)

theorem routePosition_literal (t:Ioo (0:ℝ) (stop Q ℓ.1)):
    routePosition Q hG hF T hT hComp hLoc hA z₀ ℓ t.val=literalPrefix Q hF T hT ℓ t:=
  (actual_literal_prefix_flow Q hF T hT ℓ (continuous_subtype_val.comp hG.continuous)
    (actual_projection_complex_factor Q hComp) hLoc hA z₀ t).symm

/-- The actual Pas gap and Wk.pass fields on the *measured* Flow,
using exactly the chosen covering sheet of the original leaf.
The fine label's phase and enlargement come from the actual mark,
not from an arbitrary chart or re-picked path. -/
theorem actual_flow_consecutive_gap_Pas_pass (j k:Fin (Q.W.cert ℓ.1).W.n)(hNext:j.val+1=k.val):
    ∃Jsel:J₀,Jsel.1=ov (Q.e ((Q.W.cert ℓ.1).W.src k))∧
      (∀z∈Icc ((Q.W.cert ℓ.1).W.right j) ((Q.W.cert ℓ.1).W.left k),
        ∀J:J₀,routePosition Q hG hF T hT hComp hLoc hA z₀ ℓ z∈(AF).isle J→Jsel=J)∧
      ∃v:C(I₀,Y),(∀s,v s∈bigIsland D₀ B₀ Jsel)∧
        GeneralMultibrot.RouteOrder.Hom ((AF).S {Jsel}) ({v 0}:Set Y) ({v 1}:Set Y) v
          (GeneralMultibrot.RouteOrder.cut (routePosition Q hG hF T hT hComp hLoc hA z₀ ℓ)
            ((Q.W.cert ℓ.1).W.right j) ((Q.W.cert ℓ.1).W.left k)):=
  actual_consecutive_retained_gap_exists_label Q Ex hG hFin F hF.continuous hComp ℓ.1
    (literalPrefix Q hF T hT ℓ) (actual_literal_prefix_factor Q hF T hT ℓ)
    (routePosition Q hG hF T hT hComp hLoc hA z₀ ℓ)
    (routePosition_literal Q hG hF T hT hComp hLoc hA z₀ ℓ) j k hNext

/-- The extended inner-terminal prefix has exactly the same path
value; the conditional terminal test is not discarded. -/
theorem routePosition_extended (t:extendedHeight Q ℓ.1):
    routePosition Q hG hF T hT hComp hLoc hA z₀ ℓ t.val=extendedPrefix Q hF T hT ℓ t:=
  (actual_extended_prefix_flow Q hF T hT ℓ (continuous_subtype_val.comp hG.continuous)
    (actual_projection_complex_factor Q hComp) hLoc hA z₀ t).symm
end GeneralMultibrot.ActualPrimitivePseudoFlowRetainedGapPasPass
