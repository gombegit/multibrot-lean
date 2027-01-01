/- Source-only exact corrected physical walk comparison. The
Base's equality is converted back to the literal proper homotopy
of the retained source gaps, with their actual endpoint labels.
No global conjugacy and no center metric are involved. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPreparedSource
public import GeneralMultibrot.PrimitiveWalkLossFullD
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveWalkLossFull
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource
open GeneralMultibrot.ActualPrimitivePseudoWalkBaseAssembly
open GeneralMultibrot.ActualPrimitiveWalkBaseData GeneralMultibrot.ActualPrimitiveSourceSegmentClasses
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk GeneralMultibrot.ActualPrimitivePhysicalGapPaths
open GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualPrimitivePseudoSameTopWalk
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}
variable {K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable {H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{arcs:Fin m→Arc P h}{D:MeasuredCanonicalFamily H arcs}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
variable {D₀:ℕ}(hDeg:d^τ≤D₀)
local notation "BB"=>ActualPrimitivePseudoPreparedSource.PseudoPrepared.base hd C H D A b hneq Q hDeg
local notation "W"=>Q.W.data.W
local notation "g"=>Q.W.data.g
variable (l l':Q.W.data.Leaf)(hwalk:(ActualPrimitivePseudoPreparedSource.PseudoPrepared.base hd C H D A b hneq Q hDeg).walk l=(ActualPrimitivePseudoPreparedSource.PseudoPrepared.base hd C H D A b hneq Q hDeg).walk l')

include hDeg hwalk in
theorem actual_same_walk_count:(W l).n=(W l').n:=
  ((BB).walk_eq hwalk).1

include hDeg hwalk in
theorem actual_same_walk_classes (i:Fin (W l).n)(j:Fin (W l').n)(hij:i.val=j.val):
    (W l).src i=(W l').src j∧(W l).tgt i=(W l').tgt j∧
      PHom (gapPath ((W l).seg i).γ ((W l).seg i).inner)
        (gapPath ((W l').seg j).γ ((W l').seg j).inner):=by
  have hE:(BB).seg l i.val=(BB).seg l' j.val:=by
    rw[←hij]
    exact ((BB).walk_eq hwalk).2 i.val i.isLt
  change actualSeg Q.Hs Q.Ls Q.Es Q.e (primaryIndex (τ:=τ) hd Q.e Q.W.data.start) g W l i.val=
    actualSeg Q.Hs Q.Ls Q.Es Q.e (primaryIndex (τ:=τ) hd Q.e Q.W.data.start) g W l' j.val at hE
  unfold actualSeg at hE
  simp only [GeneralMultibrot.ActualPrimitiveWalkBaseData.index, dif_pos i.isLt, dif_pos j.isLt] at hE
  let x:=walkSegment Q.Hs Q.Ls Q.Es Q.e (primaryIndex (τ:=τ) hd Q.e Q.W.data.start) g W l i
  let y:=walkSegment Q.Hs Q.Ls Q.Es Q.e (primaryIndex (τ:=τ) hd Q.e Q.W.data.start) g W l' j
  have he:mk Q.Hs Q.Ls x=mk Q.Hs Q.Ls y:=hE
  have hP:PHom x.path y.path:=Quotient.exact he
  obtain ⟨hs,ht⟩:=actual_segment_ends_preserved Q.Hs Q.Ls x y hP
  exact ⟨hs,ht,hP⟩

end GeneralMultibrot.ActualPrimitivePseudoSameTopWalk
