/- Recovery reconstruction: true skipped-gap homotopy in the exact
thin source plus its two real endpoints (not all regular source).
This is the stronger topology required by Pas and forbidden
island avoidance. -/
module
public import GeneralMultibrot.ActualALSewnSkippedBridge
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.ActualPrimitiveTrivialGapCompression
open GeneralMultibrot.ActualPrimitiveGaloisBridgeHomotopy GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualALSewnSkippedBridge
namespace GeneralMultibrot.ActualALSewnSkippedThinHomotopy
set_option maxHeartbeats 3000000
local notation "I₀"=>unitInterval
variable {m:ℕ}{U E V:Set ℂ}{K:Fin m→Set ℂ}
variable (C:PhysicalHoles U K)
variable {P:Option (Fin m)→ℂ→ℂ}{h:Option (Fin m)→ℝ}
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable (hReg:physicalDomain U K⊆E)
variable (j:Fin m)(hV:IsOpen V)(hK:K j⊆V)

include C H Ex hV hK hReg in
theorem actual_trivial_gap_regular_thin
    (γ:C(I₀,ℂ))(hγ:∀t:I₀,t≠0→t≠1→γ t∈physicalDomain U K)
    (hStart:γ 0∈K j)(hFinish:γ 1∈K j)
    (hEnds:γ 0∈E∧γ 1∈E)(hTriv:PTriv (gapPath γ hγ)):
    ∃Z:C(I₀×I₀,E),(∀t,(Z (0,t):ℂ)=γ t)∧
      (∀s,Z (s,0)=Z (0,0)∧Z (s,1)=Z (0,1))∧
      (∀s t,(Z (s,t):ℂ)∈physicalDomain U K∪{γ 0,γ 1})∧∀t,(Z (1,t):ℂ)∈V:=by
  obtain ⟨L,hL⟩:=actual_source_low_in_enlarged C H Ex j hV hK
  have hS:γ 0∈endBoundary U K (some j):=hStart
  have hF:γ 1∈endBoundary U K (some j):=hFinish
  obtain ⟨hLow,hHigh⟩:=actual_gap_low_tails Ex γ hγ (some j) (some j) hS hF
  obtain ⟨_,G,hG,hG0,hG1,hLo,hHi⟩:=actual_trivial_contraction H L (gapPath γ hγ) _ _
    (hLow (L.k _) (L.pos _)) (hHigh (L.k _) (L.pos _)) hTriv
  obtain ⟨r,hr,hR⟩:=hLo
  obtain ⟨s,hs,hS⟩:=hHi
  let X:=physicalDomain U K∪{γ 0,γ 1}
  have hXE:X⊆E:=by
    intro z hz
    rcases hz with hz|hz
    · exact hReg hz
    · simp only[mem_insert_iff,mem_singleton_iff] at hz
      rcases hz with rfl|rfl
      · exact hEnds.1
      · exact hEnds.2
  obtain ⟨B,hBX,hB0,hEnd,hB1⟩:=actual_complete_gap_cutoff_homotopy
    (show physicalDomain U K⊆X from subset_union_left) γ hγ
    ⟨Or.inr (by simp),Or.inr (by simp)⟩
    ⟨hK hStart,hK hFinish⟩ G hG.continuous hG0 (fun t=>hL _ (hG1 t))
    r s hr hs (fun a b hb=>hL _ (hR a b hb)) (fun a b hb=>hL _ (hS a b hb))
  let Z:C(I₀×I₀,E):=⟨fun x=>⟨B x,hXE (hBX x.1 x.2)⟩,B.continuous.subtype_mk _⟩
  refine ⟨Z,hB0,?_,hBX,fun t=>hB1 t⟩
  intro s
  exact ⟨Subtype.ext ((hEnd s).1.trans ((hEnd 0).1).symm),Subtype.ext ((hEnd s).2.trans ((hEnd 0).2).symm)⟩

variable {S Z:Type}[TopologicalSpace S][TopologicalSpace Z]
variable {F:S→E}{π:S→Z}{g:E→Z}(hπ:IsCoveringMap π)(hg:IsCoveringMap g)
variable (hF:Continuous F)(hEq:∀x,g (F x)=π x)
variable {O:Set Z}(hVO:∀x:E,(x:ℂ)∈V → g x∈O)

include C H Ex hV hK hReg hπ hg hF hEq hVO in
/-- The literal physical upper segment stays in the true thin source
except at its original endpoints. Its final path lies in one
enlarged regular upper island. -/
theorem actual_thin_trivial_upper_homotopy
    (Γ:C(I₀,S))(γ:C(I₀,ℂ))(hΓ:∀t,(F (Γ t):ℂ)=γ t)
    (hγ:∀t:I₀,t≠0→t≠1→γ t∈physicalDomain U K)
    (hStart:γ 0∈K j)(hFinish:γ 1∈K j)(hTriv:PTriv (gapPath γ hγ)):
    ∃W:C(I₀×I₀,S),(∀t,W (0,t)=Γ t)∧
      (∀s,W (s,0)=Γ 0∧W (s,1)=Γ 1)∧
      (∀s t,(F (W (s,t)):ℂ)∈physicalDomain U K∪{γ 0,γ 1})∧
      ∀t,W (1,t)∈connectedComponentIn (π⁻¹'O) (Γ 0):=by
  have hEnds:γ 0∈E∧γ 1∈E:=⟨hΓ 0 ▸ (F (Γ 0)).property,hΓ 1 ▸ (F (Γ 1)).property⟩
  obtain ⟨B,hB0,hBE,hThin,hB1⟩:=actual_trivial_gap_regular_thin C H Ex hReg j hV hK γ hγ hStart hFinish hEnds hTriv
  have hI(t:I₀):B (0,t)=F (Γ t):=Subtype.ext ((hB0 t).trans (hΓ t).symm)
  obtain ⟨W,hW,hW0,hWfix⟩:=actual_factor_relative_homotopy hg hπ hF hEq Γ B hI hBE
  have hRange:range (fun t:I₀=>W (1,t))⊆π⁻¹'O:=by
    rintro x ⟨t,rfl⟩
    change π (W (1,t))∈O
    rw[←hEq,hW]
    exact hVO _ (hB1 t)
  refine ⟨W,hW0,hWfix,fun s t=>by rw[hW];exact hThin s t,?_⟩
  intro t
  exact (isPreconnected_range (W.continuous.comp (continuous_const.prodMk continuous_id))).subset_connectedComponentIn
    ⟨0,(hWfix 1).1⟩ hRange (mem_range_self t)

end GeneralMultibrot.ActualALSewnSkippedThinHomotopy
