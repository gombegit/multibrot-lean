/- Recovery reconstruction: skipped physical intervals in a genuine
sewn escape walk preserve the enlarged upstairs connected component.
No shortcut replacing a path by an unrelated end label: trivial
proper homotopy is completed with fixed physical endpoints, inside
the regular source, then lifted through the very same covering. -/
module
public import GeneralMultibrot.ActualALSewnLiteralUpperRep
public import GeneralMultibrot.ActualPrimitiveGaloisTargetChain
public import GeneralMultibrot.ActualPrimitiveTrivialGapCompression
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.ActualPrimitiveTrivialGapCompression
open GeneralMultibrot.ActualPrimitiveGaloisBridgeHomotopy GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualALSewnSkippedBridge
set_option maxHeartbeats 2700000
local notation "I₀"=>unitInterval
variable {m:ℕ}{U E V:Set ℂ}{K:Fin m→Set ℂ}
variable (C:PhysicalHoles U K)
variable {P:Option (Fin m)→ℂ→ℂ}{h:Option (Fin m)→ℝ}
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable (hReg:physicalDomain U K⊆E)
variable (j:Fin m)(hV:IsOpen V)(hK:K j⊆V)

include C H Ex hV hK in
theorem actual_source_low_in_enlarged:
    ∃L:LowSystem H,∀z:physicalDomain U K,z∈O H L (some j)→(z:ℂ)∈V:=by
  have hMem:V∈physicalF U K (some j):=hV.mem_nhdsSet.mpr hK
  obtain ⟨δ,hδ,hLow⟩:=(H.af (some j)).low V hMem
  obtain ⟨L,hL⟩:=GeneralMultibrot.ActualPrimitiveThinSystem.actual_low_system_below C H Ex (fun _=>δ) (fun _=>hδ)
  refine ⟨L,?_⟩
  intro z hz
  obtain ⟨u,hu,he⟩:=hz
  have huH:u∈S (h (some j)):=S_mono ((L.half _).trans (half_le_self (H.pos _).le)) hu
  have hv:=hLow u huH (hu.2.trans (hL _))
  exact he ▸ hv

include C H Ex hV hK hReg in
theorem actual_trivial_gap_regular_relative
    (γ:C(I₀,ℂ))(hγ:∀t:I₀,t≠0→t≠1→γ t∈physicalDomain U K)
    (hStart:γ 0∈K j)(hFinish:γ 1∈K j)
    (hEnds:γ 0∈E∧γ 1∈E)(hTriv:PTriv (gapPath γ hγ)):
    ∃Z:C(I₀×I₀,E),(∀t,(Z (0,t):ℂ)=γ t)∧
      (∀s,Z (s,0)=Z (0,0)∧Z (s,1)=Z (0,1))∧∀t,(Z (1,t):ℂ)∈V:=by
  obtain ⟨L,hL⟩:=actual_source_low_in_enlarged C H Ex j hV hK
  have hS:γ 0∈endBoundary U K (some j):=hStart
  have hF:γ 1∈endBoundary U K (some j):=hFinish
  obtain ⟨hLow,hHigh⟩:=actual_gap_low_tails Ex γ hγ (some j) (some j) hS hF
  obtain ⟨_,G,hG,hG0,hG1,hLo,hHi⟩:=actual_trivial_contraction H L (gapPath γ hγ) _ _
    (hLow (L.k _) (L.pos _)) (hHigh (L.k _) (L.pos _)) hTriv
  obtain ⟨r,hr,hR⟩:=hLo
  obtain ⟨s,hs,hS⟩:=hHi
  obtain ⟨B,hBE,hB0,hEnd,hB1⟩:=actual_complete_gap_cutoff_homotopy hReg γ hγ hEnds
    ⟨hK hStart,hK hFinish⟩ G hG.continuous hG0 (fun t=>hL _ (hG1 t))
    r s hr hs (fun a b hb=>hL _ (hR a b hb)) (fun a b hb=>hL _ (hS a b hb))
  let Z:C(I₀×I₀,E):=⟨fun x=>⟨B x,hBE x.1 x.2⟩,B.continuous.subtype_mk _⟩
  refine ⟨Z,hB0,?_,fun t=>hB1 t⟩
  intro s
  exact ⟨Subtype.ext ((hEnd s).1.trans ((hEnd 0).1).symm),Subtype.ext ((hEnd s).2.trans ((hEnd 0).2).symm)⟩

variable {S Z:Type}[TopologicalSpace S][TopologicalSpace Z]
variable {F:S→E}{π:S→Z}{g:E→Z}(hπ:IsCoveringMap π)(hg:IsCoveringMap g)
variable (hF:Continuous F)(hEq:∀x,g (F x)=π x)
variable {O:Set Z}(hVO:∀x:E,(x:ℂ)∈V → g x∈O)

include C H Ex hV hK hReg hπ hg hF hEq hVO in
theorem actual_enlarged_trivial_bridge
    (Γ:C(I₀,S))(γ:C(I₀,ℂ))(hΓ:∀t,(F (Γ t):ℂ)=γ t)
    (hγ:∀t:I₀,t≠0→t≠1→γ t∈physicalDomain U K)
    (hStart:γ 0∈K j)(hFinish:γ 1∈K j)(hTriv:PTriv (gapPath γ hγ)):
    Γ 1∈connectedComponentIn (π⁻¹'O) (Γ 0):=by
  have hEnds:γ 0∈E∧γ 1∈E:=⟨hΓ 0 ▸ (F (Γ 0)).property,hΓ 1 ▸ (F (Γ 1)).property⟩
  obtain ⟨B,hB0,hBE,hB1⟩:=actual_trivial_gap_regular_relative C H Ex hReg j hV hK γ hγ hStart hFinish hEnds hTriv
  have hI(t:I₀):B (0,t)=F (Γ t):=Subtype.ext ((hB0 t).trans (hΓ t).symm)
  have hIn(t:I₀):B (1,t)∈g⁻¹'O:=hVO _ (hB1 t)
  have hSame:=actual_factor_bridge_same_component hg hπ hF hEq Γ B hI hBE hIn
  have he:F⁻¹'(g⁻¹'O)=π⁻¹'O:=by ext x;change g (F x)∈O↔π x∈O;rw[hEq]
  rwa[he] at hSame

include hπ hF hEq hVO in
theorem actual_enlarged_inside_bridge
    (Γ:C(I₀,S))(hIn:∀t,(F (Γ t):ℂ)∈V):
    Γ 1∈connectedComponentIn (π⁻¹'O) (Γ 0):=by
  have hRange:range Γ⊆π⁻¹'O:=by
    rintro _ ⟨t,rfl⟩
    change π (Γ t)∈O
    rw[←hEq]
    exact hVO _ (hIn t)
  exact (isPreconnected_range Γ.continuous).subset_connectedComponentIn (mem_range_self 0) hRange (mem_range_self 1)

/-- Finite literal contact propagation; every skipped adjacent
interval retains its component, hence bridges consecutive retained
edges regardless of the number of trivial raw excursions. -/
theorem actual_finite_enlarged_component_chain (B:Set S)(x:ℕ→S){a b:ℕ}(hab:a≤b)
    (ha:x a∈B)(hStep:∀k∈Ico a b,x (k+1)∈connectedComponentIn B (x k)):
    connectedComponentIn B (x b)=connectedComponentIn B (x a):=by
  have h(n:ℕ)(hn:a≤n)(hn':n≤b):x n∈connectedComponentIn B (x a):=by
    induction n with
    | zero=>
      have he:a=0:=by omega
      rw[he] at ha ⊢
      exact mem_connectedComponentIn ha
    | succ n ih=>
      by_cases he:n+1=a
      · rw[he];exact mem_connectedComponentIn ha
      · have hn₀:a≤n:=by omega
        have hn₁:n<b:=by omega
        have hx:=ih hn₀ hn₁.le
        exact (connectedComponentIn_eq hx) ▸ hStep n ⟨hn₀,hn₁⟩
  exact (connectedComponentIn_eq (h b hab le_rfl)).symm

end GeneralMultibrot.ActualALSewnSkippedBridge
