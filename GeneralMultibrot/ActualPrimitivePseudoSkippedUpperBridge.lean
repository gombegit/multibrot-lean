/- Source-only corrected-map integration; not a post-recovery kernel lock. -/
/- Actual skipped-gap bridge in the regular Galois upper surface.
A proper-trivial downstairs gap is contracted in the true exterior
and completed with fixed endpoints; the whole homotopy avoids the
actual finite branch preimage set. This is why the two upstairs
contact marks represent the same physical punctured island. -/
module
public import GeneralMultibrot.ActualPrimitiveIslandCompressionChain
public import GeneralMultibrot.ActualPrimitivePseudoPreparedPrefixLift
public import GeneralMultibrot.ActualPrimitiveTrivialGapCompression
public import GeneralMultibrot.ActualPrimitivePseudoPreparedFineFill
public import GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp
public import GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface
public import GeneralMultibrot.ActualPrimitivePseudoPhysicalCollarClamp
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.PrimitiveActualRegularCover
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoPreparedFineFill
open GeneralMultibrot.ActualPrimitivePhysicalCollarClamp GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.ActualPrimitiveThinSystem
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.ActualPrimitiveTrivialGapCompression
open GeneralMultibrot.ActualPrimitiveGaloisBridgeHomotopy GeneralMultibrot.ActualPrimitivePseudoPreparedPrefixLift
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.RouteArcCount
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.ActualPrimitiveSourceContours
open GeneralMultibrot.ActualPrimitivePseudoDiskFibers GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy
open GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface GeneralMultibrot.ActualPrimitivePseudoRegularCover
namespace GeneralMultibrot.ActualPrimitivePseudoSkippedUpperBridge
set_option maxHeartbeats 4000000
set_option Elab.async false
local notation "I₀"=>unitInterval
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local notation "N₀"=>τ*p
local notation "F₀"=>(criticalIter d c∘φ)^[N₀]
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer
local notation "π₀"=>π (τ:=τ) Q.O.outer
local notation "hp₀"=>covered (τ:=τ) Q.O.outer hd
local notation "Uₙ"=>F₀ ⁻¹' U
local notation "Yₙ"=>sourceExterior Q

theorem actual_source_closed_mark_maps (j:Fin Q.q₀):
    MapsTo F₀ (closure (Q.e j).val) (closure (Q.M.B (ov (Q.e j)))):=by
  obtain ⟨i,x,hx,hY⟩:=(Q.e j).property
  have hI:ov (Q.e j)=i:=(over_iff hd (Q.e j) i).2 (by rw [hY];exact actual_marked_iterate_component_onto Q.M hd N₀ i x hx)
  rw [hI]
  exact (show MapsTo F₀ (Q.e j).val (Q.M.B i) from by rw [hY];exact connectedComponentIn_subset _ _).closure Q.smoothF.continuous

theorem actual_fine_closed_fill (i:ZMod p){R:ℝ}(hR:Q.r (some (phase i))<R):
    closure (Q.M.B i)⊆fill (K:=K) (P:=P) (phase i) R:=by
  rw [closure_eq_self_union_frontier]
  intro z hz
  rcases hz with hz|hz
  · rw [actual_prepared_fine_fill Q i] at hz
    exact (union_subset_union subset_rfl (image_mono (S_mono hR.le))) hz
  · rw [Q.hFr i] at hz
    obtain ⟨t,ht,rfl⟩:=hz
    exact Or.inr ⟨_,by change ((t:ℂ)+(Q.r (some (phase i)):ℂ)*Complex.I).im∈Ioo 0 R;simpa using And.intro (Q.hrPos _) hR,rfl⟩

theorem actual_source_exterior_regular:
    Yₙ⊆E₀:=by
  intro z hz
  change z∈physicalDomain Uₙ (fun j:Fin Q.q₀=>closure (Q.e j).val) at hz
  rw [Q.he] at hz
  have hV:F₀ z∈trimmed H Q.L Q.r:=hz
  have hOut:F₀ z∈U:=hV.1.1
  have hNot:F₀ z∉actualPseudoValues (criticalIter d c∘φ) N₀:=by
    have hK:=actual_values_in_cores Q
    exact fun he=>hV.1.2 (hK he)
  exact ⟨hOut,hNot⟩

variable (j:Fin Q.q₀)(R:ℝ)
local notation "i₀"=>ov (Q.e j)
local notation "V₀"=>fill (K:=K) (P:=P) (phase i₀) R
variable (hlo:Q.r (some (phase (ov (Q.e j))))<R)(hhi:R<Q.L.k (some (phase (ov (Q.e j)))))

include hlo in
theorem actual_source_mark_inside_large:closure (Q.e j).val⊆F₀ ⁻¹' V₀:=fun z hz=>
  actual_fine_closed_fill Q i₀ hlo (actual_source_closed_mark_maps Q j hz)

include hlo hhi in
/-- Common true lower source collar may be refined to any prescribed
larger target neighborhood of the physical fine contour. -/
theorem actual_source_low_into_large (Ex:EndExhaustion (U:=U) (K:=K) P h):
    ∃L:LowSystem Q.Hs,∀z:sourceExterior Q,z∈O Q.Hs L (some j)→F₀ (z:ℂ)∈V₀:=by
  have hr:0<R:=(Q.hrPos _).trans hlo
  have hRh:R≤h (some (phase i₀)):=(hhi.le.trans (Q.L.half _)).trans (half_le_self (H.pos _).le)
  have hVo:IsOpen V₀:=actual_fill_open C H Ex (phase i₀) hr hRh
  have hPreOpen:IsOpen (F₀ ⁻¹' V₀):=hVo.preimage Q.smoothF.continuous
  have hMem:F₀ ⁻¹' V₀∈physicalF Uₙ (fun j:Fin Q.q₀=>closure (Q.e j).val) (some j):=
    hPreOpen.mem_nhdsSet.mpr (actual_source_mark_inside_large Q j R hlo)
  obtain ⟨δ,hδ,hLow⟩:=(Q.Hs.af (some j)).low (F₀ ⁻¹' V₀) hMem
  obtain ⟨L,hL⟩:=actual_low_system_below Q.Cs Q.Hs Q.Es (fun _=>δ) (fun _=>hδ)
  refine ⟨L,?_⟩
  intro z hz
  obtain ⟨w,hw,he⟩:=hz
  have hwH:w∈S (Q.hs (some j)):=S_mono ((L.half _).trans (half_le_self (Q.Hs.pos _).le)) hw
  have hv:=hLow w hwH (hw.2.trans (hL _))
  exact congrArg F₀ he ▸ hv

include hlo hhi in
/-- True free-gap proper triviality gives a physical relative-endpoint
homotopy staying in the actual unbranched source and ending over the
specified enlarged phase mark. -/
theorem actual_trivial_gap_relative_regular (Ex:EndExhaustion (U:=U) (K:=K) P h)
    (γ:C(I₀,ℂ))(hγ:∀t:I₀,t≠0→t≠1→γ t∈Yₙ)
    (hstart:γ 0∈closure (Q.e j).val)(hfinish:γ 1∈closure (Q.e j).val)
    (hReg:γ 0∈E₀∧γ 1∈E₀)(hTriv:PTriv (gapPath γ hγ)):
    ∃B:C(I₀×I₀,E₀),
      (∀t,(B (0,t):ℂ)=γ t)∧(∀s,B (s,0)=B (0,0)∧B (s,1)=B (0,1))∧
      ∀t, F₀ (B (1,t):ℂ)∈V₀:=by
  obtain ⟨L,hL⟩:=actual_source_low_into_large Q j R hlo hhi Ex
  have hS:γ 0∈endBoundary Uₙ (fun k:Fin Q.q₀=>closure (Q.e k).val) (some j):=hstart
  have hF:γ 1∈endBoundary Uₙ (fun k:Fin Q.q₀=>closure (Q.e k).val) (some j):=hfinish
  obtain ⟨hStart,hFinish⟩:=actual_gap_low_tails Q.Es γ hγ (some j) (some j) hS hF
  obtain ⟨_,G,hG,hG0,hG1,hLo,hHi⟩:=actual_trivial_contraction Q.Hs L (gapPath γ hγ) (some j) (some j)
    (hStart (L.k _) (L.pos _)) (hFinish (L.k _) (L.pos _)) hTriv
  obtain ⟨s,hs,hS⟩:=hLo
  obtain ⟨t,ht,hT⟩:=hHi
  let V:=F₀ ⁻¹' V₀
  have hInto(z:Yₙ)(hz:z∈O Q.Hs L (some j)):(z:ℂ)∈V:=hL z hz
  obtain ⟨B,hBV,hB0,hEnd,hB1⟩:=actual_complete_gap_cutoff_homotopy (actual_source_exterior_regular Q) γ hγ
    hReg ⟨actual_source_mark_inside_large Q j R hlo hstart,actual_source_mark_inside_large Q j R hlo hfinish⟩
    G hG.continuous hG0 (fun u=>hInto _ (hG1 u)) s t hs ht
    (fun a b hb=>hInto _ (hS a b hb)) (fun a b hb=>hInto _ (hT a b hb))
  let B':C(I₀×I₀,E₀):=⟨fun z=>⟨B z,hBV z.1 z.2⟩,B.continuous.subtype_mk _⟩
  refine ⟨B',hB0,?_,fun t=>hB1 t⟩
  intro s
  exact ⟨Subtype.ext ((hEnd s).1.trans ((hEnd 0).1).symm),Subtype.ext ((hEnd s).2.trans ((hEnd 0).2).symm)⟩

include hlo hhi in
/-- A genuine skipped proper-trivial leaf bridge preserves the actual
upstairs island component, not just the downstairs hole index. -/
theorem actual_trivial_gap_upper_same_component (Ex:EndExhaustion (U:=U) (K:=K) P h)
    {S:Type*}[TopologicalSpace S]{G:S→X₀}(hG:IsCoveringMap G)
    (F:S→E₀)(hF:Continuous F)(hComp:∀z,π₀ (F z)=G z)
    (Γ:C(I₀,S))
    (γ:C(I₀,ℂ))(hEq:∀t,(F (Γ t)).val=γ t)
    (hγ:∀t:I₀,t≠0→t≠1→γ t∈Yₙ)
    (hstart:γ 0∈closure (Q.e j).val)(hfinish:γ 1∈closure (Q.e j).val)
    (hTriv:PTriv (gapPath γ hγ)):
    Γ 1∈connectedComponentIn (G ⁻¹' large Q i₀ R) (Γ 0):=by
  have hReg:γ 0∈E₀∧γ 1∈E₀:=⟨hEq 0 ▸ (F (Γ 0)).property,hEq 1 ▸ (F (Γ 1)).property⟩
  obtain ⟨B,hB0,hEnd,hB1⟩:=actual_trivial_gap_relative_regular Q j R hlo hhi Ex γ hγ hstart hfinish hReg hTriv
  have hInit(t:I₀):B (0,t)=F (Γ t):=Subtype.ext ((hB0 t).trans (hEq t).symm)
  have hInto(t:I₀):B (1,t)∈π₀ ⁻¹' large Q i₀ R:=hB1 t
  have hSame:=actual_factor_bridge_same_component hp₀ hG hF hComp Γ B hInit hEnd hInto
  have he:F ⁻¹' (π₀ ⁻¹' large Q i₀ R)=G ⁻¹' large Q i₀ R:=by
    ext z;change π₀ (F z)∈large Q i₀ R↔G z∈large Q i₀ R;rw [hComp]
  rwa [he] at hSame
end GeneralMultibrot.ActualPrimitivePseudoSkippedUpperBridge

