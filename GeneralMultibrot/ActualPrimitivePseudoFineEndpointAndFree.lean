/- Source-only endpoint closure and free predicate for the literal
   corrected measured path. The regular closed endpoint is recovered
   from the same proper-end samples in the same enlarged component. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoRetainedGapActualFrame
public import GeneralMultibrot.ActualPrimitivePseudoActualDownClosure
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp GeneralMultibrot.ActualPrimitivePseudoRawUpperChain
open GeneralMultibrot.ActualPrimitivePseudoActualArch GeneralMultibrot.ActualPrimitivePseudoPreparedFineFill
open GeneralMultibrot.ActualPrimitivePseudoRetainedGapPasPass GeneralMultibrot.ActualPrimitivePseudoSkippedUpperBridge
open GeneralMultibrot.ActualPrimitivePseudoThinRelativePas GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface
open GeneralMultibrot.ActualPrimitivePseudoActualDownClosure
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.ActualPrimitiveCycleIndex
namespace GeneralMultibrot.ActualPrimitivePseudoFineEndpointAndFree
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1700000

/-- Actual enlarged component is closed relative to its own open
   preimage. No closedness of the full enlarged component in the
   ambient space is asserted. -/
theorem closure_component_in_open {Y:Type}[TopologicalSpace Y]
    {V:Set Y}(hV:IsOpen V){x z:Y}(hx:x∈V)(hz:z∈V)
    (hcl:z∈closure (connectedComponentIn V x)):z∈connectedComponentIn V x:=by
  have hCC:IsClosed (Subtype.val ⁻¹' connectedComponentIn V x:Set V):=by
    rw [connectedComponentIn_eq_image hx,preimage_image_eq _ Subtype.val_injective]
    exact isClosed_connectedComponent
  have hCl':(⟨z,hz⟩:V)∈closure (Subtype.val ⁻¹' connectedComponentIn V x):=by
    rw [←hV.isOpenMap_subtype_val.preimage_closure_eq_closure_preimage continuous_subtype_val]
    exact hcl
  rw [hCC.closure_eq] at hCl'
  exact hCl'

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer
local notation "π₀"=>π (τ:=τ) Q.O.outer
local notation "D₀"=>fun i:ZMod p=>small Q i
local notation "B₀"=>fun i:ZMod p=>large Q i (Rbig Q i)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable {Y:Type}[TopologicalSpace Y][T2Space Y][LocallyPathConnectedSpace (GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer)]
variable {G:Y→GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer}(hG:IsCoveringMap G)
local notation "J₀"=>Island (G:=G) D₀
variable (hFin:Finite (Island (G:=G) (fun i:ZMod p=>small Q i)))
local notation "AF"=>fineArch Q Ex hG hFin
variable (F:Y→GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer)(hComp:∀z,π (τ:=τ) Q.O.outer (F z)=G z)

theorem same_fine_closure_iff (i:ZMod p)(z:X₀):
    z∈closure (D₀ i)↔(z:ℂ)∈closure (Q.M.B i):=by
  have hX:=GeneralMultibrot.ActualPrimitivePseudoGaloisFrame.targetOpen (τ:=τ) Q.O.outer
  change z∈closure (Subtype.val ⁻¹' Q.M.B i:Set X₀)↔_
  rw [←hX.isOpenMap_subtype_val.preimage_closure_eq_closure_preimage continuous_subtype_val]
  rfl

include hComp in
/-- Precise completed marked endpoint. The only tail input is the
   actual same proper-end lift in the matching enlarged component,
   which the proper-end label constructor supplies. The physical
   source marked contact ensures that the limit lies over the
   closed fine region; the relative component closedness retains
   the sheet. -/
theorem actual_completed_endpoint_fine (I:J₀)(j:Fin Q.q₀)(hPhase:I.1=GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy.ov (Q.e j))
    {z:Y}(hz:(F z:ℂ)∈closure (Q.e j).val)
    {T:Type*}{l:Filter T}[NeBot l]{β:T→Y}
    (hLim:Tendsto β l (𝓝 z))(hTail:∀ᶠ t in l,β t∈bigIsland D₀ B₀ I):
    z∈(AF).isle I:=by
  have hPhys:=actual_source_closed_mark_maps Q j hz
  have hGz:(G z:ℂ)∈closure (Q.M.B I.1):=by
    rw [hPhase,←congrArg Subtype.val (hComp z)]
    exact hPhys
  have hFine:G z∈closure (D₀ I.1):=(same_fine_closure_iff Q I.1 (G z)).2 hGz
  have hLarge:G z∈B₀ I.1:=same_mark_closure Q I.1 hFine
  have hOpen:IsOpen (G⁻¹'B₀ I.1):=
    (actual_large_open Q I.1 (Rbig Q I.1) (Rbig_bounds Q I.1).1 (Rbig_bounds Q I.1).2 Ex).preimage hG.continuous
  have hPoint:point D₀ I∈G⁻¹'B₀ I.1:=
    same_mark_closure Q I.1 (subset_closure (point_mem D₀ I))
  have hBig:z∈bigIsland D₀ B₀ I:=closure_component_in_open hOpen hPoint hLarge
    (mem_closure_of_tendsto hLim hTail)
  change z∈closure I.2.val
  rw [actual_isle_closed_relation hG D₀ B₀ I
    (fun i=>actual_large_open Q i (Rbig Q i) (Rbig_bounds Q i).1 (Rbig_bounds Q i).2 Ex)
    (same_mark_closure Q) (same_mark_reflect Q Ex hG)]
  exact ⟨hBig,hFine⟩

include hComp in
/-- Actual interior retained gap avoids EVERY closed fine upstairs
   island, not just those whose phase agrees with the first mark.
   Applying it to the literal factor of each open measured segment
   is exactly the Wk.free prerequisite. -/
theorem actual_free_from_thin_source {z:Y}(hz:(F z:ℂ)∈sourceExterior Q)(I:J₀):
    z∉(AF).isle I:=by
  intro hI
  have hC: z∈closure I.2.val:=hI
  rw [actual_isle_closed_relation hG D₀ B₀ I
    (fun i=>actual_large_open Q i (Rbig Q i) (Rbig_bounds Q i).1 (Rbig_bounds Q i).2 Ex)
    (same_mark_closure Q) (same_mark_reflect Q Ex hG)] at hC
  have hPhys: (G z:ℂ)∈closure (Q.M.B I.1):=(same_fine_closure_iff Q I.1 (G z)).1 hC.2
  rw [←congrArg Subtype.val (hComp z)] at hPhys
  exact actual_thin_exterior_no_closed_fine Q hz I.1 hPhys
end GeneralMultibrot.ActualPrimitivePseudoFineEndpointAndFree
