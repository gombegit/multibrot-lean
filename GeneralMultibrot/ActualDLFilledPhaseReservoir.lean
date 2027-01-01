/-
The actual original filled peripheral reservoirs at all physical
flower phases are bounded by the chosen central reservoir of
that same level. The chosen FilledEnd family supplies its genuine
universal end in the exact original complement.
-/
module
public import GeneralMultibrot.ActualGRAllPhasePeripheralWidth
public import GeneralMultibrot.ActualFilledEndData
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualGRAllPhasePeripheralWidth GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualDLFilledPhaseReservoir
set_option maxHeartbeats 1000000

theorem actual_filled_phase_widths_le_central {d p q:ℕ}(hd:2≤d)(hp:0<p)(hq:0<q)
    {c:ℂ}(L:LittleReturn d c (p*q))(h0:(0:ℂ)∈littleFill L)
    (hK:∀i:Fin p,IsCompact (actualFlower L i))
    (hConn:∀i:Fin p,IsConnected (actualFlower L i))
    (hFull:∀i:Fin p,IsPreconnected (actualFlower L i)ᶜ)
    (hN:∀i:Fin p,(actualFlower L i).Nontrivial)
    (hDisj:Pairwise (fun i j:Fin p=>Disjoint (actualFlower L i) (actualFlower L j)))
    (A:∀i:Fin p,FilledEnd (flowerComplement L 1) (actualFlower L i))
    {M:ℝ}(hM:(A ⟨p-1,by omega⟩).h⁻¹≤M):
    ∀i:Fin p,(A i).h⁻¹≤M:=by
  have h:=actual_all_phase_peripheral_widths_le_central hd hp hq L h0 hK hConn hFull hN hDisj
    (θ:=fun i=>(A i).θ) (P:=fun i=>(A i).P) (h:=fun i=>(A i).h) (fun i=>(A i).U)
  exact fun i=>(h i).trans hM

end GeneralMultibrot.ActualDLFilledPhaseReservoir
